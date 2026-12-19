module

public import HydraElasticityPostgres.Managed
import all HydraElasticityPostgres.Managed
import all HydraElasticityPostgres.WarmPool

/-! Progress-based takeover on one protected writer. The waiting interval
is a local suspicion threshold. Only the locked comparison grants a new
epoch. The caller must install the complete provider roster again before
reconciling, even after an uncertain installation or a lost election reply. -/

namespace Hydra.Controller.WarmPool.Postgres.Managed.Election

open Hydra.Sql.Postgres (Transaction)

-- A plain scaler, including a binary predating this mode, advances only
-- the epoch. Reject that write instead of letting it preempt the winner.
private def install := "
  ALTER TABLE hydra_resource_reserved.warm_fleet
    ADD COLUMN pulse bigint NOT NULL DEFAULT 0 CHECK (pulse >= 0);
  CREATE FUNCTION hydra_resource_reserved.require_election() RETURNS trigger
  LANGUAGE plpgsql AS $guard$
  BEGIN
    IF NEW.epoch <> OLD.epoch + 1 OR NEW.pulse <> OLD.pulse + 1 THEN
      RAISE EXCEPTION 'expected a managed scaler election';
    END IF;
    RETURN NEW;
  END $guard$;
  CREATE TRIGGER elected_epoch BEFORE UPDATE OF epoch ON hydra_resource_reserved.warm_fleet
    FOR EACH ROW EXECUTE FUNCTION hydra_resource_reserved.require_election();"

/-- Install only on a fresh managed namespace. No in-place adoption
of an existing scaler, controlled intake or leased host. -/
public def provision (tx : Transaction) (c : Config) : IO Config :=
  provisionWith tx c install

private def pause (ms : Nat) : IO Unit := do
  let start ← IO.monoMsNow
  let mut last := start
  repeat
    if ← IO.checkCanceled then throw (IO.userError "scaler election cancelled")
    let now ← IO.monoMsNow
    if now < last then throw (IO.userError "scaler election clock regressed")
    if now ≥ start + ms then return
    last := now
    IO.sleep (min 100 (start + ms - now)).toUInt32

private def owner (tx : Transaction) (c : Config) (b : Binding) (epoch pulse : Nat) : IO Scaler := do
  -- scalerAt serializes this callback with every gate operation. A reply
  -- loss disables the entire local handle before another lane can proceed.
  let pending ← IO.mkRef (c.claimants, pulse)
  let guard := guardFleet b (some epoch)
  let completed := fun (who : UInt64) => do
    let (waiting, previous) ← pending.get
    let rest := waiting.erase who
    if !rest.isEmpty then
      pending.set (rest, previous)
    else
      let result ← tx s!"{guard}
        UPDATE hydra_resource_reserved.warm_fleet SET pulse = pulse + 1
          WHERE pulse = {previous} RETURNING pulse" false
      unless result == toString (previous + 1) do throw (IO.userError "unconfirmed scaler progress")
      pending.set (c.claimants, previous + 1)
  let scaler ← scalerAt tx c b epoch activationGuard (some completed)
  -- A stale observation would otherwise count as a retryable provider
  -- failure forever. Give up the lane if ownership cannot be confirmed.
  return { scaler with checkUsable := do
    scaler.checkUsable
    unless (← tx (guard ++ "SELECT 1") false) == "1" do
      throw (IO.userError "unconfirmed scaler ownership") }

/-- Observe a fresh pair, wait locally and try to replace just that pair.
A competing election or one completed roster invalidates this attempt.
On any error discard the sample. A lost reply never supplies a handle. -/
public def acquire (tx : Transaction) (c : Config) (quietMs : Nat) : IO (Option Scaler) := do
  unless quietMs > 0 do throw (IO.userError "expected a positive quiet interval")
  let b ← bind c .managedWarm
  let guard := guardFleet b none
  let sample ← tx s!"{guard}
    SELECT epoch::text || ':' || pulse::text FROM hydra_resource_reserved.warm_fleet
    WHERE {plain}" false
  let [e, p] := sample.splitOn ":" | throw (IO.userError "missing scaler observation")
  let some epoch := e.toNat? | throw (IO.userError "invalid scaler epoch")
  let some pulse := p.toNat? | throw (IO.userError "invalid scaler progress")
  pause quietMs
  let result ← tx s!"{guard}
    WITH won AS (
      UPDATE hydra_resource_reserved.warm_fleet
        SET epoch = epoch + 1, pulse = pulse + 1
        WHERE epoch = {epoch} AND pulse = {pulse} AND {plain} RETURNING epoch)
    SELECT COALESCE((SELECT epoch::text FROM won), 'changed')" false
  if result == "changed" then return none
  unless result == toString (epoch + 1) do throw (IO.userError "unconfirmed scaler election")
  return some (← owner tx c b (epoch + 1) (pulse + 1))

end Hydra.Controller.WarmPool.Postgres.Managed.Election
