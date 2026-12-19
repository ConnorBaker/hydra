import HydraElasticityPostgres.Managed
import HydraQueueNix.NamedPlacement.Offer
import HydraQueue.NamedEvaluationMaterialization.Codec
import HydraQueuePostgres.RegistrationAdmission.PlacementSet
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import HydraQueuePostgresLaws.RegistrationAdmission
import HydraQueuePostgresLaws.RegistrationAdmission.PlacementSet

open Hydra Hydra.Completion Hydra.Controller Hydra.Controller.DurableQueue
open NamedEvaluationMaterialization RealizationHandoff PostgresAdmission PostgresAdmission.Identity
open WarmPool.Postgres

private def limits : Array ResourceReservation.Limit := #[⟨"a", 1⟩, ⟨"b", 1⟩]

private def rule : Rule := {
  authority := "journal", profile := "consumer", name := ["release"], output := "out"
  originStore := "local", placements := #[
    ⟨"left", "builder-a", 81, 19, "ci", "local", #[⟨"a", 1⟩]⟩,
    ⟨"right", "builder-b", 82, 20, "ci", "local", #[⟨"b", 1⟩]⟩] }

private def selected (n : UInt64) : IO SelectedIntent := do
  let report : ReportMaterialization.AcceptedReport RemoteEvaluationWork.GrantCall ByteArray String :=
    ⟨⟨n, 0⟩, ⟨⟨⟨n, 0⟩, 3, ⟨4, none, "producer"⟩⟩, "input".toUTF8, rule.authority⟩,
      2, rule.name, ⟨"/nix/store/early.drv", #[(rule.output, none)]⟩⟩
  let bytes ← IO.ofExcept (renderEvidence (NamedPlacement.encodeOffer limits) #[rule] 3 0 report rule.output)
  return report.intent (fun _ _ => bytes) rule.output

private def reject (op : IO α) : IO Unit := do
  let .error _ ← op.toBaseIO | throw (IO.userError "accepted invalid placement group")

private def check (ok : Bool) (reason : String) : IO Unit :=
  unless ok do throw (IO.userError reason)

def main (args : List String) : IO Unit := do
  let [psql] := args | throw (IO.userError "expected psql")
  let tx := Sql.Postgres.transactionOn {cmd := psql}
  let fleet ← Managed.provision tx ⟨"", String.ofList (List.replicate 64 'c'), "warm",
    limits, String.ofList (List.replicate 64 'a'), #[19, 20]⟩
  let pool ← Managed.reopen tx fleet 19
  let some pin := pool.store.lineage | throw (IO.userError "missing ledger")
  let c : Identity.Config := ⟨pin, ← freshOrigin, fleet.pool, limits, #[], none, none⟩
  discard <| PostgresJobsetRunRegistry.openWith tx
  let registry ← PostgresRealizationRegistration.openWith tx firstRealization lastRealization
  provisionSource tx c
  provisionLedger tx tx c .managedWarm
  provisionCaller tx tx c .managedWarm
  provisionEnrollment tx tx c .managedWarm
  let s := Identity.scope tx tx c .managedWarm
  let writer := Identity.ledger tx s
  let enroll := Enrollment.retainRegistered tx c rule
  let register : UInt64 → IO (SelectedIntent × Key) := fun n => do
    let item ← selected n
    let .registered key ← registry.ensure item | throw (IO.userError "unregistered child")
    return (item, key)
  let table := "hydra_resource_reserved.proposal_enrollment"
  let count : Key → Nat → IO Unit := fun k n => do
    check ((← tx s!"SELECT count(*) FROM {table} WHERE request_id = {k.request}" true) == toString (n : Nat))
      "unexpected enrollment cardinality"
  let (item, key) ← register 7
  let other ← IO.asTask (prio := .dedicated) (enroll item key)
  let rows ← enroll item key
  discard <| IO.ofExcept (← IO.wait other)
  count key 2
  for row in Array.ofFn rows do
    let saved ← Enrollment.recover writer s row.call
    check (decide (saved = some ⟨.realization item, row.id, row.worker⟩)) "crossed enrollment"
  let call := (rows ⟨0, by decide⟩).call
  pool.store.reserve key
  let .grant (.recorded (.granted 0)) ← pool.store.grant key call.operation call.request
    | throw (IO.userError "missing grant")
  let dispatch : GrantRecovery.Dispatch UInt64 UInt64 String := ⟨call.operation, call.request.claimant, 0, call.request.descriptor⟩
  check ((← pool.journal.retire key dispatch) == .unused && (← pool.store.release key 0)) "unused settlement"
  discard <| enroll item key
  count key 2
  check (← pool.store.held).isEmpty "replay restored a charge"
  reject (enroll {item with ordinal := 3} key)
  reject (enroll {item with origin.selection := "dev"} key)
  reject (enroll (← selected 8) key)
  reject (enroll item ⟨key.request + 1, 0⟩)
  reject (enroll item ⟨key.request, 1⟩)
  reject (Enrollment.retainRegistered tx {c with origin := ← freshOrigin} rule item key)
  let (lost, lostKey) ← register 8
  let hide : Sql.Postgres.Transaction := fun sql ro => do
    let result ← tx sql ro
    if !ro then throw (IO.userError "hidden enrollment commit")
    return result
  reject (Enrollment.retainRegistered hide c rule lost lostKey)
  count lostKey 2
  discard <| enroll lost lostKey
  let (late, lateKey) ← register 9
  let journal ← PostgresGrantProposalJournal.recoverWith (Enrollment.ledger writer s) (journalName s)
  discard <| journal.prepare {call with key := lateKey, operation := 99}
  reject (enroll late lateKey)
  count lateKey 0
  let (reserved, reservedKey) ← register 10
  pool.store.reserve reservedKey
  reject (enroll reserved reservedKey)
  count reservedKey 0
  let (blocked, blockedKey) ← register 11
  discard <| tx s!"CREATE FUNCTION public.skip_second() RETURNS trigger LANGUAGE plpgsql AS $trigger$
    BEGIN IF NEW.operation = 82 THEN RETURN NULL; END IF; RETURN NEW; END $trigger$;
    CREATE TRIGGER skip_second BEFORE INSERT ON {table} FOR EACH ROW EXECUTE FUNCTION public.skip_second()" false
  reject (enroll blocked blockedKey)
  count blockedKey 0
  discard <| tx s!"DROP TRIGGER skip_second ON {table}" false
  discard <| enroll blocked blockedKey
  count blockedKey 2
  -- Existing singleton code can produce one correct row. Grouped
  -- enrollment must never complete or overwrite a partial installation.
  let (partialItem, partialKey) ← register 12
  let d ← IO.ofExcept (PlacementSet.discover rule limits partialItem partialItem)
  let one := (← IO.ofExcept (d.inputs partialKey)) ⟨0, by decide⟩
  retainUsing .managedWarm tx tx c one.call ⟨.realization one.intent, one.id, one.worker⟩
  reject (enroll partialItem partialKey)
  count partialKey 1
  -- Damage isolated fixture rows outside the supported writers.
  let corrupt := fun (k : Key) (op : Nat) =>
    tx s!"INSERT INTO {table} SELECT scope, {k.request}, 0, {op}, evidence FROM {table}
      WHERE request_id = {key.request} AND operation = 81" false
  discard <| corrupt partialKey 82
  reject (enroll partialItem partialKey)
  count partialKey 2
  discard <| corrupt lostKey 99
  reject (enroll lost lostKey)
  count lostKey 3
  let (changed, changedKey) ← register 13
  let replace : Sql.Postgres.Transaction := fun sql ro => do
    unless ro do
      discard <| tx s!"UPDATE hydra_realization_registration.bindings
        SET ordinal = '3' WHERE request_id = {changedKey.request}" false
    tx sql ro
  reject (Enrollment.retainRegistered replace c rule changed changedKey)
  count changedKey 0
  let (ambiguous, ambiguousKey) ← register 14
  let .registered _ ← registry.ensure {ambiguous with origin.selection := "sibling"}
    | throw (IO.userError "missing sibling")
  reject (enroll ambiguous ambiguousKey)
  count ambiguousKey 0
  IO.println "checked grouped PostgreSQL placement enrollment"
