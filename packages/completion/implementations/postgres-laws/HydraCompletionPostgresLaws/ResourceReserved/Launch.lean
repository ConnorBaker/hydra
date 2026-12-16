module

public import HydraCompletionPostgres.ResourceReserved.Launch
import all HydraCompletionPostgres.ResourceReserved.Launch
import all HydraCompletionPostgres.ResourceReserved
import all HydraCompletionPostgres.Launch
import all HydraCompletionPostgres.Evidence
import all HydraCompletionSql.Codec
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

namespace Hydra.Completion.ResourceReservedPostgres.Launch

open Hydra.Agent.Recovery
open Hydra.Agent.RecoveryPostgres
local notation "Token" => ST.Internal.Void IO.RealWorld

/-- Grants, success decisions and the launch journal expose one history. -/
public theorem same_history (pool : Pool) :
    ∃ pin, pool.store.lineage = some pin ∧ pool.journal.lineage = some pin :=
  ⟨pool.adapter.lineage, rfl, rfl⟩

variable {pool : Pool} {key : Key} {d : GrantRecovery.Dispatch UInt64 UInt64 String}
    {s t : Token}

/-- An exact reply in the pinned pool transaction. -/
public def Returned (pool : Pool) (sql reply : String) (s t : Token) : Prop :=
  pool.adapter.execute sql false s = .ok reply t

/-- The exact call includes every component of the grant and both parts
of its execution identity. -/
public def ClaimReply (pool : Pool) (key : Key) (d : GrantRecovery.Dispatch UInt64 UInt64 String)
    (id : ExecutionIdentity) (s t : Token) : Prop :=
  let descriptor := bytea (Sql.encodeBlob d.descriptor.toUTF8)
  let boundary := bytea (Sql.encodeBlob id.boundary.toUTF8)
  let occurrence := bytea (Sql.encodeBlob id.occurrence.toUTF8)
  Returned pool s!"
    SELECT {LaunchHistory.named.table}.claim_launch({key.request}, {key.generation}, {d.operation}, {d.claimant},
      '{d.assignment}', {descriptor}, {boundary}, {occurrence});" "acquired" s t

/-- A fresh permission requires the acquisition reply to this exact
occurrence and dispatch in the pool's guarded transaction. -/
public theorem acquired {j : ManagedJournal UInt64 UInt64 String} {id : ExecutionIdentity}
    (exposed : pool.journal.managed = some j)
    (ok : j.claim key d id s = .ok .acquired t) :
    ClaimReply pool key d id s t := by
  simp only [Pool.journal, launchJournal, Option.some.injEq] at exposed
  subst j
  dsimp only at ok
  unfold claim at ok
  obtain ⟨descriptor, _, encoded, a⟩ := EST.bind_ok.mp ok
  obtain ⟨boundary, _, bound, b⟩ := EST.bind_ok.mp a
  obtain ⟨occurrence, _, parsed, c⟩ := EST.bind_ok.mp b
  obtain ⟨answer, _, ran, reply⟩ := EST.bind_ok.mp c
  unfold Sql.encodeDispatchDescriptor at encoded
  unfold encodePart at bound parsed
  dsimp only at encoded bound parsed reply
  split at encoded
  · contradiction
  cases encoded
  split at bound
  · contradiction
  cases bound
  split at parsed
  · contradiction
  cases parsed
  split at reply
  · cases reply
    exact ran
  all_goals cases reply

/-- The exact replay call received the retained success reply
for the supplied claimant, assignment and unmodified reference bytes. -/
public def ReplayReply (pool : Pool) (key : Key) (claimant : UInt64)
    (assignment : Authorized.Assignment) (value : ByteArray) (s t : Token) : Prop :=
  let reference := s!"decode('{Sql.encodeBlob value}', 'hex')"
  Returned pool s!"
    SELECT {ResourceReservedPostgres.table}.resolve_recoverable_request({key.request}, {key.generation}, {claimant},
      '{assignment}', '{Sql.outcomeName (Evidenced.Decision.succeeded value).status}', {reference})" "already-committed" s t

/-- Only the exact replay reply can confirm an existing success. -/
public theorem replay {claimant : UInt64} {assignment : Authorized.Assignment} {value : ByteArray}
    (ok : pool.store.resolve key claimant assignment (.succeeded value) s = .ok .alreadyCommitted t) :
    ReplayReply pool key claimant assignment value s t := by
  simp only [Pool.store, Postgres.Evidence.resolve] at ok
  split at ok
  · obtain ⟨_, _, h, _⟩ := EST.bind_ok.mp ok
    contradiction
  obtain ⟨reference, _, valid, rest⟩ := EST.bind_ok.mp ok
  obtain ⟨answer, _, ran, parsed⟩ := EST.bind_ok.mp rest
  cases valid
  unfold Sql.parseAuthorizedResolveResult at parsed
  split at parsed
  all_goals cases parsed
  exact ran

/-- A settlement targets only one held grant of this generation with the
specified assignment. It reports exactly one updated row. -/
public def SettlementReply (pool : Pool) (key : Key) (assignment : Authorized.Assignment)
    (s t : Token) : Prop :=
  Returned pool (lock ++ s!"
    WITH settled AS (
      UPDATE {table}.slot_grants AS s SET held = false FROM {table}.recoverable_grants AS g
      WHERE (s.request_id, s.generation, s.operation) = (g.request_id, g.generation, g.operation)
        AND s.held AND (g.request_id, g.generation) = ({key.request}, {key.generation})
        AND g.assignment::text = '{assignment}' RETURNING 1)
    SELECT count(*) FROM settled") "1" s t

/-- A positive settlement result uses the exact guarded update. A repeat
that updates zero rows cannot count as another release. -/
public theorem released {assignment : Authorized.Assignment}
    (ok : pool.store.release key assignment s = .ok true t) :
    SettlementReply pool key assignment s t := by
  simp only [Pool.store, release] at ok
  obtain ⟨answer, _, ran, reply⟩ := EST.bind_ok.mp ok
  split at reply
  all_goals cases reply
  exact ran

end Hydra.Completion.ResourceReservedPostgres.Launch
