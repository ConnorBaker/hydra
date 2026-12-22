module

public import HydraWebGatewayLaws.Jobsets.ShardReattachment
public import HydraRegistryShardSQLiteLaws.ShardAuthority.Recovery
public import HydraSystemLaws.RemoteEvaluationWork.NamedCapacity.Restart

/-!
# Web shard runtime refinement

Composes gateway relocation and reattachment laws (`Sharded.resolved`,
`Sharded.moved`, `Sharded.crossed`, `Sharded.observed`), protected
`ShardAuthority × ShardReportIdentity` recovery across restarts and
replacements (`Delegation.Joint.protected_recovery`), and shared
capacity overlap accounting and predecessor-only release
(`NamedCapacity.Restart.Grpc.Overlap.released`).
-/

namespace Hydra.Web.Jobsets.Sharded

open Hydra.Controller Hydra.Evaluator Hydra.WP
open Hydra.Controller.ShardAuthority
open Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc
open Hydra.Protocol.EvaluationPages
open Hydra.Protocol.EvaluationRecovery (Plan)
open Hydra.Capacity (load)
open Hydra.Completion.ResourceReservation (Store)

/-- Relate gateway relocation, opening validation, page-zero reattachment,
protected parent/child shard history recovery, and shared admission pool
overlap accounting:
1. relocation preserves producer authority, profile, and origin store, while
   binding the retained journal identity to the exact attempt and source;
2. moved openings suppress any fresh `Start` and mismatched openings abort
   before touching the evaluator;
3. a successful reattachment projects page zero to an accepted
   `EvaluationPages` observation with no admission receipt;
4. protected `ShardAuthority` recovery conserves the root scope across
   restarts and promotions with valid canonical citations;
5. overlapping predecessor and replacement holds preserve both charges within
   pool capacity, and releasing the predecessor leaves the replacement and
   unrelated load intact. -/
public theorem web_shard_runtime_refinement
    -- (1)-(3) Gateway relocation, guard, and page-zero reattachment
    {live : Option ShardConfig.Plan} {worker current : ShardConfig.Worker}
    {identity : JournalBinding.Identity} {input : ParallelEvaluation.Input}
    {expected binding source : ByteArray} {request supplied : Profiles.Request}
    {reader : Journal.Reader ByteArray ByteArray ByteArray}
    {guard : IO Unit} {original : IO (Except Grpc.Start.Error Profiles.Opening)}
    {opening : Profiles.Opening} {s t : ST.Internal.Void IO.RealWorld}
    (found : resolve live worker identity request.attempt source = some current)
    (boundInput : input.profileBindingFrom source = some expected)
    (different : supplied ≠ request ∨ binding ≠ expected)
    (reattached : reattach reader request.attempt source s = .ok (.ok opening) t)
    -- (4) Protected shard frontier & citation recovery
    {policy : String} {pin : Ledger.Roster} {c : Delegation.Config}
    {beforeProm afterProm : Hydra.AuthorityPromotion.State Ledger.Committed}
    {epoch : Nat} {priorLog fullLog : List Ledger.Committed}
    (boundCfg : Delegation.Joint.Bound policy pin c)
    (covered : priorLog <+: beforeProm.protectedLog)
    (promSteps : Relation.ReflTransGen Hydra.AuthorityPromotion.State.Step beforeProm afterProm)
    (served : afterProm.CanServe epoch fullLog)
    (checked : Delegation.Joint.Checked pin c fullLog)
    -- (5) Shared capacity overlap & predecessor-only release
    {plan : Plan} {store curStore : Store} {poolPin : String × String}
    {beforeSet bothSet remainingSet : Finset Slot}
    {limit : String → Nat} {charge : Slot → String → Nat}
    {rs rt : World}
    (overlap : Overlap plan store poolPin beforeSet bothSet limit charge)
    (reopened : scope curStore = some poolPin)
    (reflects : ReflectsRelease curStore bothSet remainingSet rs rt)
    (released : curStore.authority.release plan.previous.key plan.predecessor rs = .ok true rt) :
    -- Producer preservation
    (identity = JournalBinding.Identity.ofAttempt worker.authority request.attempt worker.originStore
        (Profiles.journalBinding expected input.operation) ∧
      current.authority = worker.authority ∧ current.profile = worker.profile ∧
      current.originStore = worker.originStore) ∧
    -- Moved suppression & mismatched opening refusal
    (openJournal true request binding source reader guard original request binding = (do
        guard
        return (← reattach reader request.attempt source).mapError fun cause =>
          .invalidReply s!"Relocated evaluator did not serve the original journal ({repr cause})") ∧
      ∃ message, openJournal true request expected source reader guard original supplied binding s =
        .ok (.error (.invalidRequest message)) s) ∧
    -- Page-zero reattachment observation
    (opening = .observed ∧ ∃ page, reader.readPage request.attempt 0 1 s = .ok (.page page) t ∧
      page.attempt = request.attempt ∧ page.source = source ∧
      Accepts (Cursor.initial request.attempt source) 1 page ∧ Exchange request.attempt source (.page page)) ∧
    -- Protected shard recovery
    (priorLog <+: fullLog ∧
      Delegation.Progress c (Delegation.Joint.restore c priorLog) (Delegation.Joint.restore c fullLog) ∧
      (Delegation.Joint.restore c fullLog).1.accounted c.policy.denote = c.policy.denote c.parent.root.scope ∧
      (Delegation.Joint.restore c fullLog).2.Valid) ∧
    -- Shared pool capacity & predecessor-only release
    (scope curStore = scope store ∧
      remainingSet = bothSet.erase (plan.previous.key, plan.predecessor) ∧
      (plan.previous.key, plan.predecessor + 1) ∈ remainingSet ∧
      ∀ r, load charge remainingSet r = load charge beforeSet r) := by
  have hres := resolved found boundInput
  have hmov := moved request binding source reader guard original
  have hcro := crossed (source := source) different true reader guard original s
  obtain ⟨hopen, page, hread, hatt, hsrc, hacc, hexch, _⟩ := observed reattached
  have hrec := Delegation.Joint.protected_recovery boundCfg covered promSteps served checked
  obtain ⟨hscope, _, hrem, hnext, hload⟩ := overlap.released reopened reflects released
  exact ⟨hres, ⟨hmov, hcro⟩, ⟨hopen, page, hread, hatt, hsrc, hacc, hexch⟩, hrec,
    ⟨hscope, hrem, hnext, hload⟩⟩

end Hydra.Web.Jobsets.Sharded
