module

public import HydraSystemLaws.Execution.Promotion.PartitionFence
public import HydraSystemLaws.Execution.DatabaseFailover
public import HydraCompletionLaws.Execution.BackendSubstitution.Refinement
import all HydraCompletionPromotion.Coordinator

/-!
# Deployed conformance across partition promotion and failover

Defines one unified deployment configuration (`DeployedTopology`) and one
shared execution trace (`DeployedExecution`) linking:
1. Partition-fence verification (`PartitionFence.check`) with the closed
   acknowledgement cut (`Acknowledgements.close`) and exclusive supervisor
   stop confirmation (`Supervisor.confirm`).
2. `Promotion.verify` producing `promotion : VerifiedPromotion` for that exact
   `request` and `fence`.
3. `Failover.Transfer.check` against that exact `promotion`, `oldWriter`,
   `freshWriter`, and `protectedAt`.
4. `AuthorityHandoff` transition to the promoted writer epoch `after`,
   permanently fencing `oldWriter.route.epoch`, preserving exposed terminal
   decisions on `transfer.reopened.decode`, allowing fresh commits on pending
   generations, and driving fair surviving executions starting at `states 0 = after`.
-/

namespace Hydra.Execution.DeployedConformance

open Hydra.Completion
open Hydra.Completion.Promotion (Request Fence Position VerifiedPromotion)
open Hydra.Completion.Promotion.PartitionFence (Cut Exclusion Acknowledgements Supervisor)
open Hydra.ConcurrentGrants (Invocation)
open Hydra.Persistence
open Hydra.Persistence.Failover (Writer Transaction Transfer replay)
open Hydra.Persistence.Sql (Cuts)

/-- One unified deployment configuration binding a single promotion request,
its off-writer acknowledgement cut, exclusive supervisor exclusion, verified
partition fence, verified promotion, and checked full-copy failover transfer. -/
public structure DeployedTopology where
  /-- Exact promotion request identifying scope, old writer, candidate writer,
  and required watermark. -/
  request : Request
  /-- Frozen acknowledgement watermark captured for `request`. -/
  cut : Cut
  /-- Off-writer acknowledgement register before and after closing `request`. -/
  ackBefore : Acknowledgements
  ackNext : Acknowledgements
  /-- Exclusive supervisor confirming durable stop of the old writer. -/
  sup : Supervisor
  /-- Verified partition fence joining `cut` and supervisor exclusion. -/
  fence : Fence
  /-- Candidate replay and activation observations verified for `promotion`. -/
  replayed : Promotion.Observation
  activated : Promotion.Observation
  /-- Verified promotion bound to `request`, `fence`, `replayed`, and `activated`. -/
  promotion : VerifiedPromotion
  /-- Pinned old and replacement physical writers. -/
  oldWriter : Writer
  freshWriter : Writer
  /-- Protected position observed on the reopened replacement image. -/
  protectedAt : Position
  /-- Full-copy database failover transfer covering both sides of the fence. -/
  transfer : Transfer
  /-- Closing acknowledgement admission freezes `cut`. -/
  ackClosed : ackBefore.close request = (some cut, ackNext)
  /-- The exclusive supervisor confirms durable stop for `request`. -/
  supExcluded : sup.confirm request = some ⟨request⟩
  /-- Joining `cut` and supervisor exclusion yields `fence`. -/
  fenceChecked : Promotion.PartitionFence.check request cut (sup.confirm request) = some fence
  /-- Verifying the joined promotion record produces `promotion`. -/
  verified : Promotion.verify ⟨request, fence, replayed, activated⟩ = some promotion
  /-- Full-copy failover passes against that exact `promotion`. -/
  transferChecked : transfer.check promotion oldWriter freshWriter protectedAt = true

/-- One shared execution across a `DeployedTopology`, tying the draining
authority handoff state and both call cohorts directly to `topo.transfer`. -/
public structure DeployedExecution (topo : DeployedTopology) where
  /-- Authority handoff state draining the old writer epoch. -/
  before : AuthorityHandoff.State Hydra.Persistence.Call
  /-- Caller invocations before and after the failover boundary. -/
  calls : List (Invocation Hydra.Persistence.Call Hydra.Persistence.Reply)
  more : List (Invocation Hydra.Persistence.Call Hydra.Persistence.Reply)
  /-- Linearization boundary separating pre- and post-failover cohorts. -/
  boundary : Nat
  firstCut : Cuts calls (topo.transfer.earlier.map Transaction.invocation)
  lastCut : Cuts more (topo.transfer.later.map Transaction.invocation)
  distinct : (calls.map Invocation.start).Disjoint (more.map Invocation.start)
  started : ∀ i ∈ calls, max i.start (firstCut.point i.start) ≤ boundary
  later : ∀ i ∈ topo.transfer.later.map Transaction.invocation, boundary ≤ lastCut.point i.start
  draining : before.admission = .draining
  epochAtClose : topo.oldWriter.route.epoch = before.authority.writer.epoch
  complete : before.authority.writer.observation = Transaction.calls topo.transfer.earlier

/-- End-to-end conformance over one unified `DeployedTopology` and
`DeployedExecution`:
1. The verified partition fence binds `topo.cut` and `topo.request` and flows
   unchanged into `topo.promotion`.
2. `topo.oldWriter` and `topo.freshWriter` match `topo.request` in scope and
   route with distinct physical incarnations, and the transfer covers
   `topo.cut.watermark` and `topo.activated.applied`.
3. The failover preserves the full explained history across `exec.calls ++ exec.more`,
   reaches a promoted serving state `after` at `topo.freshWriter.route.epoch`
   whose protected log equals both cohorts, and permanently fences
   `topo.oldWriter.route.epoch`.
4. Exposed terminal decisions remain `.terminal d` on `topo.transfer.reopened.decode`
   (never regressing to `.pending`), while pending generations can commit fresh work.
5. Both the closed acknowledgement register (`topo.ackNext`) and the exclusive
   supervisor (`topo.sup`) remain permanently fenced across all later transitions. -/
public theorem end_to_end_conformance
    (topo : DeployedTopology) (exec : DeployedExecution topo) :
    let fullLog := Transaction.calls topo.transfer.earlier ++ Transaction.calls topo.transfer.later
    topo.cut.request = topo.request ∧
    topo.fence = ⟨topo.request, topo.cut.watermark⟩ ∧
    topo.fence.watermark.Covers topo.request.watermark ∧
    topo.promotion.ready.request = topo.request ∧
    topo.promotion.ready.fence = topo.fence ∧
    topo.oldWriter.scope = topo.request.scope ∧
    topo.freshWriter.scope = topo.request.scope ∧
    topo.oldWriter.route = topo.request.expected ∧
    topo.freshWriter.route = topo.request.candidate ∧
    topo.oldWriter.incarnation ≠ topo.freshWriter.incarnation ∧
    topo.transfer.closed.position = topo.cut.watermark ∧
    topo.transfer.reopened.position = topo.protectedAt ∧
    topo.protectedAt.Covers topo.activated.applied ∧
    topo.transfer.closed.decode = topo.transfer.activated.decode ∧
    topo.transfer.reopened.decode = replay fullLog ∧
    InvocationHistory.Explains step History.empty (exec.calls ++ exec.more) fullLog ∧
    Retains (exec.calls ++ exec.more) ∧
    (∃ after : AuthorityHandoff.State Hydra.Persistence.Call,
      Relation.ReflTransGen AuthorityHandoff.State.Step exec.before after ∧
      after.route = some topo.freshWriter.route.epoch ∧
      after.authority.protectedLog = fullLog ∧
      ∀ future, Relation.ReflTransGen AuthorityHandoff.State.Step after future →
        ¬ future.CanUse topo.oldWriter.route.epoch ∧
        ∀ epoch snapshot, future.CanAuthorize epoch snapshot → fullLog <+: snapshot) ∧
    (∀ {i : Invocation Hydra.Persistence.Call Hydra.Persistence.Reply}
        (_ : i ∈ exec.calls ++ exec.more) {time : Nat} {answer : Hydra.Persistence.Reply}
        (_ : i.reply = some (time, answer)) {k : Key} {d : Outcome},
        Exposes i.call answer k d →
        topo.transfer.reopened.decode.read k = .terminal d ∧
          topo.transfer.reopened.decode.read k ≠ .pending ∧
          ∀ proposed, Sql.basic .postgres topo.transfer.reopened.decode (.resolve k proposed) =
            (.resolved (if proposed = d then .alreadyCommitted else .conflict),
              topo.transfer.reopened.decode)) ∧
    (∀ {k : Key}, topo.transfer.reopened.decode.read k = .pending → ∀ (proposed : Outcome),
      Sql.basic .postgres topo.transfer.reopened.decode (.resolve k proposed) =
        (.resolved .committed, Function.update topo.transfer.reopened.decode k (.terminal proposed))) ∧
    (∀ ackLater, Relation.ReflTransGen Acknowledgements.Step topo.ackNext ackLater →
      ackLater.watermark = topo.cut.watermark ∧
      ∀ scope writer pos, ackLater.authorize scope writer pos = (false, ackLater)) ∧
    (∀ supLater, Relation.ReflTransGen Supervisor.Step topo.sup supLater →
      supLater.heldBy = some topo.request ∧ supLater.stopped = true) := by
  intro fullLog
  obtain ⟨cutReq, _, fenceEq, fenceCovers⟩ := Promotion.PartitionFence.check_sound topo.fenceChecked
  have receipt := Completion.Promotion.receipt_of_verify topo.verified
  simp only [VerifiedPromotion.receipt, Completion.Promotion.Receipt.mk.injEq] at receipt
  have reqEq : topo.promotion.ready.request = topo.request := receipt.1
  have fenEq : topo.promotion.ready.fence = topo.fence := receipt.2.1
  have actEq : topo.promotion.activated = topo.activated := receipt.2.2.2
  obtain ⟨oldScope, freshScope, oldRoute, freshRoute, incNe, _, _, closedPos, _, _, _, _, reopenedPos, protCovers⟩ :=
    Transfer.writers topo.transferChecked
  rw [reqEq] at oldScope freshScope oldRoute freshRoute
  rw [fenEq, fenceEq] at closedPos
  rw [actEq] at protCovers
  obtain ⟨closedDec, reopenedDec, explained, retains, after, steps, route, logEq, fenced⟩ :=
    Transfer.history topo.transferChecked exec.firstCut exec.lastCut exec.distinct
      exec.started exec.later exec.draining exec.epochAtClose exec.complete
  obtain ⟨exposedPreserved, pendingCommits⟩ :=
    Transfer.resolution_retry_cases topo.transferChecked exec.firstCut exec.lastCut exec.distinct
      exec.started exec.later exec.draining exec.epochAtClose exec.complete
  refine ⟨cutReq, fenceEq, fenceCovers, reqEq, fenEq, oldScope, freshScope, oldRoute, freshRoute,
    incNe, closedPos, reopenedPos, protCovers, closedDec, reopenedDec, explained, retains,
    ⟨after, steps, route, logEq, fenced⟩, exposedPreserved, pendingCommits,
    fun ackLater hsteps =>
      let ⟨_, wm, auth, _⟩ := Acknowledgements.closed_fences_replies topo.ackClosed hsteps
      ⟨wm, auth⟩,
    fun supLater hsteps =>
      let ⟨lh, ls, _⟩ := Supervisor.confirm_excludes_commits topo.supExcluded supLater hsteps
      ⟨lh, ls⟩⟩

/-- Surviving service progress over one unified `DeployedTopology` and
`DeployedExecution`: failover reaches the promoted serving state `after`
(serving `topo.freshWriter.route.epoch`, protecting the full log, and
permanently fencing `topo.oldWriter.route.epoch`), and any infinite fair
execution of a matching controller starting at `states 0 = after` refines
`spec` and delivers a response for every pending obligation. -/
public theorem surviving_service_fences_and_progresses
    {Spec Label : Type*}
    (topo : DeployedTopology) (exec : DeployedExecution topo)
    {impl : Cslib.LTS (AuthorityHandoff.State Hydra.Persistence.Call) (Option Label)}
    {spec : Cslib.LTS Spec (Option Label)}
    {rel : AuthorityHandoff.State Hydra.Persistence.Call → Spec → Prop}
    {pending : Spec → Prop} {rank : Spec → Nat}
    {opportunity : AuthorityHandoff.State Hydra.Persistence.Call → Option Label →
      AuthorityHandoff.State Hydra.Persistence.Call → Prop}
    {answer : Label → Prop}
    {startS : Spec}
    (matchSim : Hydra.BackendSubstitution.Refinement.Match impl spec rel)
    (progress : Hydra.BackendSubstitution.Refinement.Response impl spec rel pending rank opportunity answer)
    (waiting : pending startS) :
    let fullLog := Transaction.calls topo.transfer.earlier ++ Transaction.calls topo.transfer.later
    Retains (exec.calls ++ exec.more) ∧
    ∃ after : AuthorityHandoff.State Hydra.Persistence.Call,
      Relation.ReflTransGen AuthorityHandoff.State.Step exec.before after ∧
      after.route = some topo.freshWriter.route.epoch ∧
      after.authority.protectedLog = fullLog ∧
      (∀ future, Relation.ReflTransGen AuthorityHandoff.State.Step after future →
        ¬ future.CanUse topo.oldWriter.route.epoch ∧
        ∀ epoch snapshot, future.CanAuthorize epoch snapshot → fullLog <+: snapshot) ∧
      ∀ (states : Cslib.ωSequence (AuthorityHandoff.State Hydra.Persistence.Call))
        (labels : Cslib.ωSequence (Option Label)),
        states 0 = after →
        rel after startS →
        impl.OmegaExecution states labels →
        ((∀ i, ¬ ∃ a, labels i = some a ∧ answer a) →
          ∀ n, ∃ i ≥ n, opportunity (states i) (labels i) (states (i + 1))) →
        (∃ t : Cslib.ωSequence Spec, t 0 = startS ∧ spec.OmegaExecution t labels ∧
          (∀ i, rel (states i) (t i))) ∧
        (∃ i a, labels i = some a ∧ answer a) := by
  intro fullLog
  obtain ⟨_, _, _, retains, after, steps, route, logEq, fenced⟩ :=
    Transfer.history topo.transferChecked exec.firstCut exec.lastCut exec.distinct
      exec.started exec.later exec.draining exec.epochAtClose exec.complete
  refine ⟨retains, after, steps, route, logEq, fenced,
    fun states labels h0 hrel omegaExec fair => ?_⟩
  have related : rel (states 0) startS := h0.symm ▸ hrel
  exact ⟨matchSim.omega related omegaExec,
    matchSim.recurring progress related waiting omegaExec fair⟩

end Hydra.Execution.DeployedConformance
