module

public import HydraSystemLaws.Execution.Promotion.PartitionFence
public import HydraSystemLaws.Execution.Promotion.SharedWriter
public import HydraSystemLaws.Execution.ReplicatedController
public import HydraSystemLaws.Execution.DatabaseFailover
public import HydraCompletionLaws.Execution.BackendSubstitution.Refinement
import all HydraCompletionPromotion.Coordinator
import all HydraAuthorityLaws.Execution.GrantAuthorization
import all HydraSystemLaws.Store.PublicationRefinement
import all HydraSystemLaws.Execution.Promotion.SharedWriter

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

open Hydra.WP Promotion.SharedWriter
open Hydra.Store Hydra.Store.MutablePublication Hydra.Store.Retention

/-- **Open**, for each physical activation (including one with a lost reply).
Supply the independent inventory, claimant, gates, supervisor and WAL samples
at the effect, not at discovery. A successful consumption must cover *all*
these routes. Require the complete stopped source, not just acknowledged
commits. `history` includes every service's effects in the same batches;
observations on separately replicated resources need separate protection. -/
public def CompleteActivation {Entry : Type*} (s : Switch) (d : Consumed s) (ticket : Ticket)
    (inventory : Binding) (cuts : String → RouteCut) (sup : String → Supervisor)
    (closed : Request → AuthorityHandoff.State Entry) (history : String → Stream Entry)
    (inRecovery paused : Bool) (received replayed : Option Nat) : Prop :=
  let source := history inventory.sourcePin
  let target := history inventory.targetPin
  (∀ batch ∈ source.log ++ target.log, ∀ effect ∈ batch.effects,
    effect.1 ∈ inventory.plan.routes.map Request.scope) ∧
  (∀ batch ∈ target.log, batch.stop ≤ source.applied.offset) ∧
  inRecovery = true ∧ paused = false ∧
  received = some target.applied.offset ∧ replayed = received ∧
  s.consume ticket inventory cuts = some d ∧ d.observed = inventory ∧ d.cuts = cuts ∧
  (∃ r : Replay d Entry, r.history = history ∧ r.common = source.applied ∧ r.Closed closed) ∧
  ∀ q ∈ inventory.plan.routes,
    (sup q.scope).confirm q = some ⟨q⟩ ∧ (cuts q.scope).exclusion = some ⟨q⟩ ∧
    (closed q).authority.writer.observation = project source.log q.scope source.applied

/-- A fresh activation under this stronger policy cannot discard an
unacknowledged commit on *any* service or split a cross-service transaction.
At this pre-activation cut the standby may not invent a suffix either. -/
public theorem CompleteActivation.keeps_commits {Entry : Type*} {s : Switch} {ticket : Ticket}
    {inventory : Binding} {cuts : String → RouteCut} {sup : String → Supervisor}
    {closed : Request → AuthorityHandoff.State Entry} {history : String → Stream Entry}
    {recovery paused received replayed}
    {d : Consumed s} (safe : CompleteActivation s d ticket inventory cuts sup closed history recovery paused received replayed) :
    let source := history inventory.sourcePin
    let target := history inventory.targetPin
    source.log = target.log ∧ ∀ q ∈ inventory.plan.routes,
      (closed q).authority.writer.observation = project target.log q.scope target.applied := by
  intro source target
  obtain ⟨_, bounded, _, _, _, _, _, bound, _, ⟨r, rfl, common, _⟩, full⟩ := safe
  have same := r.same
  rw [← d.source, ← d.target, bound, common] at same
  have all (stream : Stream Entry) : through stream.log stream.applied.offset = stream.log :=
    List.filter_eq_self.mpr fun b mem => decide_eq_true (stream.bounded b mem)
  change through source.log source.applied.offset = through target.log source.applied.offset at same
  have stop : through target.log source.applied.offset = target.log :=
    List.filter_eq_self.mpr fun b mem => decide_eq_true (bounded b mem)
  rw [all, stop] at same
  refine ⟨same, fun q member => ?_⟩
  rw [(full q member).2.2, project, project, all, all]
  exact congrArg (List.flatMap _) same

open Hydra.Controller.Replicated
open Hydra.Semantics.FencedCell (Cell)

local notation "Submission" => String × Registry × Hydra.Fencing.Destination × Hydra.Fencing.Update Release × Retained

/-- **Open** correspondence between independent observations: dispatch of
an actual retained call, and physical writes. `dispatched a b` records the
issuer, selected arguments, outer call, and lock for a guarded body that
actually ran from `a` to `b`, before cleanup. An alternative body evaluated
from the same `a` is not a dispatch. A crash after rename must still be
accounted for even if the outer call never returns. -/
public def GuardedWrites (inventory : Binding)
    (configured : Set (Request × Registry × Hydra.Fencing.Destination))
    (dispatched : World → World → Set (Submission × World × IO.FS.Handle))
    (writes : World → World → Set Submission) : Prop :=
  (∀ a b actor registry id update pin outer lock,
    ((actor, registry, id, update, pin), outer, lock) ∈ dispatched a b →
    PublicationEntry registry update pin lock outer a ∧
      ∃ q, (q, registry, id) ∈ configured ∧
        (actor = inventory.sourcePin → update.epoch = q.expected.epoch)) ∧
  ∀ a b actor registry id update pin,
    (actor, registry, id, update, pin) ∈ writes a b ↔
      (∃ outer lock, ((actor, registry, id, update, pin), outer, lock) ∈ dispatched a b) ∧
      Renamed registry id update pin a b

/-- No audit row for an alternative call, even if its inner comparison
would have passed. A rejected selection cannot supply a guarded entry. -/
public theorem GuardedWrites.no_phantom {inventory configured dispatched writes}
    (covered : GuardedWrites inventory configured dispatched writes)
    {a b actor registry id update pin}
    (missing : (¬∃ outer lock, ((actor, registry, id, update, pin), outer, lock) ∈ dispatched a b) ∨
      ¬(update.next = releaseOf update.next.rank pin ∧ update.next.reference.toUTF8 = pin.handle.reference ∧
        update.next.roots ≠ #[])) :
    (actor, registry, id, update, pin) ∉ writes a b := by
  intro row
  obtain ⟨⟨outer, lock, ran⟩, _⟩ := (covered.2 _ _ _ _ _ _ _).mp row
  rcases missing with absent | rejected
  · exact absent ⟨outer, lock, ran⟩
  · exact rejected (covered.1 _ _ _ _ _ _ _ _ _ ran).1.selection

/-- Conversely the dispatched rename belongs to the audit, even when the
same call to `publish` ultimately fails during cleanup. -/
public theorem GuardedWrites.recorded_on_unlock_error {inventory configured dispatched writes}
    (covered : GuardedWrites inventory configured dispatched writes)
    {a b c outer actor registry id update pin lock err}
    (ran : ((actor, registry, id, update, pin), outer, lock) ∈ dispatched a b)
    (renamed : Renamed registry id update pin a b) (failed : lock.unlock b = .error err c) :
    (actor, registry, id, update, pin) ∈ writes a b ∧
      MutablePublication.publish registry id update pin outer = .error err c :=
  ⟨(covered.2 _ _ _ _ _ _ _).mpr ⟨⟨outer, lock, ran⟩, renamed⟩,
    (covered.1 _ _ _ _ _ _ _ _ _ ran).1.continuation.trans (renamed.failed_unlock failed)⟩

/-- **Open** physical correspondence. The operator supplies the immutable
incarnation registry for *all* published epochs, independently of the audit.
Index zero is the switch cut. Each route starts at its own closed state.
Successive observations must lie on one history; during withdrawal cached
calls still check the serving writer
at the effect. Later epochs need independent bindings, never the retired pin. -/
public def ServingHistory {Entry : Type*} (inventory : Binding)
    (closed : Request → AuthorityHandoff.State Entry)
    (authority : Nat → Request → AuthorityHandoff.State Entry)
    (owner : String → Nat → Option String)
    (issuers : Nat → List (String × Request × Nat)) : Prop :=
  (∀ q ∈ inventory.plan.routes,
    owner q.scope q.expected.epoch = some inventory.sourcePin ∧
    owner q.scope q.candidate.epoch = some inventory.targetPin ∧
    (∀ epoch, owner q.scope epoch = some inventory.sourcePin → epoch = q.expected.epoch) ∧
    Relation.ReflTransGen AuthorityHandoff.State.Step (closed q) (authority 0 q) ∧
    ∀ n, Relation.ReflTransGen AuthorityHandoff.State.Step (authority n q) (authority (n+1) q)) ∧
  ∀ n pin q epoch, (pin, q, epoch) ∈ issuers n → q ∈ inventory.plan.routes ∧
    (authority n q).CanUse epoch ∧ owner q.scope epoch = some pin

/-- The same chain that orders effects carries every protected observation
forward, even across intervening handoffs. -/
public theorem ServingHistory.cuts {Entry : Type*} {inventory closed authority owner issuers}
    (path : ServingHistory (Entry := Entry) inventory closed authority owner issuers)
    {q : Request} (member : q ∈ inventory.plan.routes) {i j : Nat} (order : i ≤ j) :
    Relation.ReflTransGen AuthorityHandoff.State.Step (authority i q) (authority j q) ∧
    (authority i q).authority.protectedLog <+: (authority j q).authority.protectedLog := by
  have steps : Relation.ReflTransGen AuthorityHandoff.State.Step (authority i q) (authority j q) := by
    induction order with
    | refl => exact .refl
    | step _ ih => exact ih.trans ((path.1 q member).2.2.2.2 _)
  exact ⟨steps, (AuthorityHandoff.State.projection.preserves_of_steps steps).2⟩

/-- **Open** provider correspondence. `tick` dates *effects*, not returns;
`sites` enumerates the independent configuration. This exercised profile
requires a subsequent SQL effect; pure outage is not a successful drill.
At every later sample all observed SQL issuers (including
admissions and reply authorizations) must refine the resource guard. The
registry lock orders each comparison with installation through **rename**,
not through successful unlock. A read before installation cannot authorize a
write crossing that boundary. The caller supplies the actual cut chronology. -/
public def EffectCoverage {Entry Site : Type*} [Nonempty Site]
    (inventory : Binding) (cut : World) (tick : World → Nat)
    (sites : Site → Request × Registry × Hydra.Fencing.Destination)
    (configured : Set (Request × Registry × Hydra.Fencing.Destination))
    (audit : World → List (String × Request × Nat))
    (dispatched : World → World → Set (Submission × World × IO.FS.Handle))
    (writes : World → World → Set Submission)
    (closed : Request → AuthorityHandoff.State Entry)
    (authority : Nat → Request → AuthorityHandoff.State Entry)
    (owner : String → Nat → Option String) (issuers : Nat → List (String × Request × Nat)) : Prop :=
  (Set.range sites = configured ∧
    (∀ t, tick cut ≤ tick t → issuers (tick t - tick cut) = audit t) ∧
    (∃ t, tick cut < tick t ∧ audit t ≠ []) ∧
    GuardedWrites inventory configured dispatched writes) ∧
  ServingHistory inventory closed authority owner issuers ∧
  (∀ a b actor registry id update pin, tick cut ≤ tick b →
    (actor, registry, id, update, pin) ∈ writes a b →
    ∃ q ∈ inventory.plan.routes, (q, registry, id) ∈ configured ∧
      (authority (tick b - tick cut) q).CanUse update.epoch ∧ owner q.scope update.epoch = some actor) ∧
  ∀ site, let (q, registry, id) := sites site
    q ∈ inventory.plan.routes ∧ q.valid = true ∧
    ∃ installStart installed, ∃ initial : Cell (Option Release),
      MutablePublication.install registry id q.candidate.epoch installStart = .ok () installed ∧
      tick installed ≤ tick cut ∧
      (∀ a b current, tick installed ≤ tick a →
        IO.FS.readFile (file registry id.name) a = .ok (encode registry id current) b →
        Relation.ReflTransGen Cell.Step (initial.install q.candidate.epoch) current) ∧
      (∀ actor update pin outer lock a b,
        ((actor, registry, id, update, pin), outer, lock) ∈ dispatched a b →
        tick cut ≤ tick b → tick installed ≤ tick a) ∧
      ∀ (pin : Retained) a b f, GuardedBy registry pin.handle.key pin f a b → tick cut ≤ tick a →
        GuardedBy registry pin.handle.key pin (fun start finish => tick installed ≤ tick start ∧ f start finish) a b

/-- A copied epoch cannot authorize another incarnation. The independent
registry must name the issuer at this exact serving cut; at the candidate
epoch this fixes the target pin of the physical switch. -/
public theorem issuer_at_cut {Entry Site : Type*} [Nonempty Site]
    {inventory cut tick sites configured audit dispatched writes closed authority owner issuers}
    (covered : EffectCoverage (Entry := Entry) (Site := Site) inventory cut tick sites
      configured audit dispatched writes closed authority owner issuers)
    {t pin q epoch} (after : tick cut ≤ tick t) (effect : (pin, q, epoch) ∈ audit t) :
    epoch = (authority (tick t - tick cut) q).authority.writer.epoch ∧
    owner q.scope (authority (tick t - tick cut) q).authority.writer.epoch = some pin ∧
    (epoch = q.candidate.epoch → pin = inventory.targetPin) := by
  rw [← covered.1.2.1 t after] at effect
  obtain ⟨mem, live, bound⟩ := covered.2.1.2 _ _ _ _ effect
  refine ⟨live.2, live.2 ▸ bound, fun eq => ?_⟩
  rw [eq] at bound
  exact Option.some.inj (bound.symm.trans (covered.2.1.1 _ mem).2.1)

/-- No old admission or commit in the independently audited issuer stream.
The resource must enforce the guard also for transactions admitted earlier. -/
public theorem old_issuer_excluded {Entry : Type*} {s : Switch} {ticket : Ticket} {inventory : Binding}
    {cuts : String → RouteCut} {sup : String → Supervisor}
    {closed : Request → AuthorityHandoff.State Entry} {history : String → Stream Entry}
    {recovery paused received replayed} {decision : Consumed s}
    (safe : CompleteActivation s decision ticket inventory cuts sup closed history recovery paused received replayed)
    {Site : Type*} [Nonempty Site] {cut tick sites configured audit dispatched writes authority owner issuers}
    (covered : EffectCoverage (Site := Site) inventory cut tick sites configured audit dispatched writes closed authority owner issuers)
    (t : World) (after : tick cut ≤ tick t) (q : Request) (epoch : Nat) :
    (inventory.sourcePin, q, epoch) ∉ audit t := by
  rw [← covered.1.2.1 t after]
  let n := tick t - tick cut
  intro observed
  have path := covered.2.1
  obtain ⟨mem, live, boundPin⟩ := path.2 n _ _ _ observed
  obtain ⟨_, _, owned, first, _⟩ := path.1 _ mem
  have reach := first.trans (path.cuts mem (Nat.zero_le n)).1
  obtain ⟨_, _, _, _, _, _, _, bound, _, ⟨r, _, _, valid⟩, _⟩ := safe
  rw [← bound] at mem
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (decision.prepared.permutation.mem_iff.mpr
    ((authorized decision.accepted).1.2.2.2.mem_iff.mpr mem))
  rw [(authorized decision.accepted).2.1] at he
  have excluded := AuthorityHandoff.State.cached_route_fenced (valid e he).1
    reach
  rw [(valid e he).2.1, ← owned _ boundPin] at excluded
  exact excluded live

/-- The serving incarnation of this scope at this precise cut excludes any
other writer, even one presenting the right epoch. At a later promotion the
new binding, not the first candidate's permanent ownership, matters. -/
public theorem unrelated_writer_excluded {Entry Site : Type*} [Nonempty Site]
    {inventory cut tick sites configured audit dispatched writes closed authority owner issuers}
    (covered : EffectCoverage (Entry := Entry) (Site := Site) inventory cut tick sites
      configured audit dispatched writes closed authority owner issuers)
    {t : World} {q : Request} {pin : String} (after : tick cut ≤ tick t)
    (foreign : owner q.scope (authority (tick t - tick cut) q).authority.writer.epoch ≠ some pin) (epoch : Nat) :
    (pin, q, epoch) ∉ audit t :=
  fun effect => foreign (issuer_at_cut covered after effect).2.1

/-- The numeric guard and an obligation only on the old issuer would admit
a third process at the candidate epoch. On that same authority history the
candidate is admitted and substituting the third process violates coverage. -/
public theorem copied_epoch :
    let q : Request := ⟨"move", "jobs", ⟨"primary", 1⟩, ⟨"standby", 2⟩, ⟨"db", 10⟩⟩
    let inventory : Binding := ⟨⟨"move", "primary", "standby", [q]⟩, "old", "target"⟩
    let old : AuthorityHandoff.State Nat := ⟨⟨⟨1, []⟩, [], List.prefix_rfl⟩, .fenced⟩
    let live : AuthorityHandoff.State Nat := ⟨⟨⟨2, []⟩, [], List.prefix_rfl⟩, .serving⟩
    let owner := fun (_ : String) (epoch : Nat) => if epoch = 1 then some "old" else if epoch = 2 then some "target" else none
    let observed := fun pin (_ : Nat) => [(pin, q, q.candidate.epoch)]
    let valid := fun pin => ServingHistory inventory (fun _ => old) (fun _ _ => live) owner (observed pin)
    live.CanUse q.candidate.epoch ∧ ("third" = inventory.sourcePin → q.candidate.epoch = q.expected.epoch) ∧
    valid inventory.targetPin ∧ ¬valid "third" := by
  intro q inventory old live owner observed valid
  have use : live.CanUse q.candidate.epoch := ⟨by decide, rfl⟩
  refine ⟨use, by decide, ⟨?_, ?_⟩, fun bad => ?_⟩
  · intro request member
    obtain rfl := List.mem_singleton.mp member
    refine ⟨rfl, rfl, ?_, .single (.publish old rfl ⟨2, []⟩ ⟨by decide, List.prefix_rfl⟩), fun _ => .refl⟩
    intro epoch owned
    by_cases same : epoch = 1
    · exact same
    · by_cases next : epoch = 2 <;> simp [owner, same, next, inventory] at owned
  · intro n pin request epoch member
    obtain ⟨rfl, rfl, rfl⟩ := (show pin = inventory.targetPin ∧ request = q ∧ epoch = q.candidate.epoch by
      simpa [observed] using member)
    exact ⟨List.mem_singleton_self _, use, rfl⟩
  · have bound := (bad.2 0 "third" q q.candidate.epoch (List.mem_singleton_self _)).2.2
    exact (by decide : (some "target" : Option String) ≠ some "third") bound

/-- Both cuts are independently reachable after one switch. The later one
protects an extra observation. Reversing their order is not a legal history,
even though neither the serving writer nor its applied log changes. -/
public theorem reversed_cuts :
    let old : AuthorityHandoff.State Nat := ⟨⟨⟨1, []⟩, [], List.prefix_rfl⟩, .fenced⟩
    let early : AuthorityHandoff.State Nat := ⟨⟨⟨2, [7]⟩, [], List.nil_prefix⟩, .serving⟩
    let later : AuthorityHandoff.State Nat := ⟨⟨⟨2, [7]⟩, [7], List.prefix_rfl⟩, .serving⟩
    Relation.ReflTransGen AuthorityHandoff.State.Step old early ∧
    Relation.ReflTransGen AuthorityHandoff.State.Step old later ∧
    early.Step later ∧ ¬ Relation.ReflTransGen AuthorityHandoff.State.Step later early := by
  intro old early later
  have first : Relation.ReflTransGen AuthorityHandoff.State.Step old early :=
    .single (.publish old rfl ⟨2, [7]⟩ ⟨by decide, List.nil_prefix⟩)
  have advance : early.Step later :=
    .authorize early 2 [7] ⟨⟨by decide, rfl⟩, rfl, List.nil_prefix, List.prefix_rfl⟩
  refine ⟨first, first.tail advance, advance, fun reversal => ?_⟩
  have impossible : [7] <+: ([] : List Nat) := (AuthorityHandoff.State.projection.preserves_of_steps reversal).2
  simp at impossible

/-- Every registered name rejects stale calls started after the switch and
also stale physical renames ending after it, even if the comparison started
before the switch or unlocking the registry subsequently failed. -/
public theorem stale_effects_excluded {Entry Site : Type*} [Nonempty Site]
    {inventory cut tick sites configured audit dispatched writes closed authority owner issuers}
    (covered : EffectCoverage (Entry := Entry) (Site := Site) inventory cut tick sites
      configured audit dispatched writes closed authority owner issuers)
    (site : Site) (update : Hydra.Fencing.Update Release) (pin : Retained) (a b : World) :
    let (q, registry, id) := sites site
    update.epoch ≤ q.expected.epoch →
      (tick cut ≤ tick a → MutablePublication.publish registry id update pin a ≠ .ok () b) ∧
      (tick cut ≤ tick b → ∀ actor outer lock,
        ((actor, registry, id, update, pin), outer, lock) ∈ dispatched a b →
        ¬ Renamed registry id update pin a b) := by
  obtain ⟨_, valid, _, installed, initial, _, _, reads, ordered, guards⟩ := covered.2.2.2 site
  intro older
  have stale := older.trans_lt (Request.epoch_advances valid)
  constructor
  · intro started
    apply stale_publish_refused stale
    intro bad
    have timed := guards pin a b _ bad started
    unfold GuardedBy at timed
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨late, current, _, read, low⟩, _⟩ := timed
    exact low.not_ge ((Nat.le_max_right _ _).trans (Cell.epoch_le_of_steps (reads _ _ current late read)))
  · intro ended actor outer lock ran write
    obtain ⟨current, _, _, _, read, accepted, _⟩ := write.checked
    exact (delayed_after_install (reads _ _ _ (ordered _ _ _ _ _ _ _ ran ended) read) _ _ update stale).1 accepted

/-- The issuing incarnation at a physical rename must be the same one
as for other effects at its cut. This does not assume an SQL receipt or
successful unlock for the rename. -/
public theorem rename_issuer_at_cut {Entry Site : Type*} [Nonempty Site]
    {inventory cut tick sites configured audit dispatched writes closed authority owner issuers}
    (covered : EffectCoverage (Entry := Entry) (Site := Site) inventory cut tick sites
      configured audit dispatched writes closed authority owner issuers)
    {a b actor registry id update pin} (after : tick cut ≤ tick b)
    (effect : (actor, registry, id, update, pin) ∈ writes a b) :
    ∃ q, (q, registry, id) ∈ configured ∧
      owner q.scope (authority (tick b - tick cut) q).authority.writer.epoch = some actor ∧
      (update.epoch = q.candidate.epoch → actor = inventory.targetPin) := by
  obtain ⟨q, member, site, live, bound⟩ := covered.2.2.1 _ _ _ _ _ _ _ after effect
  refine ⟨q, site, live.2 ▸ bound, fun eq => ?_⟩
  rw [eq] at bound
  exact Option.some.inj (bound.symm.trans (covered.2.1.1 _ member).2.1)

/-- Issuer and destination observations are checked against the independent
physical audit, not inferred from successful replies. `writes` spans the
interval from the locked comparison to rename (even on failed unlock). -/
public theorem old_rename_excluded {Entry Site : Type*} [Nonempty Site]
    {inventory cut tick sites configured audit dispatched writes closed authority owner issuers}
    (covered : EffectCoverage (Entry := Entry) (Site := Site) inventory cut tick sites
      configured audit dispatched writes closed authority owner issuers)
    {a b : World} (after : tick cut ≤ tick b) (registry id update pin) :
    (inventory.sourcePin, registry, id, update, pin) ∉ writes a b := by
  intro physical
  have correspondence := covered.1.2.2.2
  obtain ⟨⟨outer, lock, ran⟩, rename⟩ := (correspondence.2 _ _ _ _ _ _ _).mp physical
  obtain ⟨_, q, site, owned⟩ := correspondence.1 _ _ _ _ _ _ _ _ _ ran
  rw [← covered.1.1] at site
  obtain ⟨i, eq⟩ := site
  have denied := stale_effects_excluded covered i update pin a b
  rw [eq] at denied
  exact (denied (owned rfl).le).2 after _ _ _ ran rename

/-- A comparison starting before the switch with a late rename and failed
unlock exposes a real coverage violation, not a safely refused write. -/
public theorem crossing_unlock_failure {Entry Site : Type*} [Nonempty Site]
    {inventory : Binding} {cut : World} {tick : World → Nat}
    {sites : Site → Request × Registry × Hydra.Fencing.Destination}
    {dispatched : World → World → Set (Submission × World × IO.FS.Handle)}
    {configured audit writes closed authority owner issuers}
    (site : Site) (update : Hydra.Fencing.Update Release) (pin : Retained)
    {a b c outer : World} {actor : String} {lock : IO.FS.Handle} {err : IO.Error}
    (crossing : tick a < tick cut ∧ tick cut ≤ tick b) (failed : lock.unlock b = .error err c) :
    let (q, registry, id) := sites site
    ((actor, registry, id, update, pin), outer, lock) ∈ dispatched a b →
    PublicationEntry registry update pin lock outer a →
    update.epoch ≤ q.expected.epoch → Renamed registry id update pin a b →
    MutablePublication.publish registry id update pin outer = .error err c ∧
      ¬ EffectCoverage (Entry := Entry) (Site := Site) inventory cut tick sites
        configured audit dispatched writes closed authority owner issuers := by
  intro ran entered stale renamed
  exact ⟨entered.continuation.trans (renamed.failed_unlock failed), fun covered =>
    (stale_effects_excluded covered site update pin a b stale).2 crossing.2 _ _ _ ran renamed⟩

/-- **Open** correspondence at each actual fresh non-cooperative switch.
`effects` enumerates physical promotions attributable to this activation
call, not successful replies; it must include crashes, delayed commands and
lost responses. A replay that only confirms an existing writer is not a
fresh effect. Inputs come from the same independent observation at `cut`. -/
public def GuardedActivation {Entry Site : Type*} [Nonempty Site] (backend : Promotion.Backend)
    (ready : Promotion.Ready) (a cut : World)
    (effects : Promotion.Ready → World → EST.Out IO.Error IO.RealWorld (Option Promotion.Observation) → Set World)
    (switch : World → Switch) (ticket : World → Ticket) (inventory : World → Binding)
    (cuts : World → String → RouteCut) (sup : World → String → Supervisor)
    (closed : World → Request → AuthorityHandoff.State Entry)
    (history : World → String → Stream Entry) (recovery paused : World → Bool)
    (received replayed : World → Option Nat) (tick : World → Nat)
    (sites : Site → Request × Registry × Hydra.Fencing.Destination)
    (configured : Set (Request × Registry × Hydra.Fencing.Destination))
    (audit : World → List (String × Request × Nat))
    (dispatched : World → World → Set (Submission × World × IO.FS.Handle))
    (writes : World → World → Set Submission)
    (authority : Nat → Request → AuthorityHandoff.State Entry)
    (owner : String → Nat → Option String) (issuers : Nat → List (String × Request × Nat)) : Prop :=
  cut ∈ effects ready a (backend.activate ready a) ∧
  ready ∈ (switch cut).evidence ∧
  EffectCoverage (inventory cut) cut tick sites configured audit dispatched writes (closed cut) authority owner issuers ∧
  ∃ decision, CompleteActivation (switch cut) decision (ticket cut) (inventory cut)
    (cuts cut) (sup cut) (closed cut) (history cut) (recovery cut) (paused cut) (received cut) (replayed cut)

/-- Checked physical authorization is immutable. A retry after staging may
sample the same target already in the writer role; only *installation* fixes
the replay fields in the historical route receipt. No second consumption. -/
public def Confirmed {s : Switch} (decision : Consumed s) (inventory : Binding)
    (installed : VerifiedPromotion) : Prop :=
  ∃ initial, decision.recover inventory installed.activated = some initial ∧
    installed.ready.request = initial.ready.request ∧ installed.ready.fence = initial.ready.fence ∧
    (installed.ready.replayed = initial.ready.replayed ∨
      (installed.ready.replayed.role = .writer ∧
       installed.ready.replayed.applied.Covers initial.ready.replayed.applied))

/-- A refreshed writer observation retains the standby authorization, exact
operation, old and new pins and original final fence. -/
public theorem Confirmed.original {s : Switch} {decision : Consumed s} {inventory : Binding}
    {p : VerifiedPromotion} (ok : Confirmed decision inventory p) :
    inventory.sourcePin = s.binding.sourcePin ∧ inventory.targetPin = s.binding.targetPin ∧
    ∃ e ∈ s.evidence, e.replayed.role = .standby ∧ e.request = p.ready.request ∧
      e.fence = p.ready.fence ∧ p.activated.applied.Covers e.replayed.applied := by
  obtain ⟨initial, recovered, req, fence, _⟩ := ok
  obtain ⟨_, source, target, mem, eq, _⟩ := Consumed.recovered recovered
  obtain ⟨_, same, bound⟩ := authorized decision.accepted
  rw [← same] at mem
  exact ⟨source, target, _, same ▸ mem, (bound _ mem).2.2, req.symm, fence.symm,
    eq ▸ initial.activatedPosition⟩

/-- Rechecking an advanced writer after a crash can produce a different
installation receipt for the same authorization. The authorization is not
itself an install receipt: its original replay field is still standby. -/
public theorem confirmed_refresh {s : Switch} {decision : Consumed s} {inventory : Binding}
    {initial installed : VerifiedPromotion}
    (original : decision.recover inventory installed.activated = some initial)
    (operation : installed.ready.request = initial.ready.request)
    (cut : installed.ready.fence = initial.ready.fence)
    (writer : installed.ready.replayed.role = .writer)
    (advanced : installed.ready.replayed.applied.Covers initial.ready.replayed.applied) :
    Confirmed decision inventory installed ∧ installed.receipt ≠ initial.receipt := by
  obtain ⟨_, _, _, member, _⟩ := Consumed.recovered original
  obtain ⟨_, same, bound⟩ := authorized decision.accepted
  rw [← same] at member
  refine ⟨⟨initial, original, operation, cut, .inr ⟨writer, advanced⟩⟩, fun eq => ?_⟩
  have role : installed.ready.replayed.role = initial.ready.replayed.role :=
    congrArg (fun r : Promotion.Receipt => r.replayed.role) eq
  rw [writer, (bound _ member).2.2] at role; contradiction

/-- **Open** realization across restart, with the installed receipt (possibly
observed on exact retry). `publishedAt` is the actual route-installation cut
in invocation coordinates; `publication` its independently sampled database
position. The gate image excludes the unanswered suffix at stop. No new
service transaction through activation or publication belongs in `later`. -/
public def RecoveredService {Entry : Type*} (routes : Promotion.Routes) (backend : Promotion.Backend)
    (p : VerifiedPromotion) (a b : World) {s : Switch} (decision : Consumed s) (inventory : Binding)
    (history : String → Stream Entry) (restart : Stream Entry) (publication : Position) (publishedAt : Nat)
    (decode : Entry → Option Transaction) (gate : Failover.Image) (x : Transfer)
    (calls more : List (Invocation Call Reply)) (committed : Nat → Bool) (admittedAt : Nat → Nat) : Prop :=
  let source := history inventory.sourcePin
  let target := history inventory.targetPin
  let q := p.ready.request
  let atCut := fun pos => (project restart.log q.scope pos).filterMap decode
  Confirmed decision inventory p ∧
  Promotion.run routes backend q a = .ok (.published p.receipt) b ∧
  through restart.log target.applied.offset = target.log ∧
  restart.applied.Covers publication ∧ publication.Covers p.activated.applied ∧
  p.activated.applied.Covers target.applied ∧
  (project source.log q.scope source.applied).filterMap decode = x.earlier ∧
  atCut p.activated.applied = x.earlier ∧ atCut publication = x.earlier ∧
  atCut restart.applied = x.earlier ++ x.later ∧
  x.checkStopped p ⟨q.scope, q.expected, inventory.sourcePin⟩ ⟨q.scope, q.candidate, inventory.targetPin⟩
    source.applied restart.applied gate ((project source.log q.scope p.ready.fence.watermark).filterMap decode) ∧
  ∃ (first : Cuts calls (x.earlier.map Transaction.invocation))
      (last : Cuts more (x.later.map Transaction.invocation)) (before : AuthorityHandoff.State Call),
    first.committed = committed ∧ last.committed = committed ∧
    (calls.map Invocation.start).Disjoint (more.map Invocation.start) ∧
    (∀ i ∈ calls, max i.start (first.point i.start) ≤ publishedAt) ∧
    (∀ i ∈ x.later.map Transaction.invocation, publishedAt < admittedAt i.start ∧
      i.start ≤ admittedAt i.start ∧ admittedAt i.start ≤ last.point i.start) ∧
    before.admission = .draining ∧ q.expected.epoch = before.authority.writer.epoch ∧
    before.authority.writer.observation = Transaction.calls x.earlier ∧
    before.authority.protectedLog = Transaction.calls
      ((project source.log q.scope p.ready.fence.watermark).filterMap decode)

/-- A recovered service with caller and commit records on that same switch
preserves the physical history through restart and explains the caller
observations. Even an unanswered resolution committed before the switch
has a transaction in this audit, and its *actual* result binds later retries. -/
public theorem recovered_retry {Entry : Type*} {s : Switch} {ticket : Ticket} {inventory : Binding}
    {cuts : String → RouteCut} {sup : String → Supervisor}
    {closed : Request → AuthorityHandoff.State Entry} {history : String → Stream Entry}
    {recovery paused received replayed} {decision : Consumed s}
    (safe : CompleteActivation s decision ticket inventory cuts sup closed history recovery paused received replayed)
    {routes backend p a b restart publication publishedAt decode gate x calls more committed admittedAt}
    (service : RecoveredService routes backend p a b decision inventory history restart publication publishedAt
      decode gate x calls more committed admittedAt) :
    through restart.log (history inventory.targetPin).applied.offset = (history inventory.sourcePin).log ∧
    gate.decode = replay (Transaction.calls ((project (history inventory.sourcePin).log
      p.ready.request.scope p.ready.fence.watermark).filterMap decode)) ∧
    x.closed.decode = x.activated.decode ∧
    InvocationHistory.Explains step History.empty (calls ++ more)
      (Transaction.calls x.earlier ++ Transaction.calls x.later) ∧ Retains (calls ++ more) ∧
    ∀ i ∈ calls, committed i.start = true → ∃ tx ∈ x.earlier, tx.invocation = i ∧
      ∀ k d, Exposes i.call tx.result k d → x.reopened.decode.read k = .terminal d ∧
        ∀ proposed, Sql.basic .postgres x.reopened.decode (.resolve k proposed) =
          (.resolved (if proposed = d then .alreadyCommitted else .conflict), x.reopened.decode) := by
  obtain ⟨_, _, same, _, _, _, _, _, _, _, checked, first, last, before, rfl, _, distinct,
    started, later, draining, epoch, complete, _⟩ := service
  have stopped := (Transfer.stopped_images checked).2.2
  obtain ⟨copied, _, explained, retains, _⟩ := Transfer.historyAt stopped first last distinct started
    (fun i hi => (later i hi).1.le.trans (later i hi).2.2) draining epoch complete
  refine ⟨same.trans safe.keeps_commits.1.symm, (Transfer.stopped_images checked).1,
    copied, explained, retains, fun i mem took => ?_⟩
  obtain ⟨tx, present, rfl⟩ := List.mem_map.mp (first.included.mem_iff.mpr
    (List.mem_filter.mpr ⟨mem, by simp [took]⟩))
  exact ⟨tx, present, rfl, fun _ _ => Transfer.retry_at_stop stopped (List.mem_append_left _ present)⟩

/-- Even after a valid old receipt has been recovered, the route service
withholds the release callback if its candidate or watermark has changed. -/
public theorem no_historical_release (store : PromotionRoute.Store) (p : VerifiedPromotion)
    (release : Promotion.Receipt → IO Bool) {s t : World} {view : PromotionRoute.View}
    (observed : store.observe p.ready.request.scope s = .ok view t)
    (changed : view ≠ .active p.ready.request.candidate p.ready.fence.watermark) :
    store.releaseIfCurrent p.receipt release s = .ok none t := by
  simp only [PromotionRoute.Store.releaseIfCurrent, VerifiedPromotion.receipt,
    EIO.bind_of_ok _ observed, changed, ↓reduceIte]
  exact EIO.pure_eq _ _

end Hydra.Execution.DeployedConformance
