module

public import HydraCompletionLaws.PromotionRefinement
public import HydraSemantics.FencedCell
public import Mathlib.Data.List.Perm.Basic
public import HydraSystemLaws.Execution.Promotion.PartitionFence
public import HydraCompletionLaws.PromotionRoute
import all HydraCompletionPromotion.Coordinator
import all HydraAuthorityLaws.AuthorityHandoff
import all HydraCompletionLaws.PromotionRoute
import all HydraSystemLaws.Execution.Promotion.PartitionFence
import Mathlib.Data.List.Infix

/-!
# Shared writer promotion

Several independently observed journals can share a physical writer. One
physical promotion then affects every scope on that writer. Its preparation
needs an exact fence and an applied successor observation for each affected
scope. The supervisor serializes consumption with observations of the actual
route authorities, and replay interprets each route on one interleaved commit
history per physical incarnation.
-/

namespace Hydra.Completion.Promotion.SharedWriter

open Hydra.Semantics.FencedCell (Cell)

/-- One checked pre-activation observation for each request in a frozen
inventory. Each affected scope occurs once. -/
public structure Prepared (inventory : List Request) where
  private mk ::
  /-- Checked fencing and applied replay observations. -/
  evidence : List Ready
  /-- A physical promotion must have a declared scope. -/
  nonempty : inventory ≠ []
  /-- The inventory identifies each affected scope exactly once. -/
  uniqueScopes : (inventory.map Request.scope).Nodup
  /-- The observations correspond to exactly the retained requests. -/
  permutation : (evidence.map Ready.request).Perm inventory

/-- Check the observations against the whole supplied inventory before
triggering one physical promotion. The provider freezes membership until
the effect and validates the writer and candidate identities. -/
public def check (inventory : List Request) (evidence : List Ready) : Option (Prepared inventory) :=
  if covered : inventory ≠ [] ∧ (inventory.map Request.scope).Nodup ∧
      (evidence.map Ready.request).Perm inventory then
    some ⟨evidence, covered.1, covered.2.1, covered.2.2⟩
  else none

/-- A checked batch contains evidence for the exact request of every affected
scope. The full request includes its expected epoch, candidate and watermark. -/
public theorem Prepared.readyFor {inventory : List Request} (prepared : Prepared inventory)
    {request : Request} (affected : request ∈ inventory) :
    ∃ evidence ∈ prepared.evidence, evidence.request = request :=
  List.mem_map.mp (prepared.permutation.mem_iff.mpr affected)

/-- One missing exact observation prevents activation of the shared writer. -/
public theorem check_rejects_omission {inventory : List Request} {evidence : List Ready} {request : Request}
    (affected : request ∈ inventory) (omitted : request ∉ evidence.map Ready.request) :
    check inventory evidence = none := by
  unfold check; split
  · rename_i accepted; exact (omitted (accepted.2.2.mem_iff.mpr affected)).elim
  · rfl

/-- If each retained cut denotes its closed scope and the applied observations
denote covering prefixes, one activation has the journal precondition of
every affected scope. This covers the scopes independently. -/
public theorem Prepared.permits_all {inventory : List Request} (prepared : Prepared inventory)
    (before : Request → AuthorityHandoff.State Entry) (journal : Request → Position → List Entry)
    (closed : ∀ evidence ∈ prepared.evidence, (before evidence.request).admission = .fenced)
    (oldEpoch : ∀ evidence ∈ prepared.evidence, (before evidence.request).authority.writer.epoch = evidence.request.expected.epoch)
    (finalCut : ∀ evidence ∈ prepared.evidence, (before evidence.request).authority.protectedLog = journal evidence.request evidence.fence.watermark)
    (appliedPrefix : ∀ evidence ∈ prepared.evidence, evidence.replayed.applied.Covers evidence.fence.watermark →
      journal evidence.request evidence.fence.watermark <+: journal evidence.request evidence.replayed.applied) :
    ∀ request ∈ inventory, ∃ evidence ∈ prepared.evidence, evidence.request = request ∧
      (before request).admission = .fenced ∧
      (before request).authority.CanPromote ⟨request.candidate.epoch, journal request evidence.replayed.applied⟩ := by
  intro request affected; obtain ⟨evidence, member, rfl⟩ := prepared.readyFor affected
  exact ⟨evidence, member, rfl, closed evidence member, oldEpoch evidence member ▸ Request.epoch_advances evidence.valid,
    (finalCut evidence member).symm ▸ appliedPrefix evidence member evidence.replayedPosition⟩

/-- Two scopes can share a writer while protecting different journal
prefixes. Fencing and covering one can leave a cached old route authoritative
for the other, whose observations the candidate would lose. -/
public theorem scope_fence_does_not_cover_shared_writer :
    ∃ (fenced omitted : AuthorityHandoff.State Nat) (candidate : Cell (List Nat)),
      fenced.admission = .fenced ∧ fenced.authority.CanPromote candidate ∧
      omitted.CanAuthorize 0 [1] ∧ ¬ omitted.authority.CanPromote candidate := by
  let fenced : AuthorityHandoff.State Nat := ⟨⟨⟨0, [0]⟩, [0], List.prefix_rfl⟩, .fenced⟩
  let omitted : AuthorityHandoff.State Nat := ⟨⟨⟨0, [1]⟩, [1], List.prefix_rfl⟩, .serving⟩
  let candidate : Cell (List Nat) := ⟨1, [0]⟩
  have lost : ¬ ([1] : List Nat) <+: [0] := by decide
  exact ⟨fenced, omitted, candidate, rfl, ⟨Nat.zero_lt_one, List.prefix_rfl⟩,
    ⟨⟨AuthorityHandoff.Admission.noConfusion, rfl⟩, rfl, List.prefix_rfl, List.prefix_rfl⟩,
    fun allowed => lost allowed.2⟩

/-- The supervisor pins one physical operation, its endpoints and the
entire list of independent routes before accepting replay evidence. -/
public structure Plan where
  transfer : String
  source : String
  target : String
  routes : List Request
  deriving DecidableEq, Repr

/-- Changes by the membership manager during a switch can reorder the
listing, but must preserve the binding and every exact route request. -/
@[expose] public def Plan.Same (a b : Plan) : Prop :=
  a.transfer = b.transfer ∧ a.source = b.source ∧ a.target = b.target ∧ a.routes.Perm b.routes

public instance (a b : Plan) : Decidable (a.Same b) :=
  inferInstanceAs (Decidable (a.transfer = b.transfer ∧ a.source = b.source ∧
    a.target = b.target ∧ a.routes.Perm b.routes))

/-- The same comparison guards membership updates and the physical effect.
The deployment must mediate every change, including administrator changes. -/
public def Plan.update (held proposed : Plan) : Plan :=
  if held.Same proposed then proposed else held

/-- Any sequence of mediated changes preserves the whole inventory,
including intermediate states before activation. -/
public theorem Plan.frozen (held : Plan) (changes : List Plan) :
    held.Same (changes.foldl Plan.update held) := by
  induction changes generalizing held with
  | nil => exact ⟨rfl, rfl, rfl, List.Perm.refl _⟩
  | cons next _ ih =>
    simp only [List.foldl_cons, update]
    split
    · next same =>
      obtain ⟨id, source, target, routes⟩ := ih next
      exact ⟨same.1.trans id, same.2.1.trans source, same.2.2.1.trans target, same.2.2.2.trans routes⟩
    · exact ih held

/-- A fresh promotion must target one standby. Writer-role observations
can be useful for recovery, but cannot justify another physical effect. -/
@[expose] public def Plan.matches (plan : Plan) (e : Ready) : Bool :=
  e.request.expected.writer == plan.source && e.request.candidate.writer == plan.target &&
    decide (e.replayed.role = .standby)

/-- Recheck the retained inventory and the physical endpoints under the
supervisor's activation lock. Compare evidence with the retained requests,
even if a caller shortened both its proposed inventory and evidence. -/
public def authorize (retained observed : Plan) (evidence : List Ready) :
    Option (Prepared retained.routes) :=
  if retained.Same observed ∧ !retained.transfer.isEmpty ∧
      retained.source ≠ retained.target ∧ evidence.all retained.matches then
    check retained.routes evidence
  else none

/-- The manager calls one activation on the retained physical pair. Route
publication and subsequent admission remain separate per-scope effects. -/
public def activate (retained observed : Plan) (evidence : List Ready)
    (promote : Plan → IO α) : IO (Option α) :=
  match authorize retained observed evidence with
  | none => pure none
  | some _ => some <$> promote retained

variable {retained observed : Plan} {evidence : List Ready}
  {prepared : Prepared retained.routes}

/-- An omitted scope, changed request, transfer or endpoint cannot call
the physical promotion effect, regardless of the accompanying evidence. -/
public theorem changed_plan (changed : ¬ retained.Same observed)
    (evidence : List Ready) (promote : Plan → IO α) :
    activate retained observed evidence promote = pure none := by
  simp [activate, authorize, changed]

/-- One successful call invokes the retained switch. The supervisor must
serialize and deduplicate physical effects across repeated calls. -/
public theorem activate_checked (ok : authorize retained observed evidence = some prepared)
    (promote : Plan → IO α) :
    activate retained observed evidence promote = (some <$> promote retained) := by
  simp [activate, ok]

/-- An accepted switch pins all the observations to one pair, alongside
the per-scope epoch, request, fence and watermark checks in `Prepared`. -/
public theorem authorized (ok : authorize retained observed evidence = some prepared) :
    retained.Same observed ∧ prepared.evidence = evidence ∧
    ∀ e ∈ prepared.evidence, e.request.expected.writer = retained.source ∧
      e.request.candidate.writer = retained.target ∧ e.replayed.role = .standby := by
  unfold authorize check at ok; split at ok
  · rename_i valid; split at ok
    · cases ok; exact ⟨valid.1, rfl, fun e he => by simpa [Plan.matches, and_assoc] using List.all_eq_true.mp valid.2.2.2 e he⟩
    · contradiction
  · contradiction

/-- At one physical handoff, every affected route has an exact
pre-activation witness from that candidate and its own covered journal. -/
public theorem activation_covers (ok : authorize retained observed evidence = some prepared)
    (closed : Request → AuthorityHandoff.State Entry) (journal : Request → Position → List Entry)
    (fenced : ∀ e ∈ evidence, (closed e.request).admission = .fenced)
    (old : ∀ e ∈ evidence, (closed e.request).authority.writer.epoch = e.request.expected.epoch)
    (cut : ∀ e ∈ evidence, (closed e.request).authority.protectedLog = journal e.request e.fence.watermark)
    (applied : ∀ e ∈ evidence, e.replayed.applied.Covers e.fence.watermark →
      journal e.request e.fence.watermark <+: journal e.request e.replayed.applied) :
    ∀ q ∈ observed.routes, ∃ e ∈ evidence, e.request = q ∧
      q.expected.writer = retained.source ∧ q.candidate.writer = retained.target ∧
      e.replayed.role = .standby ∧ (closed q).admission = .fenced ∧
      (closed q).authority.CanPromote ⟨q.candidate.epoch, journal q e.replayed.applied⟩ := by
  obtain ⟨same, rfl, bound⟩ := authorized ok; intro q member
  obtain ⟨e, present, rfl, excluded, eligible⟩ := prepared.permits_all closed journal fenced old cut applied q (same.2.2.2.mem_iff.mpr member)
  exact ⟨e, present, rfl, (bound e present).1, (bound e present).2.1, (bound e present).2.2, excluded, eligible⟩

/-- Publish an individual route after receiving writer confirmation
for its exact preparation in the shared activation. Every later admitted
snapshot covers the protected read. The old epoch cannot append or
authorize even a read on a cached route. -/
public theorem protected_read (ok : authorize retained observed evidence = some prepared)
    (p : VerifiedPromotion) (member : p.ready ∈ evidence) {before closed : AuthorityHandoff.State Entry} {snapshot : List Entry}
    (read : before.CanAuthorize p.ready.request.expected.epoch snapshot)
    (drain : Relation.ReflTransGen AuthorityHandoff.State.Step (before.authorize _ _ read) closed)
    (fenced : closed.admission = .fenced) (epoch : closed.authority.writer.epoch = p.ready.request.expected.epoch)
    (journal : Position → List Entry) (cut : closed.authority.protectedLog = journal p.ready.fence.watermark)
    (covers : ∀ {applied required}, applied.Covers required → journal required <+: journal applied) :
    p.ready.request ∈ observed.routes ∧ p.ready.request.candidate.writer = retained.target ∧
    ∃ next, closed.Step next ∧ next.route = some p.ready.request.candidate.epoch ∧
      next.CanAuthorize p.ready.request.candidate.epoch (journal p.activated.applied) ∧
      ∀ later, Relation.ReflTransGen AuthorityHandoff.State.Step closed later →
        ¬ later.CanUse p.ready.request.expected.epoch ∧ ∀ epoch current, later.CanAuthorize epoch current → snapshot <+: current := by
  obtain ⟨same, rfl, bound⟩ := authorized ok
  have present := prepared.permutation.mem_iff.mp (List.mem_map_of_mem member)
  obtain ⟨next, publish, route, _, applied⟩ := p.denotesPublish closed journal fenced epoch cut covers
  refine ⟨same.2.2.2.mem_iff.mp present, (bound _ member).2.1, next, publish, route, ?_, fun later path => ?_⟩
  · rw [← applied]; unfold AuthorityHandoff.State.route at route; split at route
    · next openRoute => have current := (Option.some.inj route).symm; exact ⟨⟨by simp [openRoute], current⟩, current, next.authority.covers, List.prefix_rfl⟩
    · contradiction
  · have excluded := AuthorityHandoff.State.cached_route_fenced fenced path; rw [epoch] at excluded
    exact ⟨excluded, fun _ _ => AuthorityHandoff.State.authorized_reply_survives read (drain.trans path)⟩

/-- Recover one reserved route after an uncertain physical promotion.
The supervisor retains the standby evidence and target incarnation before
issuing the effect. It supplies a fresh authenticated observation of the
writer on the verified history. This check has no promotion callback. -/
public def confirm (pending : Request) (saved : Ready) (target actual : String)
    (writer : Observation) : Option VerifiedPromotion :=
  if pending = saved.request ∧ saved.replayed.role = .standby ∧
      target ≠ "" ∧ actual = target then
    verify ⟨saved.request, saved.fence, saved.replayed, writer⟩
  else none

/-- Exact recovery requires the retained preparation and the same
incarnation. Conversely a verified activation with those fields suffices
without a second standby observation or a second promotion. -/
public theorem confirm_iff {pending : Request} {saved : Ready} {target actual : String}
    {writer : Observation} {p : VerifiedPromotion} :
    confirm pending saved target actual writer = some p ↔
      pending = saved.request ∧ saved.replayed.role = .standby ∧
      target ≠ "" ∧ actual = target ∧ p.ready = saved ∧ p.activated = writer := by
  unfold confirm; split
  · next guard =>
    refine ⟨fun ok => ?_, fun ⟨_, _, _, _, rfl, rfl⟩ => verify_receipt p⟩
    have receipt := receipt_of_verify ok
    simp only [VerifiedPromotion.receipt, Receipt.mk.injEq] at receipt
    rcases p with ⟨⟨_, _, _, _⟩, _⟩; cases saved; simp_all
  · next rejected => exact iff_of_false (by simp) fun h => rejected ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

namespace Claim

/-- One supervisor cell per exact protected preparation. The epoch is
the current claimant generation. The observation records consumption.
An unconsumed cell permits a fresh claim, even after a claimant exit. -/
public def take (s : Cell Bool) : Option (Cell Bool) :=
  if s.observation then none else some (s.install (s.epoch + 1))

/-- Only a successful commit of this transition permits a physical send.
Generation zero denotes a preparation with no claimant. -/
public def consume (s : Cell Bool) (generation : Nat) : Option (Cell Bool) :=
  if s.observation = false ∧ generation ≠ 0 ∧ generation = s.epoch then
    some (s.publish generation true)
  else none

/-- Successful transitions of one retained cell. Refusals leave it unchanged. -/
public def Step (before after : Cell Bool) : Prop :=
  take before = some after ∨ ∃ g, consume before g = some after

private theorem refines : Step ≤ Cell.Step := by
  intro before after h; rcases h with h | ⟨g, h⟩
  · unfold take at h; split at h <;> [contradiction; (cases h; exact .install _ _)]
  · unfold consume at h; split at h <;> [(cases h; exact .publish _ _ _); contradiction]

/-- A successful takeover enables the new holder and fences all earlier
claimants, even if they resume before the new holder consumes its claim. -/
public theorem takeover {before next : Cell Bool} (ok : take before = some next) :
    (consume next next.epoch).isSome ∧
    ∀ later, Relation.ReflTransGen Step next later →
      ∀ g ≤ before.epoch, consume later g = none := by
  unfold take at ok; split at ok
  · contradiction
  · next available =>
    cases ok
    refine ⟨by simp [consume, Cell.install, available], fun later steps g older => ?_⟩
    have le := Cell.epoch_le_of_steps (Relation.ReflTransGen.mono refines _ _ steps)
    simp [consume, Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le older) (Nat.le_trans (Nat.le_max_right _ _) le))]

/-- Consumption permanently prevents both takeover and another send
permission, including during the interval before the first command. -/
public theorem consumed {before next later : Cell Bool} {g : Nat}
    (ok : consume before g = some next) (steps : Relation.ReflTransGen Step next later) :
    take later = none ∧ ∀ generation, consume later generation = none := by
  induction steps with
  | refl =>
    unfold consume at ok; split at ok
    · rename_i valid; cases ok; simp [take, consume, Cell.publish, valid.2.2]
    · contradiction
  | tail _ step ih => rcases step with ok | ⟨g, ok⟩ <;> [simp [ih.1] at ok; simp [ih.2 g] at ok]

end Claim

/-- Independent observations for one scope at the consumption boundary.
The provider authenticates the restart hold and old process termination. -/
public structure RouteCut where
  /-- Committed routing observation for this scope. -/
  route : PromotionRoute.View
  /-- Retained reply authority for the old epoch. -/
  gate : PartitionFence.Acknowledgements
  /-- Independent evidence that the old writer cannot commit. -/
  exclusion : Option PartitionFence.Exclusion

/-- Match an existing unpublished reservation and a previously closed reply
gate. A freshly successful begin or close would change the observed state. -/
@[expose] public def RouteCut.Holds (c : RouteCut) (e : Ready) : Prop :=
  c.route = .pending e.request ∧
  c.gate.scope = e.request.scope ∧ c.gate.writer = e.request.expected ∧
  c.gate.closedBy = some e.request ∧
  PartitionFence.check e.request ⟨e.request, c.gate.watermark⟩ c.exclusion = some e.fence

public instance (c : RouteCut) (e : Ready) : Decidable (c.Holds e) := by
  unfold RouteCut.Holds
  infer_instance

/-- One retained physical switch. The transfer key is fresh for this exact
preparation. Logical route names alone cannot distinguish sibling processes. -/
public structure Binding where
  /-- Exact transfer, route inventory and logical writer names. -/
  plan : Plan
  /-- Old physical writer incarnation under the restart hold. -/
  sourcePin : String
  /-- Standby process intended to become the writer. -/
  targetPin : String
  deriving DecidableEq

/-- A command generation is local to its protected switch. -/
public structure Ticket where
  /-- Transfer and process identities for this preparation. -/
  binding : Binding
  /-- Current claimant generation on this switch. -/
  generation : Nat
  /-- Exact standby evidence in the supervisor's retained order. -/
  evidence : List (Fence × Observation)
  deriving DecidableEq

/-- Keep the first standby observations across retries of this preparation.
The supervisor supplies the current cell under its lock. -/
public structure Switch where
  /-- Transfer and process identities for this preparation. -/
  binding : Binding
  /-- Original standby observations for the frozen inventory. -/
  evidence : List Ready
  /-- Retained command claim before consumption. -/
  cell : Cell Bool

/-- The current generation can name only the original retained evidence.
Each fence and replay observation already includes the exact request. -/
public def Switch.ticket (s : Switch) : Ticket :=
  ⟨s.binding, s.cell.epoch, s.evidence.map fun e => (e.fence, e.replayed)⟩

/-- A consumed decision is retained even if the sender dies before dispatch.
Only the original successful transition can issue the command. -/
public structure Consumed (s : Switch) where
  private mk ::
  /-- Membership and process identities at consumption. -/
  observed : Binding
  /-- Observations supplied by each route authority under the lock. -/
  cuts : String → RouteCut
  /-- Sender’s generation and exact preparation. -/
  ticket : Ticket
  /-- The claimant names the retained switch and replay observations. -/
  bound : ticket = s.ticket
  /-- Command claim after the successful transition. -/
  cell : Cell Bool
  /-- Checked coverage of the entire route inventory. -/
  prepared : Prepared s.binding.plan.routes
  /-- Activation matched the retained transfer and observed plan. -/
  accepted : authorize s.binding.plan observed.plan s.evidence = some prepared
  /-- Consumption compared the exact old process. -/
  source : observed.sourcePin = s.binding.sourcePin
  /-- Consumption compared the exact standby incarnation. -/
  target : observed.targetPin = s.binding.targetPin
  /-- All routes passed the reservation and closure checks. -/
  reserved : ∀ e ∈ s.evidence, (cuts e.request.scope).Holds e
  /-- The command cell records successful consumption by this sender. -/
  committed : Claim.consume s.cell ticket.generation = some cell

/-- Compare all route cuts, physical pins and the claimant under one
supervisor lock. Persist the new cell and decision before sending. -/
public def Switch.consume (s : Switch) (ticket : Ticket) (observed : Binding)
    (cuts : String → RouteCut) : Option (Consumed s) := do
  if h : ticket = s.ticket ∧ observed.sourcePin = s.binding.sourcePin ∧
      observed.targetPin = s.binding.targetPin ∧ s.binding.sourcePin ≠ "" ∧
      s.binding.targetPin ≠ "" ∧ s.binding.sourcePin ≠ s.binding.targetPin then
    match accepted : authorize s.binding.plan observed.plan s.evidence with
    | none => none
    | some prepared =>
      if guarded : ∀ e ∈ s.evidence, (cuts e.request.scope).Holds e then
        match consumed : Claim.consume s.cell ticket.generation with
        | none => none
        | some cell =>
          return ⟨observed, cuts, ticket, h.1, cell, prepared, accepted,
            h.2.1, h.2.2.1, guarded, consumed⟩
      else none
  else none

variable {s : Switch}

private theorem refused (ticket : Ticket) (seen : Binding) (cuts)
    (unavailable : Claim.consume s.cell ticket.generation = none) :
    s.consume ticket seen cuts = none := by
  unfold Switch.consume
  split; swap; rfl
  split; rfl
  split; swap; rfl
  split
  · rfl
  · rename_i decided; simp [unavailable] at decided

/-- A stale claimant cannot obtain a dispatch decision for this switch,
even after any further claim transitions. -/
public theorem Switch.stale {first later : Cell Bool}
    (take : Claim.take s.cell = some first)
    (history : Relation.ReflTransGen Claim.Step first later)
    (ticket : Ticket) (old : ticket.generation ≤ s.cell.epoch) (seen : Binding) (cuts) :
    ({s with cell := later} : Switch).consume ticket seen cuts = none :=
  refused _ _ _ ((Claim.takeover take).2 later history ticket.generation old)

/-- Commit the exact transition against the current switch under the
supervisor lock. Only a fresh successful commit can return the current
binding. A missing reply leaves the command uncertain. Recheck the physical
binding before invoking the sender. The provider must keep membership frozen
and deduplicate commands that have already escaped to the receiver. -/
public def Switch.dispatch (s : Switch) (ticket : Ticket) (seen : Binding)
    (cuts : String → RouteCut) (commit : Consumed s → IO (Option Binding))
    (send : Binding → IO Unit) : IO Unit := do
  let some decision := s.consume ticket seen cuts | return
  let some current ← commit decision | return
  if s.binding.plan.Same current.plan ∧ current.sourcePin = s.binding.sourcePin ∧
      current.targetPin = s.binding.targetPin then
    send s.binding

/-- A refused transition reaches neither the commit callback nor the sender. -/
public theorem Switch.no_dispatch {ticket : Ticket} {seen : Binding} {cuts}
    (no : s.consume ticket seen cuts = none) (commit send) :
    s.dispatch ticket seen cuts commit send = pure () := by
  simp [dispatch, no]

namespace Consumed

/-- The decision survives restart. No later claimant can consume the same
command cell, including while the first sender has yet to issue its call. -/
public theorem frozen (d : Consumed s) (edits : List Plan) {later : Cell Bool}
    (history : Relation.ReflTransGen Claim.Step d.cell later) :
    s.binding.plan.Same (edits.foldl Plan.update d.observed.plan) ∧
      Claim.take later = none ∧ ∀ ticket seen cuts,
        ({s with cell := later} : Switch).consume ticket seen cuts = none := by
  obtain ⟨same, _⟩ := authorized d.accepted
  obtain ⟨id, source, target, routes⟩ := d.observed.plan.frozen edits
  obtain ⟨locked, unavailable⟩ := Claim.consumed d.committed history
  exact ⟨⟨same.1.trans id, same.2.1.trans source, same.2.2.1.trans target, same.2.2.2.trans routes⟩,
    locked, fun _ _ _ => refused _ _ _ (unavailable _)⟩

/-- Each affected route is already pending and its own closed reply gate
denies new authorizations. Applied replay covers the route's final cut. -/
public theorem covers (d : Consumed s) (closed : Request → AuthorityHandoff.State Entry)
    (journal : Request → Position → List Entry) (fenced : ∀ e ∈ s.evidence, (closed e.request).admission = .fenced)
    (old : ∀ e ∈ s.evidence, (closed e.request).authority.writer.epoch = e.request.expected.epoch)
    (cut : ∀ e ∈ s.evidence, (closed e.request).authority.protectedLog = journal e.request (d.cuts e.request.scope).gate.watermark)
    (applied : ∀ q, ∀ {a b : Position}, a.Covers b → journal q b <+: journal q a) :
    ∀ q ∈ d.observed.plan.routes, ∃ e ∈ s.evidence, e.request = q ∧
      (d.cuts q.scope).route = .pending q ∧ (d.cuts q.scope).exclusion = some ⟨q⟩ ∧
      (∀ scope writer pos, ((d.cuts q.scope).gate.authorize scope writer pos).1 = false) ∧
      (closed q).authority.CanPromote ⟨q.candidate.epoch, journal q e.replayed.applied⟩ := by
  have checked := activation_covers d.accepted closed journal fenced old
    (fun e he => by obtain ⟨_, _, _, _, joined⟩ := d.reserved e he; rw [cut e he, (PartitionFence.check_sound joined).2.2.1])
    (fun e _ => applied e.request)
  intro q member; obtain ⟨e, he, rfl, _, _, _, _, eligible⟩ := checked q member
  obtain ⟨pending, _, _, frozen, joined⟩ := d.reserved e he
  exact ⟨e, he, rfl, pending, (PartitionFence.check_sound joined).2.1,
    fun _ _ _ => by simp [PartitionFence.Acknowledgements.authorize, frozen], eligible⟩

/-- Recover from the original consumed decision. Match the current membership
and both physical pins and select only retained evidence for this request. -/
public def recover (d : Consumed s) (seen : Binding) (writer : Observation) :
    Option VerifiedPromotion := do
  if s.binding.plan.Same seen.plan ∧ seen.sourcePin = s.binding.sourcePin ∧
      seen.targetPin = s.binding.targetPin then
    let saved ← s.evidence.find? (fun e => decide (e.request = writer.request))
    confirm writer.request saved d.observed.targetPin seen.targetPin writer
  else none

/-- The recovered promotion uses the retained route evidence and exact
writer observation. Both physical pins still match. -/
public theorem recovered {d : Consumed s} {seen : Binding} {writer : Observation}
    {p : VerifiedPromotion} (ok : d.recover seen writer = some p) :
    s.binding.plan.Same seen.plan ∧ seen.sourcePin = s.binding.sourcePin ∧
      seen.targetPin = s.binding.targetPin ∧ p.ready ∈ s.evidence ∧
      p.activated = writer ∧ (d.cuts p.ready.request.scope).Holds p.ready := by
  unfold recover at ok; split at ok
  · rename_i matched
    cases found : s.evidence.find? (fun e => decide (e.request = writer.request)) with
    | none => simp [found] at ok
    | some saved =>
      simp only [found] at ok
      obtain ⟨_, _, _, _, exactReady, exactWriter⟩ := confirm_iff.mp ok
      have member : p.ready ∈ s.evidence := exactReady.symm ▸ List.mem_of_find?_eq_some found
      exact ⟨matched.1, matched.2.1, matched.2.2, member, exactWriter, d.reserved _ member⟩
  · contradiction

/-- An independently retained route still at this pending view can commit
the confirmed writer and its own cutoff. Before commit a retry finds the
reservation. After commit it finds the first receipt. -/
public theorem install {d : Consumed s} {seen : Binding} {writer : Observation}
    {p : VerifiedPromotion} (ok : d.recover seen writer = some p)
    (route : PromotionRoute.State)
    (current : route.view = (d.cuts p.ready.request.scope).route)
    (unpublished : route.receipt p.ready.request.operation = none)
    (matchesRoute : PromotionRoute.Matches p.ready.request route.scope route.current route.watermark) :
    let installed := (route.install p).2
    route.begin p.ready.request = (.pending, route) ∧
      (route.install p).1 = .published p.receipt ∧
      installed.view = .active p.ready.request.candidate (d.cuts p.ready.request.scope).gate.watermark ∧
      installed.begin p.ready.request = (.completed p.receipt, installed) := by
  obtain ⟨_, _, _, _, _, pending, _, _, _, checked⟩ := recovered ok
  have snapshot := current.trans pending
  have held : route.pending = some p.ready.request := by
    unfold PromotionRoute.State.view at snapshot; split at snapshot <;> simp_all
  obtain ⟨_, active, retryBefore, retryAfter⟩ :=
    PromotionRoute.State.unobserved_install_recovery held unpublished matchesRoute
  rw [(PartitionFence.check_sound checked).2.2.1] at active
  exact ⟨retryBefore, (PromotionRoute.State.install_publishes held unpublished matchesRoute).1, active, retryAfter⟩

/-- A confirmation for this decision can publish a route independently.
Interpret the checked gate watermark as the final journal cut. Every later
authorization then extends the protected read, including a delayed reply. -/
public theorem publish {d : Consumed s} {seen : Binding} {writer : Observation}
    {p : VerifiedPromotion} (ok : d.recover seen writer = some p)
    {before closed : AuthorityHandoff.State Entry} {snapshot : List Entry}
    (read : before.CanAuthorize p.ready.request.expected.epoch snapshot)
    (drain : Relation.ReflTransGen AuthorityHandoff.State.Step
      (before.authorize _ _ read) closed)
    (fenced : closed.admission = .fenced)
    (epoch : closed.authority.writer.epoch = p.ready.request.expected.epoch)
    (journal : Position → List Entry)
    (cut : closed.authority.protectedLog = journal (d.cuts p.ready.request.scope).gate.watermark)
    (covers : ∀ {applied required}, applied.Covers required → journal required <+: journal applied) :
    p.ready.request ∈ seen.plan.routes ∧
    (d.cuts p.ready.request.scope).route = .pending p.ready.request ∧
    ∃ next, closed.Step next ∧ next.route = some p.ready.request.candidate.epoch ∧
      next.CanAuthorize p.ready.request.candidate.epoch (journal writer.applied) ∧
      ∀ later, Relation.ReflTransGen AuthorityHandoff.State.Step closed later →
        ¬ later.CanUse p.ready.request.expected.epoch ∧
        ∀ epoch current, later.CanAuthorize epoch current → snapshot <+: current := by
  obtain ⟨same, _, _, member, rfl, pending, _, _, _, checked⟩ := recovered ok
  obtain ⟨request, _, next⟩ := protected_read d.accepted p member read drain fenced epoch
    journal (by rw [(PartitionFence.check_sound checked).2.2.1]; exact cut) covers
  have retained := (authorized d.accepted).1.2.2.2.mem_iff.mpr request
  exact ⟨same.2.2.2.mem_iff.mp retained, pending, next⟩

end Consumed

/-- One transaction, visible as a whole at its ending position. -/
public structure Batch (Entry : Type*) where
  /-- Position immediately after the commit record. -/
  stop : Nat
  /-- Ordered effects attributed to each logical scope. -/
  effects : List (String × Entry)
  deriving DecidableEq

variable {Entry : Type*}

/-- All complete commits through a given offset. -/
@[expose] public def through (log : List (Batch Entry)) (offset : Nat) :=
  log.filter fun b => decide (b.stop ≤ offset)

/-- Read the journal of one route, preserving order within each transaction. -/
@[expose] public def project (log : List (Batch Entry)) (scope : String) (p : Position) : List Entry :=
  (through log p.offset).flatMap fun b =>
    b.effects.filterMap fun (name, entry) => if name = scope then some entry else none

private theorem smaller {a b : Nat} (le : a ≤ b) (log : List (Batch Entry)) :
    through (through log b) a = through log a := by
  unfold through
  rw [List.filter_filter]
  exact List.filter_congr fun x _ => by
    by_cases h : x.stop ≤ a
    · simp [h, h.trans le]
    · simp [h]

/-- Agreement through a common boundary implies agreement at every earlier
cut, even if it falls in a gap or inside the next transaction. -/
public theorem project_eq {source target : List (Batch Entry)} {common cut : Position}
    (same : through source common.offset = through target common.offset)
    (covered : common.Covers cut) (scope : String) :
    project source scope cut = project target scope cut := by
  have exactCut := congrArg (fun log => through log cut.offset) same
  simp only [smaller covered.2] at exactCut; simp only [project, exactCut]

private theorem through_prefix {log : List (Batch Entry)}
    (ordered : log.Pairwise fun x y => x.stop < y.stop)
    {a b : Nat} (le : a ≤ b) : through log a <+: through log b := by
  induction log with
  | nil => exact List.prefix_rfl
  | cons x xs ih =>
    obtain ⟨before, tail⟩ := List.pairwise_cons.mp ordered
    by_cases included : x.stop ≤ a
    · obtain ⟨suffix, eq⟩ := ih tail
      exact ⟨suffix, by simpa [through, included, included.trans le] using congrArg (List.cons x) eq⟩
    · have empty : through (x :: xs) a = [] := List.filter_eq_nil_iff.mpr fun y hy => by
        rcases List.mem_cons.mp hy with rfl | mem
        · simpa using included
        · exact fun h => included ((before y mem).le.trans (of_decide_eq_true h))
      rw [empty]; exact List.nil_prefix

/-- Position coverage yields an actual prefix in every projection. -/
public theorem project_prefix {log : List (Batch Entry)}
    (ordered : log.Pairwise fun x y => x.stop < y.stop)
    (scope : String) {applied required : Position} (covers : applied.Covers required) :
    project log scope required <+: project log scope applied :=
  (through_prefix ordered covers.2).flatMap _

/-- A complete applied history of one physical process up to the stated cut. -/
public structure Stream (Entry : Type*) where
  /-- Last applied position on the interpreted lineage. -/
  applied : Position
  /-- Committed effects, including all routes in the switch. -/
  log : List (Batch Entry)
  /-- Commit positions increase in execution order. -/
  ordered : log.Pairwise fun x y => x.stop < y.stop
  /-- No uncommitted future effect is included. -/
  bounded : ∀ b ∈ log, b.stop ≤ applied.offset

/-- One physical correspondence for the entire consumed switch. Authenticate
the histories against the pinned processes and establish the shared prefix
independently of the numeric comparisons. The streams may diverge later. -/
public structure Replay (d : Consumed s) (Entry : Type*) where
  /-- Applied streams indexed by incarnation pin. -/
  history : String → Stream Entry
  /-- Boundary through which the two histories agree. -/
  common : Position
  /-- The source reaches the common boundary. -/
  source : (history s.binding.sourcePin).applied.Covers common
  /-- The candidate also reaches the common boundary. -/
  target : (history s.binding.targetPin).applied.Covers common
  /-- Equality of the complete interleaved prefix, before projection. -/
  same : through (history s.binding.sourcePin).log common.offset =
    through (history s.binding.targetPin).log common.offset
  /-- The common prefix protects every retained route cutoff. -/
  gates : ∀ e ∈ s.evidence, common.Covers (d.cuts e.request.scope).gate.watermark
  /-- All retained standby observations refer to this candidate stream. -/
  standby : ∀ e ∈ s.evidence, (history s.binding.targetPin).applied.Covers e.replayed.applied

namespace Replay

variable {d : Consumed s}

/-- Each closed authority interprets its protected log on the old incarnation. -/
public def Closed (r : Replay d Entry) (closed : Request → AuthorityHandoff.State Entry) : Prop :=
  ∀ e ∈ s.evidence,
    (closed e.request).admission = .fenced ∧
    (closed e.request).authority.writer.epoch = e.request.expected.epoch ∧
    (closed e.request).authority.protectedLog =
      project (r.history s.binding.sourcePin).log e.request.scope (d.cuts e.request.scope).gate.watermark

private theorem transferred {r : Replay d Entry} {closed : Request → AuthorityHandoff.State Entry}
    (old : r.Closed closed) {e : Ready} (present : e ∈ s.evidence) :
    (closed e.request).authority.protectedLog =
      project (r.history s.binding.targetPin).log e.request.scope (d.cuts e.request.scope).gate.watermark :=
  (old e present).2.2.trans (project_eq r.same (r.gates e present) _)

/-- All retained routes can promote at their own standby observations on
the same candidate. The candidate's applied stream covers each observation. -/
public theorem covers (r : Replay d Entry) {closed : Request → AuthorityHandoff.State Entry}
    (old : r.Closed closed) :
    ∀ q ∈ d.observed.plan.routes, ∃ e ∈ s.evidence, e.request = q ∧
      (d.cuts q.scope).route = .pending q ∧
      (d.cuts q.scope).exclusion = some ⟨q⟩ ∧
      (∀ scope writer pos, ((d.cuts q.scope).gate.authorize scope writer pos).1 = false) ∧
      (r.history s.binding.targetPin).applied.Covers e.replayed.applied ∧
      (closed q).authority.CanPromote
        ⟨q.candidate.epoch, project (r.history s.binding.targetPin).log q.scope e.replayed.applied⟩ := by
  intro q member
  obtain ⟨e, he, eq, pending, excluded, denied, eligible⟩ := d.covers closed
    (fun req => project (r.history s.binding.targetPin).log req.scope)
    (fun e h => (old e h).1) (fun e h => (old e h).2.1)
    (fun _ h => transferred old h)
    (fun req => project_prefix (r.history s.binding.targetPin).ordered req.scope) q member
  exact ⟨e, he, eq, pending, excluded, denied, r.standby e he, eligible⟩

/-- The same candidate history interprets a later confirmation. A read
protected on the predecessor survives publication and later handoffs. -/
public theorem publish (r : Replay d Entry) {closed : Request → AuthorityHandoff.State Entry}
    (old : r.Closed closed) {seen : Binding} {writer : Observation} {p : VerifiedPromotion}
    (ok : d.recover seen writer = some p) (applied : (r.history seen.targetPin).applied.Covers writer.applied)
    {before : AuthorityHandoff.State Entry} {snapshot : List Entry}
    (read : before.CanAuthorize p.ready.request.expected.epoch snapshot)
    (drain : Relation.ReflTransGen AuthorityHandoff.State.Step (before.authorize _ _ read) (closed p.ready.request)) :
    p.ready.request ∈ seen.plan.routes ∧ (d.cuts p.ready.request.scope).route = .pending p.ready.request ∧
    ∃ next, (closed p.ready.request).Step next ∧ next.route = some p.ready.request.candidate.epoch ∧
      next.CanAuthorize p.ready.request.candidate.epoch (project (r.history seen.targetPin).log p.ready.request.scope writer.applied) ∧
      snapshot <+: project (r.history seen.targetPin).log p.ready.request.scope (r.history seen.targetPin).applied ∧
      ∀ later, Relation.ReflTransGen AuthorityHandoff.State.Step (closed p.ready.request) later →
        ¬ later.CanUse p.ready.request.expected.epoch ∧ ∀ epoch current, later.CanAuthorize epoch current → snapshot <+: current := by
  obtain ⟨_, _, pin, member, _⟩ := Consumed.recovered ok; obtain ⟨fenced, epoch, _⟩ := old _ member
  obtain ⟨route, pending, next, step, live, auth, kept⟩ := Consumed.publish ok read drain fenced epoch
    (project (r.history seen.targetPin).log p.ready.request.scope) (by rw [pin]; exact transferred old member)
    (project_prefix (r.history seen.targetPin).ordered _)
  exact ⟨route, pending, next, step, live, auth,
    ((kept next (.single step)).2 _ _ auth).trans (project_prefix (r.history seen.targetPin).ordered _ applied), kept⟩

end Replay

/-- A later flush on a sibling can agree on the first route yet omit the
second route's protected entry. The fork precedes its cutoff. -/
public theorem short_fork :
    let source : List (Batch Nat) := [⟨16, [("a", 1)]⟩, ⟨32, [("b", 2)]⟩]
    let sibling : List (Batch Nat) := [⟨16, [("a", 1)]⟩, ⟨64, [("b", 3)]⟩]
    let cut : Position := ⟨"cluster", 32⟩
    let flushed : Position := ⟨"cluster", 64⟩
    (source.Pairwise fun x y => x.stop < y.stop) ∧
    (sibling.Pairwise fun x y => x.stop < y.stop) ∧
    through source 16 = through sibling 16 ∧ flushed.Covers cut ∧
    project source "a" cut = project sibling "a" flushed ∧
    through source cut.offset ≠ through sibling cut.offset ∧
    ¬ project source "b" cut <+: project sibling "b" flushed := by decide

/-- Filtering a reordered history by increasing offsets can prepend an
entry to a journal whose earlier projection was already visible. -/
public theorem reordered :
    let log : List (Batch Nat) := [⟨64, [("a", 2)]⟩, ⟨32, [("a", 1)]⟩]
    let a : Position := ⟨"cluster", 32⟩
    let b : Position := ⟨"cluster", 64⟩
    b.Covers a ∧ ¬ project log "a" a <+: project log "a" b := by decide

end Hydra.Completion.Promotion.SharedWriter