module

public import HydraSystemLaws.Execution.Promotion.SharedWriter
public import HydraSystemLaws.Execution.Promotion.PartitionFence
public import HydraCompletionLaws.PromotionRoute
import all HydraCompletionLaws.PromotionRoute
import all HydraSystemLaws.Execution.Promotion.PartitionFence

/-! The supervisor serializes consumption with observations of the actual
route authorities. Reading a reservation or a closed gate here must never
create one. One durable record retains the exact preparation and command
decision through coordinator restart. -/

namespace Hydra.Completion.Promotion.SharedWriter

open Hydra.Semantics.FencedCell (Cell)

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
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split
  · rfl
  · rename_i decided
    simp [unavailable] at decided

/-- A stale claimant cannot obtain a dispatch decision for this switch,
even after any further claim transitions. -/
public theorem Switch.stale {first later : Cell Bool}
    (take : Claim.take s.cell = some first)
    (history : Relation.ReflTransGen Claim.Step first later)
    (ticket : Ticket) (old : ticket.generation ≤ s.cell.epoch) (seen : Binding) (cuts) :
    ({s with cell := later} : Switch).consume ticket seen cuts = none := by
  exact refused _ _ _ ((Claim.takeover take).2 later history ticket.generation old)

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
  refine ⟨⟨same.1.trans id, same.2.1.trans source, same.2.2.1.trans target,
    same.2.2.2.trans routes⟩, locked, ?_⟩
  intro ticket seen cuts
  exact refused _ _ _ (unavailable _)

/-- Each affected route is already pending and its own closed reply gate
denies new authorizations. Applied replay covers the route's final cut. -/
public theorem covers (d : Consumed s)
    (closed : Request → AuthorityHandoff.State Entry)
    (journal : Request → Position → List Entry)
    (fenced : ∀ e ∈ s.evidence, (closed e.request).admission = .fenced)
    (old : ∀ e ∈ s.evidence, (closed e.request).authority.writer.epoch = e.request.expected.epoch)
    (cut : ∀ e ∈ s.evidence, (closed e.request).authority.protectedLog =
      journal e.request (d.cuts e.request.scope).gate.watermark)
    (applied : ∀ q, ∀ {a b : Position}, a.Covers b → journal q b <+: journal q a) :
    ∀ q ∈ d.observed.plan.routes, ∃ e ∈ s.evidence, e.request = q ∧
      (d.cuts q.scope).route = .pending q ∧
      (d.cuts q.scope).exclusion = some ⟨q⟩ ∧
      (∀ scope writer pos, ((d.cuts q.scope).gate.authorize scope writer pos).1 = false) ∧
      (closed q).authority.CanPromote ⟨q.candidate.epoch, journal q e.replayed.applied⟩ := by
  have checked := activation_covers d.accepted closed journal fenced old
    (fun e he => by
      obtain ⟨_, _, _, _, joined⟩ := d.reserved e he
      rw [cut e he, (PartitionFence.check_sound joined).2.2.1])
    (fun e _ => applied e.request)
  intro q member
  obtain ⟨e, he, rfl, _, _, _, _, eligible⟩ := checked q member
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
  unfold recover at ok
  split at ok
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
    unfold PromotionRoute.State.view at snapshot
    split at snapshot <;> simp_all
  obtain ⟨_, active, retryBefore, retryAfter⟩ :=
    PromotionRoute.State.unobserved_install_recovery held unpublished matchesRoute
  have installed := PromotionRoute.State.install_publishes held unpublished matchesRoute
  rw [(PartitionFence.check_sound checked).2.2.1] at active
  exact ⟨retryBefore, installed.1, active, retryAfter⟩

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
end Hydra.Completion.Promotion.SharedWriter
