module

public import HydraCompletionLaws.PromotionRefinement
public import Mathlib.Data.List.Perm.Basic
import all HydraCompletionPromotion.Coordinator
import all HydraAuthorityLaws.AuthorityHandoff

/-!
# Shared writer promotion

Several independently observed journals can share a physical writer. One
physical promotion then affects every scope on that writer. Its preparation
needs an exact fence and an applied successor observation for each affected
scope. The deployment supplies a frozen inventory for that effect and checks
that all observations concern the chosen physical candidate.

The inventory and observations may be listed in either order. A checked
inventory gives no common commit order for the journals. If callers observe
invariants across scopes, those observations need a shared authority.
-/

namespace Hydra.Completion.Promotion.SharedWriter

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
  unfold check
  split
  · rename_i accepted
    exact (omitted (accepted.2.2.mem_iff.mpr affected)).elim
  · rfl

/-- If each retained cut denotes its closed scope and the applied observations
denote covering prefixes, one activation has the journal precondition of
every affected scope. This covers the scopes independently. -/
public theorem Prepared.permits_all {inventory : List Request} (prepared : Prepared inventory)
    (before : Request → AuthorityHandoff.State Entry) (journal : Request → Position → List Entry)
    (closed : ∀ evidence ∈ prepared.evidence, (before evidence.request).admission = .fenced)
    (oldEpoch : ∀ evidence ∈ prepared.evidence,
      (before evidence.request).authority.writer.epoch = evidence.request.expected.epoch)
    (finalCut : ∀ evidence ∈ prepared.evidence,
      (before evidence.request).authority.protectedLog = journal evidence.request evidence.fence.watermark)
    (appliedPrefix : ∀ evidence ∈ prepared.evidence,
      evidence.replayed.applied.Covers evidence.fence.watermark →
      journal evidence.request evidence.fence.watermark <+: journal evidence.request evidence.replayed.applied) :
    ∀ request ∈ inventory, ∃ evidence ∈ prepared.evidence, evidence.request = request ∧
      (before request).admission = .fenced ∧
      (before request).authority.CanPromote
        ⟨request.candidate.epoch, journal request evidence.replayed.applied⟩ := by
  intro request affected
  obtain ⟨evidence, member, rfl⟩ := prepared.readyFor affected
  refine ⟨evidence, member, rfl, closed evidence member, ?_, ?_⟩
  · exact oldEpoch evidence member ▸ Request.epoch_advances evidence.valid
  · rw [finalCut evidence member]
    exact appliedPrefix evidence member evidence.replayedPosition

/-- Two scopes can share a writer while protecting different journal
prefixes. Fencing and covering one can leave a cached old route authoritative
for the other, whose observations the candidate would lose. -/
public theorem scope_fence_does_not_cover_shared_writer :
    ∃ (fenced omitted : AuthorityHandoff.State Nat) (candidate : Fencing.State (List Nat)),
      fenced.admission = .fenced ∧ fenced.authority.CanPromote candidate ∧
      omitted.CanAuthorize 0 [1] ∧ ¬ omitted.authority.CanPromote candidate := by
  let fenced : AuthorityHandoff.State Nat := ⟨⟨⟨0, [0]⟩, [0], List.prefix_rfl⟩, .fenced⟩
  let omitted : AuthorityHandoff.State Nat := ⟨⟨⟨0, [1]⟩, [1], List.prefix_rfl⟩, .serving⟩
  let candidate : Fencing.State (List Nat) := ⟨1, [0]⟩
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
  | cons next rest ih =>
    simp only [List.foldl_cons, update]
    split
    · next same =>
      obtain ⟨id, source, target, routes⟩ := ih next
      exact ⟨same.1.trans id, same.2.1.trans source, same.2.2.1.trans target,
        same.2.2.2.trans routes⟩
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
  unfold authorize check at ok
  split at ok
  · rename_i valid
    split at ok
    · cases ok
      exact ⟨valid.1, rfl, fun e he => by
        have h := List.all_eq_true.mp valid.2.2.2 e he
        simpa [Plan.matches, and_assoc] using h⟩
    · contradiction
  · contradiction

/-- At one physical handoff, every affected route has an exact
pre-activation witness from that candidate and its own covered journal. -/
public theorem activation_covers (ok : authorize retained observed evidence = some prepared)
    (closed : Request → AuthorityHandoff.State Entry)
    (journal : Request → Position → List Entry)
    (fenced : ∀ e ∈ evidence, (closed e.request).admission = .fenced)
    (old : ∀ e ∈ evidence, (closed e.request).authority.writer.epoch = e.request.expected.epoch)
    (cut : ∀ e ∈ evidence, (closed e.request).authority.protectedLog =
      journal e.request e.fence.watermark)
    (applied : ∀ e ∈ evidence, e.replayed.applied.Covers e.fence.watermark →
      journal e.request e.fence.watermark <+: journal e.request e.replayed.applied) :
    ∀ q ∈ observed.routes, ∃ e ∈ evidence, e.request = q ∧
      q.expected.writer = retained.source ∧ q.candidate.writer = retained.target ∧
      e.replayed.role = .standby ∧ (closed q).admission = .fenced ∧
      (closed q).authority.CanPromote ⟨q.candidate.epoch, journal q e.replayed.applied⟩ := by
  obtain ⟨same, rfl, bound⟩ := authorized ok
  intro q member
  obtain ⟨e, present, rfl, excluded, eligible⟩ :=
    prepared.permits_all closed journal fenced old cut applied q (same.2.2.2.mem_iff.mpr member)
  obtain ⟨source, target, standby⟩ := bound e present
  exact ⟨e, present, rfl, source, target, standby, excluded, eligible⟩

/-- Publish an individual route after receiving writer confirmation
for its exact preparation in the shared activation. Every later admitted
snapshot covers the protected read. The old epoch cannot append or
authorize even a read on a cached route. -/
public theorem protected_read (ok : authorize retained observed evidence = some prepared)
    (p : VerifiedPromotion) (member : p.ready ∈ evidence)
    {before closed : AuthorityHandoff.State Entry} {snapshot : List Entry}
    (read : before.CanAuthorize p.ready.request.expected.epoch snapshot)
    (drain : Relation.ReflTransGen AuthorityHandoff.State.Step
      (before.authorize _ _ read) closed)
    (fenced : closed.admission = .fenced)
    (epoch : closed.authority.writer.epoch = p.ready.request.expected.epoch)
    (journal : Position → List Entry)
    (cut : closed.authority.protectedLog = journal p.ready.fence.watermark)
    (covers : ∀ {applied required}, applied.Covers required → journal required <+: journal applied) :
    p.ready.request ∈ observed.routes ∧ p.ready.request.candidate.writer = retained.target ∧
    ∃ next, closed.Step next ∧ next.route = some p.ready.request.candidate.epoch ∧
      next.CanAuthorize p.ready.request.candidate.epoch (journal p.activated.applied) ∧
      ∀ later, Relation.ReflTransGen AuthorityHandoff.State.Step closed later →
        ¬ later.CanUse p.ready.request.expected.epoch ∧
        ∀ epoch current, later.CanAuthorize epoch current → snapshot <+: current := by
  obtain ⟨same, rfl, bound⟩ := authorized ok
  have present := prepared.permutation.mem_iff.mp (List.mem_map_of_mem member)
  obtain ⟨next, publish, route, _, applied⟩ := p.denotesPublish closed journal fenced epoch cut covers
  refine ⟨same.2.2.2.mem_iff.mp present, (bound _ member).2.1,
    next, publish, route, ?_, ?_⟩
  · rw [← applied]
    unfold AuthorityHandoff.State.route at route
    split at route
    · next openRoute =>
      have current := (Option.some.inj route).symm
      exact ⟨⟨by simp [openRoute], current⟩, current, next.authority.covers, List.prefix_rfl⟩
    · contradiction
  · intro later path
    have excluded := AuthorityHandoff.State.cached_route_fenced fenced path
    rw [epoch] at excluded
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
  unfold confirm
  split
  · next guard =>
    obtain ⟨request, standby, valid, same⟩ := guard
    constructor
    · intro ok
      have receipt := receipt_of_verify ok
      simp only [VerifiedPromotion.receipt, Receipt.mk.injEq] at receipt
      refine ⟨request, standby, valid, same, ?_, receipt.2.2.2⟩
      rcases p with ⟨ready, _⟩
      cases ready
      cases saved
      simp_all
    · rintro ⟨_, _, _, _, rfl, rfl⟩
      exact verify_receipt p
  · next rejected =>
    exact iff_of_false (by simp) fun h => rejected ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

namespace Claim

/-- One supervisor cell per exact protected preparation. The epoch is
the current claimant generation. The observation records consumption.
An unconsumed cell permits a fresh claim, even after a claimant exit. -/
public def take (s : Fencing.State Bool) : Option (Fencing.State Bool) :=
  if s.observation then none else some (s.install (s.epoch + 1))

/-- Only a successful commit of this transition permits a physical send.
Generation zero denotes a preparation with no claimant. -/
public def consume (s : Fencing.State Bool) (generation : Nat) : Option (Fencing.State Bool) :=
  if s.observation = false ∧ generation ≠ 0 ∧ generation = s.epoch then
    some (s.publish generation true)
  else none

/-- Successful transitions of one retained cell. Refusals leave it unchanged. -/
public def Step (before after : Fencing.State Bool) : Prop :=
  take before = some after ∨ ∃ g, consume before g = some after

private theorem refines : Step ≤ Fencing.State.Step := by
  intro before after h
  rcases h with h | ⟨g, h⟩
  · unfold take at h
    split at h
    · contradiction
    · cases h
      exact .install _ _
  · unfold consume at h
    split at h
    · cases h
      exact .publish _ _ _
    · contradiction

/-- A successful takeover enables the new holder and fences all earlier
claimants, even if they resume before the new holder consumes its claim. -/
public theorem takeover {before next : Fencing.State Bool} (ok : take before = some next) :
    (consume next next.epoch).isSome ∧
    ∀ later, Relation.ReflTransGen Step next later →
      ∀ g ≤ before.epoch, consume later g = none := by
  unfold take at ok
  split at ok
  · contradiction
  · next available =>
    cases ok
    constructor
    · simp [consume, Fencing.State.install, available]
    · intro later steps g older
      have le := Fencing.State.epoch_le_of_steps (Relation.ReflTransGen.mono refines _ _ steps)
      have lt : g < later.epoch := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le older)
        ((Nat.le_max_right _ _).trans le)
      simp [consume, lt.ne]

/-- Consumption permanently prevents both takeover and another send
permission, including during the interval before the first command. -/
public theorem consumed {before next later : Fencing.State Bool} {g : Nat}
    (ok : consume before g = some next) (steps : Relation.ReflTransGen Step next later) :
    take later = none ∧ ∀ generation, consume later generation = none := by
  induction steps with
  | refl =>
    unfold consume at ok
    split at ok
    · next valid =>
      cases ok
      simp [take, consume, Fencing.State.publish, valid.2.2]
    · contradiction
  | tail _ step ih =>
    rcases step with ok | ⟨g, ok⟩
    · simp [ih.1] at ok
    · simp [ih.2 g] at ok

end Claim

end Hydra.Completion.Promotion.SharedWriter
