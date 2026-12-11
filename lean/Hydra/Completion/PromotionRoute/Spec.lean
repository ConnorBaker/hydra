module

public import Hydra.Completion.PromotionRefinement
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Relation
import all Hydra.Completion.Promotion
import all Hydra.Denotation.AuthorityHandoff

/-!
# Atomic promotion routes

A scope has one current writer incarnation, a retained watermark, at most one
pending request, and immutable publication receipts. This executable model
specifies committed route observations. The fence may account for journal
observations from the old writer after reservation and before its admission
actually closes. The journal interpretation and physical fence remain provider
properties.
-/

namespace Hydra.Completion.PromotionRoute

open Hydra.Completion.Promotion

/-- Routing and reservation observations from one committed snapshot. -/
public inductive View where
  | unknown
  | active (route : Route) (watermark : Position)
  | pending (request : Request)
  deriving DecidableEq, Repr

/-- Check the immutable predecessor used by this request. -/
@[expose] public def Matches (request : Request) (scope : String) (route : Route)
    (watermark : Position) : Prop :=
  request.scope = scope ∧ request.expected = route ∧ request.watermark = watermark

public instance (request : Request) (scope : String) (route : Route) (watermark : Position) :
    Decidable (Matches request scope route watermark) :=
  inferInstanceAs (Decidable
    (request.scope = scope ∧ request.expected = route ∧ request.watermark = watermark))

/-- Interpret a pending record and its joined route row. A mismatch cannot
produce a valid routing observation. -/
public def pendingView? (request : Request) (scope operation : String) (route : Route)
    (watermark : Position) : Option View :=
  if request.valid = true ∧ request.operation = operation ∧ Matches request scope route watermark
  then some (.pending request)
  else none

/-- A decoded pending observation names the expected route and retained
watermark at its reservation, with the exact scope and operation. -/
public theorem pendingView_exact {request : Request} {scope operation : String} {route : Route}
    {watermark : Position} (accepted : pendingView? request scope operation route watermark =
      some (.pending request)) :
    request.valid = true ∧ request.operation = operation ∧ Matches request scope route watermark := by
  by_cases valid : request.valid = true ∧ request.operation = operation ∧
      Matches request scope route watermark
  · exact valid
  · simp [pendingView?, valid] at accepted

/-- Reconstruct an exact historical receipt using the same checks as the
coordinator. -/
public def receiptView? (request : Request) (receipt : Receipt) : Option Receipt :=
  if receipt.request = request then (verify receipt).map VerifiedPromotion.receipt
  else none

/-- A decoded receipt exposes exactly the retained request and every field
of the checked evidence. -/
public theorem receiptView_exact {request : Request} {stored observed : Receipt}
    (accepted : receiptView? request stored = some observed) :
    observed = stored ∧ stored.request = request ∧ ∃ promotion, verify stored = some promotion := by
  by_cases same : stored.request = request
  · cases checked : verify stored with
    | none => simp [receiptView?, same, checked] at accepted
    | some promotion =>
      have reconstructed := receipt_of_verify checked
      simp [receiptView?, same, checked, reconstructed] at accepted
      exact ⟨accepted.symm, same, ⟨promotion, rfl⟩⟩
  · simp [receiptView?, same] at accepted

/-- The committed state of one provisioned routing scope. History is indexed
by operation within this scope. -/
public structure State where
  scope : String
  current : Route
  watermark : Position
  pending : Option Request
  receipt : String → Option Receipt

namespace State

/-- Provision the route before any reservations have been made. -/
public def initial (scope : String) (route : Route) (watermark : Position) : State :=
  ⟨scope, route, watermark, none, fun _ => none⟩

/-- A pending reservation withholds the route, including the route it intends
to replace. Historical receipts confer no routing authority. -/
public def view (state : State) : View :=
  match state.pending with
  | none => .active state.current state.watermark
  | some request => .pending request

/-- Consult the exact operation before comparing the current predecessor.
Otherwise reserve only from the exact route and retained watermark. -/
public def begin (state : State) (request : Request) : Begin × State :=
  if request.scope ≠ state.scope then (.refused, state)
  else match state.receipt request.operation with
  | some receipt =>
    if receipt.request = request then (.completed receipt, state) else (.conflict, state)
  | none =>
    match state.pending with
    | some pending =>
      if pending = request then (.pending, state)
      else if pending.operation = request.operation then (.conflict, state) else (.refused, state)
    | none =>
      if request.valid = true ∧ Matches request state.scope state.current state.watermark then
        (.pending, { state with pending := some request })
      else (.refused, state)

private def publish (state : State) (promotion : VerifiedPromotion) : State :=
  { state with
    current := promotion.ready.request.candidate
    watermark := promotion.ready.fence.watermark
    pending := none
    receipt := Function.update state.receipt promotion.ready.request.operation (some promotion.receipt) }

/-- Atomically record the checked candidate, final fence, and first receipt.
An exact replay preserves the current state even with newer valid evidence. -/
public def install (state : State) (promotion : VerifiedPromotion) : Install × State :=
  let request := promotion.ready.request
  if request.scope ≠ state.scope then (.refused, state)
  else match state.receipt request.operation with
  | some receipt =>
    if receipt.request = request then (.published receipt, state) else (.conflict, state)
  | none =>
    match state.pending with
    | none => (.refused, state)
    | some pending =>
      if pending.operation ≠ request.operation then (.refused, state)
      else if pending ≠ request then (.conflict, state)
      else if Matches request state.scope state.current state.watermark then
        (.published promotion.receipt, state.publish promotion)
      else (.refused, state)

/-- The returned pending reservation is exact and withholds routing. -/
public theorem begin_pending {state : State} {request : Request}
    (reserved : (state.begin request).1 = .pending) :
    (state.begin request).2.view = .pending request := by
  grind [begin, view]

/-- A newly retained reservation denotes withdrawal from the serving state.
The journal and writer epoch persist while previously routed clients drain. -/
public theorem begin_denotesWithdraw {state : State} {request : Request}
    (changed : (state.begin request).2.pending ≠ state.pending)
    (before : AuthorityHandoff.State Entry) (serving : before.admission = .serving)
    (sameEpoch : before.authority.writer.epoch = state.current.epoch) :
    (state.begin request).2.view = .pending request ∧
    ∃ after, before.Step after ∧ after.route = none ∧ after.authority = before.authority ∧
      after.authority.writer.epoch = (state.begin request).2.current.epoch := by
  have reserved : (state.begin request).1 = .pending := by grind [begin]
  have unchanged : (state.begin request).2.current = state.current := by grind [begin]
  exact ⟨begin_pending reserved, { before with admission := .draining },
    .withdraw before serving, rfl, rfl, sameEpoch.trans (congrArg Route.epoch unchanged).symm⟩

/-- While one request is pending a different request cannot reserve the scope. -/
public theorem pending_exclusive {state : State} {held request : Request}
    (pending : state.pending = some held) (different : held ≠ request) :
    (state.begin request).1 ≠ .pending := by
  by_cases scope : request.scope = state.scope
  · cases found : state.receipt request.operation <;>
      simp [begin, scope, found, pending, different] <;> split <;> simp
  · simp [begin, scope]

/-- A fresh operation cannot reserve a free route with a stale predecessor
or a stale watermark. -/
public theorem begin_refuses_stale {state : State} {request : Request}
    (available : state.pending = none) (fresh : state.receipt request.operation = none)
    (stale : ¬ Matches request state.scope state.current state.watermark) :
    state.begin request = (.refused, state) := by
  by_cases scope : request.scope = state.scope <;> simp [begin, scope, fresh, available, stale]

/-- The current route alone does not determine whether a reservation is
permitted. With the same writer and epoch, different retained watermarks
can distinguish the exact request. -/
public theorem watermark_matters {request : Request} (valid : request.valid = true)
    (other : Position) (different : request.watermark ≠ other) :
    ((initial request.scope request.expected request.watermark).begin request).1 = .pending ∧
      ((initial request.scope request.expected other).begin request).1 = .refused := by
  simp [initial, begin, valid, Matches, different]

/-- Exact historical operations recover their first receipt without changing
the reservation or granting a route. -/
public theorem begin_replay {state : State} {request : Request} {receipt : Receipt}
    (scope : request.scope = state.scope) (retained : state.receipt request.operation = some receipt)
    (exactRequest : receipt.request = request) :
    state.begin request = (.completed receipt, state) := by
  simp [begin, scope, retained, exactRequest]

/-- Erasing history can preserve current routing while breaking exact retry.
After the predecessor has advanced, the resulting fresh reservation is refused. -/
public theorem receipt_history_matters {state : State} {request : Request} {receipt : Receipt}
    (scope : request.scope = state.scope) (retained : state.receipt request.operation = some receipt)
    (exactRequest : receipt.request = request) (active : state.pending = none)
    (stale : ¬ Matches request state.scope state.current state.watermark) :
    let forgotten := { state with receipt := fun _ => none }
    forgotten.view = state.view ∧ state.begin request = (.completed receipt, state) ∧
      forgotten.begin request = (.refused, forgotten) :=
  ⟨rfl, begin_replay scope retained exactRequest, begin_refuses_stale active rfl stale⟩

/-- Fresh evidence for the same request recovers the original publication. -/
public theorem install_replay {state : State} {promotion : VerifiedPromotion} {receipt : Receipt}
    (scope : promotion.ready.request.scope = state.scope)
    (retained : state.receipt promotion.ready.request.operation = some receipt)
    (exactRequest : receipt.request = promotion.ready.request) :
    state.install promotion = (.published receipt, state) := by
  simp [install, scope, retained, exactRequest]

private theorem first_install {state : State} {promotion : VerifiedPromotion}
    (pending : state.pending = some promotion.ready.request)
    (unpublished : state.receipt promotion.ready.request.operation = none)
    (exact : Matches promotion.ready.request state.scope state.current state.watermark) :
    state.install promotion = (.published promotion.receipt, state.publish promotion) := by
  simp [install, pending, unpublished, exact.1, exact]

private theorem install_cases (state : State) (promotion : VerifiedPromotion) :
    (state.install promotion).2 = state ∨
    ((state.install promotion).2 = state.publish promotion ∧
      state.pending = some promotion.ready.request ∧
      state.receipt promotion.ready.request.operation = none ∧
      Matches promotion.ready.request state.scope state.current state.watermark) := by
  grind [install]

/-- The first installation of an exact verified reservation publishes both the
route and final fence, and binds the immutable receipt in the same transition. -/
public theorem install_publishes {state : State} {promotion : VerifiedPromotion}
    (pending : state.pending = some promotion.ready.request)
    (unpublished : state.receipt promotion.ready.request.operation = none)
    (exact : Matches promotion.ready.request state.scope state.current state.watermark) :
    (state.install promotion).1 = .published promotion.receipt ∧
    (state.install promotion).2.view =
      .active promotion.ready.request.candidate promotion.ready.fence.watermark ∧
    (state.install promotion).2.receipt promotion.ready.request.operation = some promotion.receipt := by
  simp [first_install pending unpublished exact, view, publish, Function.update_self]

/-- A missing install reply is compatible with either side of the commit.
An exact begin returns the retained reservation before the commit and the
immutable receipt after it. Neither recovery read changes its state. -/
public theorem unobserved_install_recovery {state : State} {promotion : VerifiedPromotion}
    (pending : state.pending = some promotion.ready.request)
    (unpublished : state.receipt promotion.ready.request.operation = none)
    (exact : Matches promotion.ready.request state.scope state.current state.watermark) :
    let installed := (state.install promotion).2
    state.view = .pending promotion.ready.request ∧
      installed.view = .active promotion.ready.request.candidate promotion.ready.fence.watermark ∧
      state.begin promotion.ready.request = (.pending, state) ∧
      installed.begin promotion.ready.request = (.completed promotion.receipt, installed) := by
  rw [first_install pending unpublished exact]
  simp [view, begin, exact.1, pending, unpublished, publish, VerifiedPromotion.receipt,
    Function.update_self]

/-- A changed current writer came from an exact pending reservation and a
strictly newer checked incarnation. -/
public theorem install_replaces_exactly {state : State} {promotion : VerifiedPromotion}
    (changed : (state.install promotion).2.current ≠ state.current) :
    state.pending = some promotion.ready.request ∧
    Matches promotion.ready.request state.scope state.current state.watermark ∧
    state.current.epoch < (state.install promotion).2.current.epoch := by
  rcases install_cases state promotion with unchanged | ⟨published, exactPending, _, exact⟩
  · exact False.elim (changed (congrArg State.current unchanged))
  refine ⟨exactPending, exact, ?_⟩
  rw [published]
  simp only [publish]
  rw [← exact.2.1]
  exact Request.epoch_advances promotion.ready.valid

/-- A new route installation projects to journal publication at an already
closed cut. The provider must relate the exact fence and applied positions
to authoritative journal prefixes. -/
public theorem install_denotesPublish {state : State} {promotion : VerifiedPromotion}
    (changed : (state.install promotion).2.current ≠ state.current)
    (before : AuthorityHandoff.State Entry) (journal : Position → List Entry)
    (closed : before.admission = .fenced)
    (sameEpoch : before.authority.writer.epoch = state.current.epoch)
    (finalCut : before.authority.protectedLog = journal promotion.ready.fence.watermark)
    (prefixSound : ∀ {applied required}, applied.Covers required → journal required <+: journal applied) :
    let committed := (state.install promotion).2
    ∃ after, before.Step after ∧ after.route = some committed.current.epoch ∧
      after.authority.protectedLog = journal committed.watermark ∧
      after.authority.writer.observation = journal promotion.activated.applied := by
  rcases install_cases state promotion with unchanged | ⟨published, _, _, exact⟩
  · exact False.elim (changed (congrArg State.current unchanged))
  rw [published]
  exact promotion.denotesPublish before journal closed
    (sameEpoch.trans (congrArg Route.epoch exact.2.1).symm) finalCut prefixSound

/-- A committed transition preserves every prior receipt, and does not
decrease the writer epoch or its retained protection. -/
public def Preserves (before after : State) : Prop :=
  before.current.epoch ≤ after.current.epoch ∧ after.watermark.Covers before.watermark ∧
  ∀ key receipt, before.receipt key = some receipt → after.receipt key = some receipt

private theorem Preserves.refl (state : State) : Preserves state state :=
  ⟨Nat.le_refl _, ⟨rfl, Nat.le_refl _⟩, fun _ _ retained => retained⟩

private theorem Preserves.trans {a b c : State} (ab : Preserves a b) (bc : Preserves b c) :
    Preserves a c :=
  ⟨ab.1.trans bc.1, bc.2.1.trans ab.2.1, fun k r h => bc.2.2 k r (ab.2.2 k r h)⟩

private theorem begin_preserves (state : State) (request : Request) :
    Preserves state (state.begin request).2 := by
  grind [begin, Preserves, Position.Covers]

private theorem install_preserves (state : State) (promotion : VerifiedPromotion) :
    Preserves state (state.install promotion).2 := by
  rcases install_cases state promotion with unchanged | ⟨published, _, unpublished, _, predecessor, watermark⟩
  · rw [unchanged]
    exact Preserves.refl state
  rw [published]
  refine ⟨?_, ?_, ?_⟩
  · rw [← predecessor]
    exact Nat.le_of_lt (Request.epoch_advances promotion.ready.valid)
  · rw [← watermark]
    exact promotion.ready.fencedPosition
  · intro key receipt retained
    have other : key ≠ promotion.ready.request.operation := by
      intro same
      subst key
      rw [unpublished] at retained
      contradiction
    simpa [publish, Function.update_of_ne other] using retained

/-- Changes made by committed begin and install transactions. -/
public inductive Step (state : State) : State → Prop where
  | begin (request : Request) : Step state (state.begin request).2
  | install (promotion : VerifiedPromotion) : Step state (state.install promotion).2

/-- Any finite history of committed route operations preserves every earlier
receipt, the writer epoch, and the old protected watermark. -/
public theorem history_preserves {before after : State}
    (history : Relation.ReflTransGen Step before after) : Preserves before after := by
  induction history with
  | refl => exact Preserves.refl _
  | tail _ step ih =>
    cases step with
    | begin request => exact ih.trans (begin_preserves _ request)
    | install promotion => exact ih.trans (install_preserves _ promotion)

end State

end Hydra.Completion.PromotionRoute
