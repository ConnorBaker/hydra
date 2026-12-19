module

public import HydraCompletionPromotion.Coordinator

/-! Callers of the promotion route authority depend on committed observations
and exact operation receipts. Different callers may open independent clients
of this authority. A failed connection supplies no routing observation. -/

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

/-- Rechecking a verified promotion recovers its complete receipt. -/
public theorem receiptView_verified (p : VerifiedPromotion) :
    receiptView? p.receipt.request p.receipt = some p.receipt := by
  simp [receiptView?, verify_receipt]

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

/-- Result of binding the immutable initial route of a scope. -/
public inductive Provision where
  | created
  | existing
  | conflict
  | invalid
  deriving DecidableEq, Repr

/-- The callable route authority. Deployments authorize provisioning and
promotion separately from routing observations. A failed or pending observation
cannot select a writer. The data writer must still fence once-issued routes. -/
public structure Store where
  /-- Bind the initial route and watermark for this scope once. -/
  provision : String → Route → Position → IO Provision
  /-- Read one committed view, including any exact pending request. -/
  observe : String → IO View
  /-- Reserve, publish, and recover the first exact receipt. -/
  routes : Routes

/-- After a verified publication, consult the routing authority again. No
callback is issued for a historical receipt whose candidate or cutoff is
no longer active. The callback must still fence stale requests at its own
effect. A returned Boolean reports the callback's own answer. -/
@[expose] public def Store.releaseIfCurrent (store : Store) (receipt : Receipt)
    (release : Receipt → IO Bool) : IO (Option Bool) := do
  let current ← store.observe receipt.request.scope
  if current = .active receipt.request.candidate receipt.fence.watermark then
    return some (← release receipt)
  return none

end Hydra.Completion.PromotionRoute
