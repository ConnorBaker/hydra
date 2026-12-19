module

public import HydraDelivery.NamedDelivery
import all HydraDelivery.NamedDelivery
import all HydraStoreApi.NamedReceipt.Report

namespace Hydra.Controller.NamedDelivery

open Store.NamedReceipt

/-- A typed answer is bound to the caller's original order, including the
whole selected worker table, and to any prior receiving reference.
This checks the reply itself, without asserting a live store observation. -/
public theorem confirmed {order : Order} {expected : Option String} {s : Session}
    (h : prepare order expected = .ok s) (a : Ack s) :
    s.order = order ∧ s.expected = expected ∧ order.check = .ok s.claim ∧
    (∀ r, expected = some r → r = a.reference) ∧
    ∃ b : Handoff.Bound s.claim order.directory s.claim.destination a.json,
      b.reference = a.reference := by
  have binding : s.order = order ∧ s.expected = expected := by
    unfold prepare at h
    split at h
    · contradiction
    · split at h
      · simp only [bind, Except.bind] at h
        split at h
        · contradiction
        · cases h; exact ⟨rfl, rfl⟩
      · cases h; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := binding
  refine ⟨rfl, rfl, s.checked, ?_, ?_⟩
  · intro r e
    simpa [e] using a.pinned
  · have valid := a.valid
    unfold Receiver.checkReport at valid
    cases b : Handoff.checkBound s.claim s.order.directory s.claim.destination a.json with
    | error msg => simp [b] at valid
    | ok bound => exact ⟨bound, by simpa [b] using valid⟩

/-- Validating a wire order produces a checked order whose claim equals `Order.check`. -/
public theorem Order.validate_check (order : Order) (claim : Claim) :
    order.check = .ok claim ↔ ∃ checked, order.validate = .ok checked ∧ checked.claim = claim := by
  unfold Order.check
  cases order.validate with
  | error e => simp [Except.map]
  | ok checked => simp [Except.map, eq_comm]

end Hydra.Controller.NamedDelivery
