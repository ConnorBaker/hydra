module

public import HydraDelivery.NamedDelivery.Command
public import HydraDelivery.Store.NamedReceipt.Receiver
import all HydraDelivery.NamedDelivery
import all HydraDelivery.NamedDelivery.Command
import all HydraDelivery.Store.NamedReceipt.Receiver
import all HydraStore.NamedReceipt.Handoff
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

namespace Hydra.Controller.NamedDelivery.Command

open Lean Store NamedReceipt
local notation "World" => ST.Internal.Void IO.RealWorld
variable {order : Order} {registry : Retention.Registry} {a b s t : World}

private theorem route {host receiver port limit claim}
    (ok : checkRoute order host receiver port limit s = .ok claim t) :
    order.receiver = receiver := by
  unfold checkRoute at ok
  obtain ⟨_, _, _, ok⟩ := EST.bind_ok.mp ok
  split at ok
  case isFalse => cases ok
  rename_i valid
  simp only [Bool.and_eq_true, beq_iff_eq] at valid
  exact valid.1.1.1.1.1.1

private theorem same_receiver {other : Order} (same : (other == order) = true) :
    other.receiver = order.receiver := by
  cases other
  cases order
  simp only [BEq.beq, instBEqOrder.beq, Bool.and_eq_true, decide_eq_true_eq] at same
  exact same.1

/-- The two protected policies agree on the intended receiver whenever
the orders read by the sender and listener compare equal. -/
public theorem route_agreement {file path senderFile senderPath cfg policy other}
    (left : sender senderFile senderPath a = .ok (policy, other) b)
    (right : listener file path s = .ok (cfg, order) t)
    (same : (other == order) = true) :
    policy.receiver = cfg.receiver ∧ cfg.receiver = order.receiver ∧
    cfg.directory = order.directory := by
  unfold sender at left
  obtain ⟨_, _, _, left⟩ := EST.bind_ok.mp left
  split at left
  case isFalse => cases left
  obtain ⟨_, _, _, left⟩ := EST.bind_ok.mp left
  obtain ⟨_, _, checked, left⟩ := EST.bind_ok.mp left
  split at left
  case isFalse => cases left
  cases left
  unfold listener at right
  obtain ⟨_, _, _, right⟩ := EST.bind_ok.mp right
  obtain ⟨_, _, _, right⟩ := EST.bind_ok.mp right
  obtain ⟨_, _, accepted, right⟩ := EST.bind_ok.mp right
  split at right
  case isFalse => cases right
  rename_i destination
  obtain ⟨_, _, _, done⟩ := EST.bind_ok.mp right
  cases done
  unfold discard at accepted
  obtain ⟨_, _, accepted, _⟩ := EST.bind_ok.mp accepted
  exact ⟨(route checked).symm.trans ((same_receiver same).trans (route accepted)),
    (route accepted).symm, eq_of_beq destination⟩

end Hydra.Controller.NamedDelivery.Command

namespace Hydra.Store.NamedReceipt.Receiver

open Lean Retention Controller.NamedDelivery
local notation "World" => ST.Internal.Void IO.RealWorld
variable {order : Order} {claim : Claim} {registry : Registry} {a b s t : World}

private theorem saved {raw ref}
    (ok : confirmedMarker order claim registry s = .ok (raw, ref) t) :
    ∃ u v report,
      IO.FS.readFile (registry.directory / (claim.key ++ ".delivery.json")) u = .ok raw v ∧
      raw = record order report ∧ checkReport claim order.directory report = .ok ref := by
  unfold confirmedMarker at ok
  dsimp only at ok
  obtain ⟨_, _, _, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨_, _, _, ok⟩ := EST.bind_ok.mp ok
  split at ok
  case isFalse => cases ok
  obtain ⟨_, _, read, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨value, _, _, ok⟩ := EST.bind_ok.mp ok
  split at ok
  case isFalse => cases ok
  rename_i valid
  obtain ⟨_, _, checked, ok⟩ := EST.bind_ok.mp ok
  cases ok
  simp only [Bool.and_eq_true] at valid
  refine ⟨_, _, value, read, eq_of_beq valid.1, ?_⟩
  cases e : checkReport claim order.directory value <;> rw [e] at checked <;> cases checked
  rfl

/-- A confirmation on the recovery-only route requires the same protected
order and first report at startup and on this call, and two live checks at
that exact reference. Only the later check supplies the reply. -/
public theorem resumeOnly_confirmed {call : Call} {q echo : Request} {report : Json}
    (opened : resumeOnly order registry a = .ok call b)
    (accepted : call q s = .ok ⟨echo, .confirmed report⟩ t) :
    echo = q ∧ (q.order == order) = true ∧ q.check.isOk = true ∧
    ∃ claim ref first, order.check = .ok claim ∧ registry.destination = claim.destination ∧
      registry.directory.toString = order.directory ∧
      (q.action == .probe || q.action == .observe ref) = true ∧
      checkReport claim order.directory first = .ok ref ∧
      ∃ i j k l u v x y, ∃ prior result : Confirmed claim,
        IO.FS.readFile (registry.directory / (claim.key ++ ".delivery.json")) i =
          .ok (Json.mkObj [("order", toJson order), ("report", first)]).compress j ∧
        observe claim registry ref k = .ok prior l ∧
        IO.FS.readFile (registry.directory / (claim.key ++ ".delivery.json")) u =
          .ok (Json.mkObj [("order", toJson order), ("report", first)]).compress v ∧
        observe claim registry ref x = .ok result y ∧
        result.retained.handle.reference = ref.toUTF8 ∧
        encode result.retained = .ok report ∧ result.retained.observation.roots = #[claim.root] ∧
        ∀ path : String, claim.table[path]? = result.retained.observation.table[path]? := by
  unfold resumeOnly at opened
  obtain ⟨claim, _, selected, opened⟩ := EST.bind_ok.mp opened
  split at opened
  case isFalse => cases opened
  rename_i bound
  obtain ⟨⟨raw, ref⟩, _, start, opened⟩ := EST.bind_ok.mp opened
  obtain ⟨_, _, prior, opened⟩ := EST.bind_ok.mp opened
  cases opened
  unfold discard at prior
  obtain ⟨_, _, prior, _⟩ := EST.bind_ok.mp prior
  dsimp only at accepted
  split at accepted
  case isFalse => cases accepted
  rename_i valid
  obtain ⟨_, _, current, accepted⟩ := EST.bind_ok.mp accepted
  split at accepted
  case isFalse => cases accepted
  rename_i matched
  obtain ⟨result, _, live, accepted⟩ := EST.bind_ok.mp accepted
  obtain ⟨_, _, encoded, accepted⟩ := EST.bind_ok.mp accepted
  cases accepted
  simp only [Bool.and_eq_true, beq_iff_eq] at bound
  simp only [Bool.and_eq_true] at valid
  rw [eq_of_beq matched] at current
  obtain ⟨_, _, first, read, same, checked⟩ := saved start
  obtain ⟨_, _, _, again, _⟩ := saved current
  rw [same] at read again
  refine ⟨rfl, valid.1.1, valid.1.2, claim, ref, first, ?_, bound.1, bound.2, valid.2,
    checked, _, _, _, _, _, _, _, _, _, result, read, prior, again, live,
    (Handoff.observe_returns live).2, ?_, result.roots, result.metadata_eq⟩
  · cases h : order.check <;> rw [h] at selected <;> cases selected
    rfl
  · cases h : encode result.retained <;> rw [h] at encoded <;> cases encoded
    rfl

end Hydra.Store.NamedReceipt.Receiver
