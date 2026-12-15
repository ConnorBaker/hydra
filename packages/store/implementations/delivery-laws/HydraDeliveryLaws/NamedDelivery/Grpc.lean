import HydraDeliveryRpc.NamedDelivery.Grpc
import HydraDeliveryLaws.NamedReceipt.Receiver
import HydraStoreLaws.PublicationRefinement.Joint.Retention
import HydraFoundation.EST
import Init.System.IO
import Init.System.ST

/-! A pinned observation at the unary payload handler. Transport and
provisioning supply the correspondence between these calls and a peer. -/

namespace Hydra.Controller.NamedDelivery.Grpc

open Store.NamedReceipt
local notation "World" => ST.Internal.Void IO.RealWorld

variable {limit : Nat} {call : Call} {input output : ByteArray} {q : Request}
  {s t : World} {report : Lean.Json}

private theorem handled
    (decoded : decodeRequest limit input = some q)
    (ok : handle limit call input s = .ok (output, .ok) t)
    (accepted : decodeReply limit q output = some ⟨q, .confirmed report⟩) :
    ∃ echoed actual, call q s = .ok ⟨echoed, .confirmed actual⟩ t ∧
      output = encodeReply ⟨echoed, .confirmed actual⟩ ∧ (report == actual) = true := by
  unfold handle at ok
  rw [decoded] at ok
  obtain ⟨value, u, read, rest⟩ := EST.bind_ok.mp ok
  have lift : (liftM (call q).toBaseIO : IO (Except IO.Error Reply)) s =
      match call q s with
      | .ok answer v => EST.Out.ok (Except.ok answer) v
      | .error e v => EST.Out.ok (Except.error e) v := by
    change EST.Out.ok ((call q).toBaseIO s).val ((call q).toBaseIO s).state = _
    unfold EIO.toBaseIO
    cases call q s <;> rfl
  rw [lift] at read
  cases result : call q s with
  | error => rw [result] at read; cases read; cases rest
  | ok reply =>
    rw [result] at read
    cases read
    dsimp only at rest
    split at rest
    case isTrue => cases rest
    split at rest
    case isFalse => cases rest
    rename_i same
    cases rest
    rw [accepted] at same
    rcases reply with ⟨echoed, _ | actual | _⟩
    all_goals
      change ((_ == _) && _ : Bool) = true at same
      have eq := (Bool.and_eq_true_iff.mp same).2
    · contradiction
    · exact ⟨_, _, rfl, rfl, eq⟩
    · contradiction

open Store.PublicationRefinement.Joint in
/-- A pinned request decoded at the provisioned handler and a confirmation
accepted for the same request recover a verified observation. The response
bytes encode the actual callback report. JSON comparison need not be
propositional equality. The caller must authenticate and pair the exchange. -/
theorem handle_observe {order : Order} {registry : Store.Retention.Registry}
    {transfer : Transfer} {a b : World} {reference : String}
    (opened : Receiver.openCallWith order registry transfer a = .ok call b)
    (decoded : decodeRequest limit input = some q)
    (action : q.action = .observe reference)
    (ok : handle limit call input s = .ok (output, .ok) t)
    (accepted : decodeReply limit q output = some ⟨q, .confirmed report⟩) :
    input = encodeRequest q ∧ output = encodeReply ⟨q, .confirmed report⟩ ∧
    (q.order == order) = true ∧ q.check.isOk = true ∧
    ∃ actual claim, call q s = .ok ⟨q, .confirmed actual⟩ t ∧
      output = encodeReply ⟨q, .confirmed actual⟩ ∧ (report == actual) = true ∧
      order.check = .ok claim ∧ registry.destination = claim.destination ∧
      registry.directory.toString = order.directory ∧
      ∃ result : Confirmed claim, ∃ u v y,
        observe claim registry reference u = .ok result v ∧
        encode result.retained = .ok actual ∧
        result.retained.observation.roots = #[claim.root] ∧
        (∀ path : String, claim.table[path]? = result.retained.observation.table[path]?) ∧
        VerifiedRead registry (Handoff.answer result).tag result.retained y := by
  obtain ⟨_, canonical⟩ := Option.filter_eq_some_iff.mp decoded
  obtain ⟨_, response, _⟩ := decodeReply_exact accepted
  obtain ⟨echoed, actual, called, bytes, same⟩ := handled decoded ok accepted
  obtain ⟨rfl, agreed, checked, claim, selected, dest, dir, u, v, result, observed,
    encoded, _, _, tag, _, _, _, label, _, y, capture⟩ :=
    Receiver.openCallWith_observe opened action called
  exact ⟨eq_of_beq canonical, response, agreed, checked, actual, claim, called, bytes, same,
    selected, dest, dir, result, u, v, y, observed, encoded, result.roots,
    result.metadata_eq, by rw [label]; exact retained_read capture⟩

end Hydra.Controller.NamedDelivery.Grpc
