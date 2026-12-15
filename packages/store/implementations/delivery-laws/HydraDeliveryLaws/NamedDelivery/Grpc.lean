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

/-- The client invoked Reconcile with the given request and received these
payload bytes. This records a local IO equation, without identifying a peer. -/
def Received (endpoint : Transport.Grpc.Endpoint) (limit : Nat) (q : Request)
    (bytes : ByteArray) : Prop :=
  let budget := 2 * limit + 65536
  ∃ (deadline : Nat) (u v : World),
    (endpoint.withConnectionBefore deadline (maxReceivedWireBytes := some budget)
      (fun connection => do
        let response ← Transport.Grpc.boundedUnaryResponse connection budget
          "hydra.delivery.v1.Receiver" "Reconcile" endpoint.authority (encodeRequest q)
        Transport.Grpc.unaryBody "delivery" limit response) : IO ByteArray) u = .ok bytes v

theorem client_received {endpoint : Transport.Grpc.Endpoint} {reply : Reply}
    (returned : client endpoint limit q s = .ok reply t) :
    reply.request = q ∧ Received endpoint limit q (encodeReply reply) ∧
      decodeReply limit q (encodeReply reply) = some reply := by
  unfold client at returned
  obtain ⟨_, _, _, rest⟩ := EST.bind_ok.mp returned
  obtain ⟨deadline, u, _, rest⟩ := EST.bind_ok.mp rest
  dsimp only at rest
  split at rest
  case isFalse => cases rest
  obtain ⟨bytes, v, received, rest⟩ := EST.bind_ok.mp rest
  cases decoded : decodeReply limit q bytes with
  | none => rw [decoded] at rest; cases rest
  | some answer =>
    rw [decoded] at rest
    obtain ⟨_, _, _, rest⟩ := EST.bind_ok.mp rest
    split at rest
    case isTrue => cases rest
    cases rest
    obtain ⟨echo, rfl, _⟩ := decodeReply_exact decoded
    exact ⟨echo, ⟨deadline, u, v, received⟩, decoded⟩

/-- Compare the direct and served cache receivers on the same order. The
server must decode the exact typed request, and its successful handler
equation must account for the client's bytes at a common codec limit. -/
theorem client_confirmed_agree {endpoint : Transport.Grpc.Endpoint} {order : Order}
    {registry remote : Store.Retention.Registry} {origin source : Store.Nix.Client}
    {a b c d x y i j : World} {peer : Call} {echoed echo : Request} {reply : Lean.Json}
    (opened : Receiver.openCall order registry origin a = .ok call b)
    (also : Receiver.openCall order remote source c = .ok peer d)
    (direct : call q s = .ok ⟨echoed, .confirmed report⟩ t)
    (returned : client endpoint limit q i = .ok ⟨echo, .confirmed reply⟩ j)
    (decoded : decodeRequest limit (encodeRequest q) = some q)
    (paired : handle limit peer (encodeRequest q) x =
      .ok (encodeReply ⟨echo, .confirmed reply⟩, .ok) y) :
    echoed = q ∧ echo = q ∧
    ∃ actual claim, peer q x = .ok ⟨q, .confirmed actual⟩ y ∧
      Received endpoint limit q (encodeReply ⟨q, .confirmed actual⟩) ∧
      (reply == actual) = true ∧ order.check = .ok claim ∧
      ∃ left right : Confirmed claim,
        encode left.retained = .ok report ∧ encode right.retained = .ok actual ∧
        (Handoff.answer left).subject = (Handoff.answer right).subject ∧
        ∀ path : String, left.retained.original[path]? = right.retained.original[path]? ∧
          left.retained.observation.table[path]? = right.retained.observation.table[path]? := by
  obtain ⟨same, received, accepted⟩ := client_received returned
  change echo = q at same
  subst echo
  obtain ⟨_, actual, invoked, bytes, compared⟩ := handled decoded paired accepted
  obtain ⟨agreed, rfl, claim, checked, results⟩ := Receiver.openCallWith_agree
    (transfer := cacheTransfer registry.nix origin registry.client)
    (other := cacheTransfer remote.nix source remote.client) opened also direct invoked
  rw [bytes] at received
  exact ⟨agreed, rfl, actual, claim, invoked, received, compared, checked, results⟩

end Hydra.Controller.NamedDelivery.Grpc
