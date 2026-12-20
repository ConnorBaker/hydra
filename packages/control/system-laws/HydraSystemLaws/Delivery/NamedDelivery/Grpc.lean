module

public import HydraSystemLaws.Delivery.NamedDelivery.Issue.Delivery
public import HydraDeliveryRpc.NamedDelivery.Grpc
public import HydraDeliveryRpc.NamedDelivery.Archive
public import HydraDeliveryRpcLaws.NamedDelivery.Grpc
public import HydraDeliveryRpcLaws.NamedDelivery.Archive
public import HydraSystemLaws.Delivery.NamedDelivery.Publication
public import HydraSystemLaws.Delivery.NamedReceipt.Receiver
public import HydraSystemLaws.Store.PublicationRefinement.Joint.Retention
public import HydraFoundationProof.WP
import HydraTransportLaws.Grpc.Unary
import all HydraDelivery.NamedDelivery
import all HydraDeliveryNix.Store.NamedReceipt.Receiver
import all HydraDeliveryRpc.NamedDelivery.Grpc
import all HydraDeliveryRpc.NamedDelivery.Archive

/-! A pinned observation at the unary payload handler. Transport and
provisioning supply the correspondence between these calls and a peer. -/

open Hydra.WP Std.WP

namespace Hydra.Controller.NamedDelivery.Grpc

open Store.NamedReceipt

variable {limit : Nat} {call : Call} {input output : ByteArray} {q : Request}
  {s t : World} {report : Lean.Json}

-- Both filters have succeeded. The payload decoder is independent of
-- the caller's JSON representation of the echoed order.
private theorem same_outcome {q' : Request} {left right : Reply}
    (a : decodeReply limit q output = some left)
    (b : decodeReply limit q' output = some right) :
    left.outcome = right.outcome := by
  obtain ⟨_, ha, rfl⟩ := Option.map_eq_some_iff.mp (Option.filter_eq_some_iff.mp a).1
  obtain ⟨_, hb, rfl⟩ := Option.map_eq_some_iff.mp (Option.filter_eq_some_iff.mp b).1
  exact Option.some.inj (ha.symm.trans hb)

/-- A decoded confirmation at the paired handler identifies the exact
callback and its encoded reply, retaining the codec’s JSON comparison. -/
public theorem handled {requested : Request}
    (decoded : decodeRequest limit input = some q)
    (ok : handle limit call input s = .ok (output, .ok) t)
    (accepted : decodeReply limit requested output = some ⟨requested, .confirmed report⟩) :
    ∃ echoed actual, call q s = .ok ⟨echoed, .confirmed actual⟩ t ∧
      output = encodeReply ⟨echoed, .confirmed actual⟩ ∧ (report == actual) = true := by
  apply Triple.of_ok ok
  unfold handle
  rw [decoded]
  set_option experimental.vcgen true in vcgen
  all_goals cases (Prod.mk.inj ‹(_, _) = (_, _)›).2
  rename_i r _ hcalled _ hdec hpair ht
  cases ht
  have heq : response = output := (Prod.mk.inj hpair).1
  rw [← heq] at accepted
  cases readback : decodeReply limit q (encodeReply r) with
  | none => rw [readback] at hdec; cases hdec
  | some dec =>
    rw [readback] at hdec
    obtain ⟨echo, outcome⟩ := dec
    have eq := same_outcome readback accepted
    change outcome = .confirmed report at eq
    subst outcome
    rcases r with ⟨echoed, _ | actual | _⟩
    all_goals
      change ((_ == _) && _ : Bool) = true at hdec
      have compared := (Bool.and_eq_true_iff.mp hdec).2
    · contradiction
    · exact ⟨_, _, hcalled, heq.symm, compared⟩
    · contradiction

open Store.PublicationRefinement.Joint in
/-- A pinned request decoded at the provisioned handler and a confirmation
accepted by the client recover a verified observation. The response
bytes encode the actual callback report. JSON comparison need not be
propositional equality. The caller must authenticate and pair the exchange. -/
public theorem handle_observe {requested : Request} {order : Order} {registry : Store.Retention.Registry}
    {transfer : Transfer} {a b : World} {reference : String}
    (opened : Receiver.openCallWith order registry transfer a = .ok call b)
    (decoded : decodeRequest limit input = some q)
    (action : q.action = .observe reference)
    (ok : handle limit call input s = .ok (output, .ok) t)
    (accepted : decodeReply limit requested output = some ⟨requested, .confirmed report⟩) :
    input = encodeRequest q ∧ output = encodeReply ⟨requested, .confirmed report⟩ ∧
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
public def Received (endpoint : Transport.Grpc.Endpoint) (limit : Nat) (q : Request)
    (bytes : ByteArray) : Prop :=
  let budget := 2 * limit + 65536
  ∃ (deadline : Nat) (u v : World),
    (endpoint.withConnectionBefore deadline (maxReceivedWireBytes := some budget)
      (fun connection => do
        let response ← Transport.Grpc.boundedUnaryResponse connection budget
          "hydra.delivery.v1.Receiver" "Reconcile" endpoint.authority (encodeRequest q)
        Transport.Grpc.unaryBody "delivery" limit response) : IO ByteArray) u = .ok bytes v

public theorem client_received {endpoint : Transport.Grpc.Endpoint} {reply : Reply}
    (returned : client endpoint limit q s = .ok reply t) :
    reply.request = q ∧ Received endpoint limit q (encodeReply reply) ∧
      decodeReply limit q (encodeReply reply) = some reply := by
  apply Triple.of_ok returned
  unfold client
  set_option experimental.vcgen true in vcgen <;> cases ‹_ = reply›
  · exact (decodeReply_exact ‹decodeReply limit q _ = some reply›).1
  · rename_i hcall _ _ _ _ _ hdec _
    rw [Hydra.Transport.Grpc.UnaryEndpoint.callBodyBefore_eq] at hcall
    obtain ⟨_, rfl, _⟩ := decodeReply_exact hdec
    exact ⟨_, _, _, hcall⟩
  · rename_i hdec _; obtain ⟨_, rfl, _⟩ := decodeReply_exact hdec; exact hdec

/-- The request at the handler can have a different JSON object tree.
It has the checked wire bytes, order comparison, challenge and action. -/
public def Decoded (limit : Nat) (sent actual : Request) : Prop :=
  decodeRequest limit (encodeRequest sent) = some actual ∧
  encodeRequest sent = encodeRequest actual ∧
  (actual.order == sent.order) = true ∧ actual.nonce = sent.nonce ∧ actual.action = sent.action

/-- Recover the checked request from the client's own preflight. No
assumption that JSON encoding preserves tree shape is needed. -/
public theorem client_decoded {endpoint : Transport.Grpc.Endpoint} {reply : Reply}
    (returned : client endpoint limit q s = .ok reply t) :
    ∃ actual, Decoded limit q actual := by
  apply Triple.of_ok returned
  unfold client
  set_option experimental.vcgen true in vcgen
  have hbeq : (decodeRequest limit (encodeRequest q) == some q) = true := by assumption
  cases decoded : decodeRequest limit (encodeRequest q) with
  | none => rw [decoded] at hbeq; cases hbeq
  | some actual =>
    rw [decoded] at hbeq
    have canonical := (Option.filter_eq_some_iff.mp decoded).2
    change (actual.order == q.order && (actual.nonce == q.nonce && actual.action == q.action)) = true at hbeq
    obtain ⟨order, nonce, action⟩ := by simpa [Bool.and_eq_true] using hbeq
    refine ⟨actual, decoded, eq_of_beq canonical, order, nonce, ?_⟩
    generalize actual.action = a, q.action = b at action ⊢
    cases a <;> cases b <;> first | rfl | contradiction | exact congrArg Action.observe (by simpa using action)

/-- Compare the direct and served cache receivers on the same order. The
server must decode the exact typed request, and its successful handler
equation must account for the client's bytes at a common codec limit. -/
public theorem client_confirmed_agree {endpoint : Transport.Grpc.Endpoint} {order : Order}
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

open Protocol.NamedDelivery in
private theorem observe_call {order : Order} {reference : String} {publish : Publish}
    (done : deliver order (some reference) call publish s = .ok report t) :
    ∃ nonce echo u, call ⟨order, nonce, .observe reference⟩ u =
      .ok ⟨echo, .confirmed report⟩ t := by
  obtain ⟨session, ack, _, rfl, fixed, pinned, history⟩ := delivered done
  rw [pinned] at history
  change Exchange Phase.observe (session.send call Phase.observe) (.confirmed ack) s t at history
  obtain ⟨action, nonce, ⟨echo, outcome⟩, u, routed, step, accepted, _⟩ := send_origin history
  rw [pinned] at routed
  change action = .observe reference at routed
  change outcome = .confirmed ack.json at accepted
  subst action outcome
  rw [fixed] at step
  exact ⟨nonce, echo, u, exchange_iff.mp step⟩

open Store.PublicationRefinement.Joint Issue in
/-- The issued assignment, saved reference and actual client call agree.
The client's preflight identifies the request decoded by a paired
handler at the same payload limit. The pinned reference survives decoding
and the receiving read matches the worker's verified read.
Endpoint identity, pairing and history provenance remain external. -/
public theorem restart_reads {id : NamedRealizationConsumer.Identity}
    {job : List String} {output source : String} {c : Citation} {w : Winner}
    {target : Target} {receipt : Lean.Json} {o : Order}
    {endpoint : Transport.Grpc.Endpoint} {route : Option Command.DirectRoute}
    {state : System.FilePath} {publish : Publish}
    {sqlite database : System.FilePath} {claimant : UInt64}
    {ledger : NamedRealizationConsumer.Ledger id}
    {boundary : Agent.ExecutionAuthority.ManagedExecution UInt64 UInt64 String Store.Realization.Bundle}
    {worker : Store.Retention.Registry} {p q : World}
    (winner : SQLite.Worker.read sqlite database claimant ledger boundary worker
      ⟨c.request, c.generation⟩ source p = .ok w q)
    (issued : assemble job output c w target source receipt = .ok o)
    (done : Command.run o state true (client endpoint limit) publish route s = .ok report t) :
    c.job = job ∧ c.output = output ∧
    c.history = id.history ∧ c.scope = id.scope ∧ w.offer ∈ c.offers ∧
    ∃ lineage dispatch identity built u v z,
      ledger.store.authority.lineage = some lineage ∧
      Completion.ResourceReservedSQLite.successfulDispatch sqlite database lineage id.scope
        ⟨c.request, c.generation⟩ u = .ok (some dispatch) v ∧
      NamedRetention.selection ledger boundary worker
          ⟨⟨c.request, c.generation⟩, dispatch.operation, ⟨claimant, none, dispatch.descriptor⟩⟩ v =
        .ok (identity, dispatch.assignment, built) z ∧
      dispatch.claimant = claimant ∧ built.outputName = output ∧ built.outputPath = w.path ∧
      o = ⟨target.receiver, target.directory, id.history, id.scope, toString c.request,
        toString c.generation, toString dispatch.operation, toString dispatch.assignment,
        toString claimant, dispatch.descriptor, source, receipt⟩ ∧
      ∃ (current : Store.Retention.Retained) (tag : String) (x : World) (held : Claim)
          (prior : Lean.Json) (ref : String) (a b : World) (nonce : String) (k : World),
        current.handle.reference = source.toUTF8 ∧
        current.handle.key = NamedRetention.retentionKey id ⟨c.request, c.generation⟩ ∧
        current.observation.roots.map (·.path) = #[w.path] ∧
        VerifiedRead worker tag current x ∧ encode current = .ok w.retained ∧
        decode w.retained source = .ok held ∧ held.root.path = w.path ∧
        ReadConfirmation o route state prior a b ∧
        o.checkReport prior = .ok ref ∧ o.checkReport report = .ok ref ∧
        deliver o (some ref) (client endpoint limit) publish b = .ok report t ∧
        let req : Request := ⟨o, nonce, .observe ref⟩
        let bytes := encodeReply ⟨req, .confirmed report⟩
        client endpoint limit req k = .ok ⟨req, .confirmed report⟩ t ∧
        Received endpoint limit req bytes ∧
        ∀ {registry : Store.Retention.Registry} {transfer : Transfer}
          {peer : Call} {l m r z : World},
          Receiver.openCallWith o registry transfer l = .ok peer m →
          handle limit peer (encodeRequest req) r = .ok (bytes, .ok) z →
          ∃ request actual claim, Decoded limit req request ∧
            peer request r = .ok ⟨request, .confirmed actual⟩ z ∧
            (report == actual) = true ∧ o.check = .ok claim ∧
            claim.source.reference = source.toUTF8 ∧
            registry.directory.toString = target.directory ∧
            registry.destination = claim.destination ∧
            ∃ (result : Confirmed claim) (f g y : World),
              observe claim registry ref f = .ok result g ∧
              result.retained.handle.reference = ref.toUTF8 ∧
              encode result.retained = .ok actual ∧
              result.retained.observation.roots = #[held.root] ∧
              (∀ path : String, held.table[path]? = result.retained.observation.table[path]?) ∧
              VerifiedRead registry (Handoff.answer result).tag result.retained y := by
  obtain ⟨prior, ref, a, b, saved, pinned, delivered⟩ := restart_pinned done
  obtain ⟨_, _, _, _, _, _, check, same, _⟩ := delivered_report issued delivered
  rw [← same ref rfl] at check
  obtain ⟨nonce, echo, k, returned⟩ := observe_call delivered
  obtain ⟨exactEcho, received, accepted⟩ := client_received returned
  change echo = _ at exactEcho
  subst echo
  obtain ⟨lineage, dispatch, identity, built, _, current, _, _, _, _, _, origin, _, success,
    selection, _, seen, _, owner, won, encoded, canonical, key, roots⟩ := SQLite.Worker.read_winner winner
  obtain ⟨_, _, x, first⟩ := Handoff.active_capture seen
  obtain ⟨name, out, history, scope, _, _, member, order, _, _, original, held, _, _, _, _, _, chosen, _, checked,
    observed, cited, _, path, root, rows⟩ := attributed issued
  rw [won] at history scope chosen
  refine ⟨name, out, history.symm, scope.symm, member, lineage, dispatch, identity, built, _, _, _,
    origin, success, selection, owner, chosen, by rw [won], by rw [order, won], current, _, x,
    held, prior, ref, a, b, nonce, k, canonical, key, ?_, retained_read first, encoded,
    observed, by rw [root, path], saved, pinned, check, delivered, returned, received, ?_⟩
  · rw [won]; exact roots
  intro registry transfer peer l m r z opened paired
  obtain ⟨request, decoded, wire, comparedOrder, challenge, action⟩ := client_decoded returned
  obtain ⟨_, _, _, _, actual, claim, invoked, _, compared, selected, dest, dir, result,
    f, g, y, read, bytes, roots, entries, verified⟩ :=
    handle_observe opened decoded action paired accepted
  have eq := Except.ok.inj (selected.symm.trans checked)
  subst claim
  exact ⟨request, actual, original, ⟨decoded, wire, comparedOrder, challenge, action⟩,
    invoked, compared, checked,
    original.canonical.trans (congrArg String.toUTF8 cited), by rw [dir, order], dest, result,
    f, g, y, read, (Handoff.observe_returns read).2, bytes, by rw [roots, root],
    fun address => (rows address).symm.trans (entries address), verified⟩

end Hydra.Controller.NamedDelivery.Grpc

namespace Hydra.Controller.NamedDelivery.Archive

open Hydra.Controller.NamedDelivery.Publication

/-- A paired lookup returning an entry used the original sender lock,
issuance and first confirmation. The caller separately authenticates this
peer and supplies fidelity of the codec at this payload. Current receiver
retention still requires a fresh Observe. -/
public theorem handled {limit resolve input output q e} {s t : World}
    (decoded : decodeRequest limit input = some q)
    (ok : handle limit resolve input s = .ok (output, .ok) t)
    (accepted : decodeReply limit q output = some (some e))
    (faithful : ∀ saved, encodeReply q saved = output → saved = some e) :
    e.issued.request.selection = q.selection ∧ e.issued.request.receiver = q.receiver ∧
    ∃ path, resolve q.selection q.receiver = some path ∧
      loadAck path s = .ok (some e) t ∧ ReadAck path e s t := by
  obtain ⟨_, selection, receiver⟩ := decodeReply_exact accepted
  apply Triple.of_ok ok
  unfold handle
  rw [decoded]
  set_option experimental.vcgen true in vcgen
  all_goals cases (Prod.mk.inj ‹(_, _) = (_, _)›).2
  · exact selection
  · exact receiver
  · rename_i path hpath saved _ hload _ _ hpair ht
    cases ht
    rw [faithful saved (Prod.mk.inj hpair).1] at hload
    exact ⟨path, hpath, hload, loadAck_read hload⟩

end Hydra.Controller.NamedDelivery.Archive
