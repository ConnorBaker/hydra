import HydraDeliveryPostgres.NamedDelivery.Journal.Group
import HydraDeliveryLaws.NamedDelivery.Grpc
import HydraDeliveryLaws.NamedDelivery.Publication
import HydraFoundation.EST

namespace Hydra.Controller.NamedDelivery.Postgres.Journal
open Lean Store Protocol.NamedDelivery NamedDelivery.Publication
open NamedReceipt hiding observe
open PublicationRefinement.Joint (VerifiedRead)
local notation "World" => ST.Internal.Void IO.RealWorld

variable {j : Journal} {scope : Scope} {s t : World} {call : Call}
  {root : PublicationEvidence.Artifact}

/-- An unconfirmed issue ends the read at the journal, before any receiver call. -/
theorem pending {state : State scope}
    (read : j.load scope s = .ok (some state) t) (noneYet : state.first = none) :
    reader (j.lookup scope.directory scope.artifact) call scope.query s = ⟨.missing, t⟩ := by
  apply missing
  unfold lookup
  refine EST.bind_ok.mpr ⟨_, _, read, ?_⟩
  simp only [noneYet]
  rfl

-- JSON comparison alone would not prove this. The assembler copies the
-- original receipt without reserializing it, and all other fields are strings.
private theorem assembled {q : Query} {entry : Entry} {order : Order} {reference : String}
    (bound : bindEntry q entry = some (order, reference)) : order = entry.issued.order := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, made, compared, _⟩ := bindEntry_iff.mp bound
  obtain ⟨_, _, _, _, _, _, _, same, _⟩ := Issue.attributed made
  have receipt : order.receipt = entry.issued.order.receipt := by rw [same]
  generalize entry.issued.order = original at receipt compared ⊢
  cases original
  cases order
  simp only [BEq.beq, instBEqOrder.beq, Bool.and_eq_true] at compared
  simp only [decide_eq_true_eq] at compared
  rw [Order.mk.injEq]
  obtain ⟨a, b, c, d, e, f, g, h, i, j, k, _⟩ := compared
  exact ⟨a, b, c, d, e, f, g, h, i, j, k, receipt⟩

private theorem returned {order : Order} {reference : String}
    (ok : observe order reference call s = .ok (.observed root) t) :
    ∃ claim nonce report u, order.check = .ok claim ∧ claim.root = root ∧
      let q : Request := ⟨order, nonce, .observe reference⟩
      ∃ echo, call q u = .ok ⟨echo, .confirmed report⟩ t := by
  unfold observe at ok
  obtain ⟨session, _, init, rest⟩ := EST.bind_ok.mp ok
  have prep : prepare order (some reference) = .ok session := by
    cases h : prepare order (some reference) <;> rw [h] at init <;> cases init
    rfl
  obtain ⟨response, _, sent, ret⟩ := EST.bind_ok.mp rest
  cases response with
  | refused => cases ret
  | confirmed ack =>
    cases ret
    obtain ⟨same, expected, checked, _⟩ := confirmed prep ack
    obtain ⟨action, nonce, ⟨echo, outcome⟩, u, routed, request, reply, _⟩ :=
      send_origin (session := session) (call := call) (p := .observe) (exchange_iff.mpr sent)
    rw [expected] at routed
    change action = .observe reference at routed
    change outcome = .confirmed ack.json at reply
    subst action outcome
    rw [same] at request
    exact ⟨_, nonce, _, u, checked, rfl, echo, exchange_iff.mp request⟩

/-- The successful reader actually loaded a confirmed issue and challenged
its exact stored order at the first receiving reference. -/
theorem observed
    (ok : reader (j.lookup scope.directory scope.artifact) call scope.query s =
      ⟨.observed root, t⟩) :
    ∃ state : State scope, ∃ first u reference claim,
      j.load scope s = .ok (some state) u ∧ state.first = some first ∧
      Issue.assemble scope.query.selection.job scope.query.selection.output scope.query.citation
        state.winner ⟨scope.query.receiver, state.event.request.directory⟩ state.event.request.source
        state.event.order.receipt = .ok state.event.order ∧
      state.event.order.checkReport first = .ok reference ∧
      state.event.order.check = .ok claim ∧ claim.root = root ∧ root = scope.artifact ∧
      observe state.event.order reference call u = .ok (.observed root) t := by
  obtain ⟨e, u, order, ref, found, bound, done⟩ := observed_iff.mp ok
  have same := assembled bound
  obtain ⟨_, _, _, _, _, _, _, _, _, _, issued, _, pinned⟩ := bindEntry_iff.mp bound
  subst order
  unfold lookup at found
  obtain ⟨_ | state, v, loaded, rest⟩ := EST.bind_ok.mp found
  · cases rest
  dsimp only at rest
  cases saved : state.first with
  | none => rw [saved] at rest; cases rest
  | some first =>
    rw [saved] at rest
    cases rest
    obtain ⟨_, _, _, _, _, _, _, _, _, _, claim, checked, artifact⟩ := state.bound
    obtain ⟨_, _, _, _, checked', rootEq, _⟩ := returned done
    change state.event.order.check = _ at checked'
    rw [checked] at checked'
    cases checked'
    exact ⟨state, first, _, ref, claim, loaded, saved, issued, pinned, checked, rootEq,
      rootEq.symm.trans artifact, done⟩

/-- A successful client observation issued a challenge at the recovered
reference. Pair that exchange with the appointed handler to recover the
actual full-table capture. The handler pairing is external. -/
theorem observed_client {endpoint limit order reference claim}
    (checked : Order.check order = .ok claim)
    (ok : observe order reference (Grpc.client endpoint limit) s = .ok (.observed root) t) :
    ∃ nonce report u,
      let q : Request := ⟨order, nonce, .observe reference⟩
      let bytes := Grpc.encodeReply ⟨q, .confirmed report⟩
      Grpc.client endpoint limit q u = .ok ⟨q, .confirmed report⟩ t ∧
      Grpc.Received endpoint limit q bytes ∧
      ∀ registry transfer peer a b x y,
        Receiver.openCallWith order registry transfer a = .ok peer b →
        Grpc.handle limit peer (Grpc.encodeRequest q) x = .ok (bytes, .ok) y →
        registry.destination = claim.destination ∧ registry.directory.toString = order.directory ∧
        ∃ result : Confirmed claim, ∃ v w z,
          NamedReceipt.observe claim registry reference v = .ok result w ∧
          result.retained.handle.reference = reference.toUTF8 ∧
          result.retained.observation.roots = #[root] ∧
          (∀ path : String, claim.table[path]? = result.retained.observation.table[path]?) ∧
          VerifiedRead registry (Handoff.answer result).tag result.retained z := by
  obtain ⟨_, nonce, report, u, check, rootEq, echo, invoked⟩ := returned ok
  rw [checked] at check
  cases check
  obtain ⟨same, received, accepted⟩ := Grpc.client_received invoked
  change echo = _ at same
  subst echo
  refine ⟨nonce, report, u, invoked, received, ?_⟩
  intro registry transfer peer a b x y opened paired
  obtain ⟨_, decoded, _, _, _, action⟩ := Grpc.client_decoded invoked
  obtain ⟨_, _, _, _, _, _, _, _, _, selected, dest, dir, result, v, w, z,
    live, _, roots, rows, verified⟩ := Grpc.handle_observe opened decoded action paired accepted
  rw [checked] at selected
  cases selected
  exact ⟨dest, dir, result, v, w, z, live, (Handoff.observe_returns live).2,
    by rw [roots, rootEq], rows, verified⟩

open NamedEvaluationMaterialization.Postgres NamedRealizationConsumer.Postgres.ManagedObservation

/-- A fresh read on a replacement process uses the original trigger
registration and the result at the successful index of the whole group.
The selected scope is independent of the journal being read. -/
theorem observed_group {link render project jobset token placement id target a}
    (selected : scheduledGroup link render project jobset token placement id target a = .ok scope s)
    (ok : reader (j.lookup scope.directory scope.artifact) call scope.query s =
      ⟨.observed root, t⟩) :
    ∃ trigger b text registration grant item key c o result,
      Reconcile.groupTrigger link (toJson (project, jobset)).compress token.toUTF8 placement a =
        .ok trigger b ∧
      String.fromUTF8? trigger.run.binding = some text ∧ Json.parse text = .ok registration ∧
      ScheduledObservation.inspectGroup link render (toJson (project, jobset)).compress token.toUTF8
        placement id b = .ok (some (grant, some (item, key))) c ∧
      readPlacementResult (fun h bytes => Agent.NativeResult.read h bytes .named)
        (link.destination.writer · true) link.destination.config link.route.history link.route.scope
        link.rule item key c = .ok ⟨o, some result⟩ s ∧
      root = result.evidence.result.artifact ∧
      scope.query.citation.offers = Array.ofFn (Managed.placementOffer o) ∧
      scope.query.registration = some registration ∧
      ∃ state : State scope, ∃ first u reference claim,
        j.load scope s = .ok (some state) u ∧ state.first = some first ∧
        (scope.query.citation == state.event.citation) = true ∧
        (some registration == state.event.registration?) = true ∧
        state.event.order.receiver = target.receiver ∧ state.event.order.directory = target.directory ∧
        handle state.winner = dispatch result.grant.row.call result.grant.row.assignment ∧
        state.event.order.checkReport first = .ok reference ∧
        state.event.order.check = .ok claim ∧ claim.root = root ∧
        observe state.event.order reference call u = .ok (.observed root) t ∧
        ∃ held, NamedReceipt.decode state.winner.retained state.event.request.source = .ok held ∧
          held.root = root ∧ ∀ path : String, claim.table[path]? = held.table[path]? := by
  obtain ⟨_, _, _, reg, _, _, _, _, _, _, trigger, text, parsed, inspected, result, placed⟩ :=
    scheduledGroup_read selected
  obtain ⟨q, directory, art, offers, winner⟩ := ofPlacement_checked placed
  obtain ⟨_, _, _, registered, receiver, _⟩ := Managed.placementQuery_checked q
  obtain ⟨state, first, _, ref, claim, loaded, saved, issued, pinned, checked, same, rootEq, live⟩ := observed ok
  obtain ⟨_, _, _, _, _, _, _, route, _, _, _, held, _, _, _, _, _, _, _, checked',
    decoded, _, _, _, heldRoot, rows⟩ := Issue.attributed issued
  rw [checked] at checked'
  cases checked'
  obtain ⟨_, _, _, dir, citation, _, binding, _, assigned, _⟩ := state.bound
  rw [registered] at binding
  exact ⟨_, _, _, reg, _, _, _, _, _, _, trigger, text, parsed, inspected, result,
    rootEq.trans art, offers, registered, state, first, _, ref, claim, loaded, saved, citation,
    binding, by rw [route]; exact receiver, by rw [route]; exact dir.symm.trans directory,
    assigned.symm.trans winner, pinned, checked, same, live, held, decoded, heldRoot.trans same, rows⟩

end Hydra.Controller.NamedDelivery.Postgres.Journal
