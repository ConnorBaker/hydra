import HydraWebLaws.Jobsets.NamedPublication.History
import HydraDeliveryLaws.NamedDelivery.Grpc
import HydraDeliveryLaws.NamedDelivery.Issue.Delivery
import HydraDeliveryLaws.NamedDelivery.Publication.Subscriber

/-! A timed public path uses the protected first confirmation and a fresh
receiving observation. A sender restart can use a different connection. -/

namespace Hydra.Web.Jobsets.NamedPublication

open Hydra.Controller Hydra.Completion Hydra.Store
open NamedDelivery NamedDelivery.Publication
open Hydra.Protocol.NamedDelivery
open NamedReceipt hiding observe
open PublicationRefinement.Joint (VerifiedRead Interprets)

local notation "World" => ST.Internal.Void IO.RealWorld

/-- Connection parameters independent of the remaining time budget. -/
structure Route where
  /-- Host of the configured receiving endpoint. -/
  host : String
  /-- Port of the receiving service. -/
  port : UInt16
  /-- Maximum encoded payload size in bytes. -/
  limit : Nat

/-- Unary client installed on the scheduled reader. -/
def Route.call (route : Route) (remaining : Nat) : Call :=
  Grpc.client ⟨route.host, route.port, remaining⟩ route.limit

/-- Physical pairing and request decoding at the provisioned receiver.
No confirmation or successful capture is assumed. -/
def Route.Paired (route : Route) (registry : Retention.Registry)
    (order : Order) (reference : String) : Prop :=
  ∀ remaining nonce bytes,
    let q : Request := ⟨order, nonce, .observe reference⟩
    Grpc.Received ⟨route.host, route.port, remaining⟩ route.limit q bytes →
    Grpc.decodeRequest route.limit (Grpc.encodeRequest q) = some q ∧
    ∃ transfer peer a b x y, Receiver.openCallWith order registry transfer a = .ok peer b ∧
      Grpc.handle route.limit peer (Grpc.encodeRequest q) x = .ok (bytes, .ok) y

/-- An active observation with exact metadata and its receiving query. -/
def Capture (registry : Retention.Registry) (order : Order)
    (reference : String) (root : PublicationEvidence.Artifact) : Prop :=
  ∃ claim, order.check = .ok claim ∧ claim.root = root ∧ registry.destination = claim.destination ∧
    registry.directory.toString = order.directory ∧
    ∃ (result : Confirmed claim) (s t y : World),
      NamedReceipt.observe claim registry reference s = .ok result t ∧
      result.retained.observation.roots = #[root] ∧
      (∀ path : String, claim.table[path]? = result.retained.observation.table[path]?) ∧
      VerifiedRead registry (Handoff.answer result).tag result.retained y

variable {order : Order} {reference : String} {registry : Retention.Registry}
    {route : Route} {s t : World} {report : Lean.Json} {root : PublicationEvidence.Artifact}

private theorem Route.Paired.capture {remaining : Nat} {nonce : String} {echo : Request}
    (paired : route.Paired registry order reference)
    (returned : route.call remaining ⟨order, nonce, .observe reference⟩ s =
      .ok ⟨echo, .confirmed report⟩ t) :
    ∃ claim, order.check = .ok claim ∧ Capture registry order reference claim.root := by
  obtain ⟨same, received, accepted⟩ := Grpc.client_received returned
  change echo = _ at same
  subst echo
  obtain ⟨decoded, _, peer, _, _, _, _, opened, ok⟩ := paired remaining nonce _ received
  obtain ⟨_, _, _, _, _, claim, _, _, _, checked, destination, directory, result,
    x, y, z, live, _, roots, rows, trace⟩ := Grpc.handle_observe opened decoded rfl ok accepted
  exact ⟨claim, checked, claim, checked, rfl, destination, directory, result,
    x, y, z, live, roots, rows, trace⟩

private theorem indexed {deadline : Nat} {request : Request} {reply : Reply}
    (read : indexedCall route.call deadline request s = .ok reply t) :
    ∃ remaining u, 0 < remaining ∧ route.call remaining request u = .ok reply t := by
  unfold indexedCall at read
  obtain ⟨now, u, _, returned⟩ := Hydra.EST.bind_ok.mp read
  split at returned
  · exact ⟨_, _, Nat.sub_pos_of_lt (by assumption), returned⟩
  · cases returned

/-- The live indexed call reached the paired receiver for this exact root. -/
theorem Route.Paired.observed {deadline : Nat} (paired : route.Paired registry order reference)
    (run : NamedDelivery.Publication.observe order reference (indexedCall route.call deadline) s =
      .ok (.observed root) t) : Capture registry order reference root := by
  unfold NamedDelivery.Publication.observe at run
  obtain ⟨session, _, init, rest⟩ := Hydra.EST.bind_ok.mp run
  have prep : prepare order (some reference) = .ok session := by
    cases h : prepare order (some reference) <;> rw [h] at init <;> cases init
    rfl
  obtain ⟨response, _, sent, ret⟩ := Hydra.EST.bind_ok.mp rest
  cases response with
  | refused => cases ret
  | confirmed ack =>
    cases ret
    obtain ⟨same, expected, checked, _⟩ := confirmed prep ack
    obtain ⟨action, nonce, ⟨echo, outcome⟩, _, routed, request, reply, _⟩ :=
      send_origin (session := session) (call := indexedCall route.call deadline) (p := .observe) (exchange_iff.mpr sent)
    rw [expected] at routed
    change action = .observe reference at routed
    change outcome = .confirmed ack.json at reply
    subst action outcome
    rw [same] at request
    obtain ⟨_, _, _, returned⟩ := indexed (exchange_iff.mp request)
    obtain ⟨_, valid, captured⟩ := paired.capture returned
    rw [checked] at valid
    cases valid
    exact captured

private theorem Route.Paired.retry {budget : Nat} {publish : Publish}
    (paired : route.Paired registry order reference)
    (done : deliver order (some reference) (route.call budget) publish s = .ok report t) :
    ∃ claim, order.check = .ok claim ∧ Capture registry order reference claim.root := by
  obtain ⟨session, ack, _, _, same, expected, exchange⟩ := Hydra.Protocol.NamedDelivery.delivered done
  rw [expected] at exchange
  simp only [Conversation, Option.isSome_some, ↓reduceIte] at exchange
  obtain ⟨action, nonce, ⟨echo, outcome⟩, _, routed, request, reply, _⟩ :=
    send_origin (session := session) (call := route.call budget) (p := .observe) exchange
  rw [expected] at routed
  change action = .observe reference at routed
  change outcome = .confirmed ack.json at reply
  subst action outcome
  rw [same] at request
  exact paired.capture (exchange_iff.mp request)

open Hydra.Availability PublicationEvidence JobPublication Hydra.Protocol.JointObservation

/-- An observation-only restart under the same protected first confirmation
and a public read each verified the same decoded handle. Their interpreted
closures coincide even when tags differ. -/
theorem Capture.restart {budget : Nat} {publish : Publish}
    {state : System.FilePath} {direct : Option Command.DirectRoute} {initial : Lean.Json}
    (captured : Capture registry order reference root)
    (paired : route.Paired registry order reference)
    (first : order.checkReport initial = .ok reference)
    (stable : ∀ prior a b, Issue.ReadConfirmation order direct state prior a b → prior = initial)
    (run : Command.run order state true (route.call budget) publish direct s = .ok report t) :
    ∃ a b, Issue.ReadConfirmation order direct state initial a b ∧
    ∃ claim, order.check = .ok claim ∧ claim.root = root ∧
    ∃ (retry publicRead : Confirmed claim), ∃ u v x y earlier later i j,
      NamedReceipt.observe claim registry reference u = .ok retry v ∧
      NamedReceipt.observe claim registry reference x = .ok publicRead y ∧
      retry.retained.handle = publicRead.retained.handle ∧
      VerifiedRead registry earlier retry.retained i ∧
      VerifiedRead registry later publicRead.retained j ∧
      ∀ (previous view : DestinationObservation Artifact String),
        Interprets registry earlier retry.retained i previous →
        Interprets registry later publicRead.retained j view →
        referenceClosure view.resolved.refersTo {root} =
          referenceClosure previous.resolved.refersTo {root} ∧
        ∀ lost, usable view.resolved.refersTo (view.accepted \ lost) {root} ↔
          Disjoint (referenceClosure previous.resolved.refersTo {root}) lost := by
  obtain ⟨prior, ref, a, b, read, pinned, done⟩ := Issue.restart_pinned run
  obtain rfl := stable prior a b read
  rw [first] at pinned
  cases pinned
  obtain ⟨claim, checked, rfl, _, _, publicRead, x, y, _, live, _⟩ := captured
  obtain ⟨_, _, _, valid, _, _, _, retry, u, v, _, again, _⟩ := paired.retry done
  rw [checked] at valid
  cases valid
  obtain ⟨same, _, _, earlier, later, i, j, left, right, replay⟩ :=
    PublicationRefinement.Joint.named_replay again live
  exact ⟨a, b, read, claim, checked, rfl, retry, publicRead, u, v, x, y, earlier, later,
    i, j, again, live, same, left, right, replay⟩

open RealizationHandoff (SelectedIntent)

variable {gateway : NamedQueue.Gateway} {run : DurableReceipt} {grant : NamedQueue.EvaluationGrant}
  {cap : Capability} {sqlite db : System.FilePath} {cfg : NamedQueue.Config}
  {lineage : LedgerLineage} {scope : String} {row : SelectedIntent × Key}
  {build : Hydra.Jobset.Build} {pub : Hydra.Jobset.Publication} {paths : AckPaths}

/-- The indexed path selects the protected issuance. Its winning dispatch
and worker selection follow from the original worker read. Pairing the
timed call supplies a verified receiving capture at the first reference. -/
theorem Witness.at_capture {path : System.FilePath} {event : Entry}
    (installed : cap.reader = indexedReader paths cap.deadlineMs route.call)
    (routed : paths[(run.scope.1, run.scope.2, toString run.attempt.invocation,
      build.selection.name, build.selection.output)]? = some path)
    (stable : ∀ e u v, ReadAck path e u v → e = event)
    (seen : Witness gateway (bind cap sqlite db cfg lineage scope) run grant row build pub) :
    ∃ (q : NamedDelivery.Publication.Query), ∃ u v order reference root a b registered raw,
      ReadAck path event u v ∧
      q.selection = ⟨db.toString, run.scope.1, run.scope.2, run.triggerId,
        toString run.attempt.invocation, build.selection.name, build.selection.output⟩ ∧
      q.attempt = run.attempt.number ∧ q.receiver = cap.receiver ∧
      q.winner.key = row.2 ∧ handle event.winner = q.winner ∧
      NamedDelivery.SQLite.Registration.read sqlite db cfg.ledger lineage.identity scope cfg.resourceLimits
        run.scope.1 run.scope.2 run.triggerId run.attempt.invocation
        build.selection.name build.selection.output a = .ok (q.citation, q.evidence, registered) b ∧
      q.registration = some raw ∧ (registered == raw) = true ∧
      bindEntry q event = some (order, reference) ∧ order.checkReport event.first = .ok reference ∧
      q.workerPath = some root.path ∧
      build.outputPath = some root.path ∧ pub = ⟨cap.receiver, true, none⟩ ∧
      (Subscriber.Issued q event → Subscriber.DispatchRead q root.path) ∧
      ∀ registry, route.Paired registry order reference → Capture registry order reference root := by
  obtain ⟨q, r, _, _, _, raw, citation, evidence, a, b, registered, _, e, u, v, order,
    reference, _, _, root, _, selected, _, locked, _, _, winner, key, _, checkpoint,
    same, bound, first, live, pathEq, output, publication⟩ := seen.indexed installed
  rw [routed] at selected
  cases selected
  obtain rfl := stable e u v locked
  exact ⟨_, u, v, order, reference, root, a, b, registered, raw, locked, rfl, rfl, rfl,
    key, winner, checkpoint, rfl, same, bound, first, congrArg some pathEq.symm, output, publication,
    fun issued => issued.dispatch bound (congrArg some pathEq.symm),
    fun _ paired => paired.observed live⟩

/-- The receiving check verifies the whole table decoded from the issued
worker receipt. Equal output paths alone cannot establish this match. -/
theorem Capture.issued {q : NamedDelivery.Publication.Query} {event : Entry}
    (bound : bindEntry q event = some (order, reference))
    (captured : Capture registry order reference root) :
    root.path = event.winner.path ∧ (q.citation.path = none ∨ q.citation.path = some root.path) ∧
    ∃ held claim, decode event.winner.retained event.issued.request.source = .ok held ∧
      held.root = root ∧ order.check = .ok claim ∧ claim.root = root ∧
      ∃ (result : Confirmed claim), ∃ x y z,
        NamedReceipt.observe claim registry reference x = .ok result y ∧
        (∀ p : String, held.table[p]? = result.retained.observation.table[p]?) ∧
        VerifiedRead registry (Handoff.answer result).tag result.retained z := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, issued, _⟩ := bindEntry_iff.mp bound
  obtain ⟨_, _, _, _, _, _, _, _, _, _, original, held, _, _, _, _, _, _, cited, checked,
    decoded, _, _, path, rootEq, rows⟩ := Issue.attributed issued
  obtain ⟨_, valid, rfl, _, _, result, x, y, z, live, _, table, trace⟩ := captured
  rw [checked] at valid
  cases valid
  exact ⟨path, by rwa [path], held, original, decoded, rootEq, checked, rfl, result,
    x, y, z, live, fun p => (rows p).symm.trans (table p), trace⟩

/-- The indexed observation of one named output certifies its addressed
closure at the receiving query. The worker read must belong to the bound
entry. The admissible interpretations come from the caller, independently
of the dispatch and the successful observation. -/
theorem Capture.direct_singleton_iff {Fact : Type*}
    {q : NamedDelivery.Publication.Query} {event : Entry}
    (bound : bindEntry q event = some (order, reference))
    (issued : Subscriber.Issued q event) (picked : q.workerPath = some root.path)
    (captured : Capture registry order reference root) :
    Subscriber.DispatchRead q root.path ∧
    event.winner.derivation = q.citation.derivation ∧ event.winner.output = q.selection.output ∧
    order.receiver = q.receiver ∧ registry.directory.toString = event.issued.request.directory ∧
    ∃ held claim, decode event.winner.retained event.issued.request.source = .ok held ∧
      held.root = root ∧ order.check = .ok claim ∧ registry.destination = claim.destination ∧
      ∃ (result : Confirmed claim) (x y z : World),
        NamedReceipt.observe claim registry reference x = .ok result y ∧
        (∀ p : String, held.table[p]? = result.retained.observation.table[p]?) ∧
        VerifiedRead registry (Handoff.answer result).tag result.retained z ∧
        ∀ view, Interprets registry (Handoff.answer result).tag result.retained z view →
          ∀ (allowed : Demand Fact (Hydra.Realization.Interpretation String String
              PublicationEvidence.Artifact)) facts,
            (fun _ => root) ∈ JobPublication.directResults allowed (fun _ => none)
              q.citation.derivation [] {q.selection.output} view facts ↔
            ∃ i ∈ allowed facts, i.output q.citation.derivation q.selection.output = some root := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, assembled, _⟩ := bindEntry_iff.mp bound
  obtain ⟨_, _, _, _, _, _, _, routeEq, _, _, original, held, _, _, _, _, drv,
    output, _, valid, decoded, _, _, _, matchRoot, matchTable⟩ :=
    Issue.attributed assembled
  obtain ⟨claim, checked, pickedRoot, dest, dir, result, x, y, _, observed, roots, table, _⟩ :=
    captured
  rw [checked] at valid
  cases valid
  obtain ⟨_, _, tag, _, _, seen, tagEq⟩ := Handoff.observe_active observed
  obtain ⟨_, _, z, read⟩ := Handoff.active_capture seen
  rw [← tagEq] at read
  refine ⟨issued.dispatch bound picked, drv, output, by rw [routeEq], by rw [dir, routeEq],
    held, original, decoded, matchRoot.trans pickedRoot, checked, dest, result, x, y, z, observed,
    fun p => (matchTable p).symm.trans (table p), PublicationRefinement.Joint.retained_read read, ?_⟩
  intro view meaning allowed facts
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, verify, last, same⟩ := PublicationEvidence.capture_calls read
  obtain ⟨rows, trusted⟩ := meaning _ _ _ _ verify last
  have usable := result.retained.observation.usable
    (PublicationRefinement.Joint.verified_rows (receiver := view) same rows trusted)
  rw [roots] at usable
  have range : Set.range (fun _ : ↥({q.selection.output} : Set String) => root) =
      {x | x ∈ #[root]} := by ext; simp
  rw [JobPublication.mem_directResults_iff, range, ← AddressedClosure.usable_iff_exists_closed_subset,
    and_iff_left usable]
  simp [Hydra.Realization.Interpretation.resolveChain_nil]

end Hydra.Web.Jobsets.NamedPublication
