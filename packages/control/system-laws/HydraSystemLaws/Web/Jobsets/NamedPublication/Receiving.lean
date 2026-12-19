module

public import HydraSystemLaws.Web.Jobsets.NamedPublication.History
public import HydraSystemLaws.Delivery.NamedDelivery.Grpc
public import HydraSystemLaws.Delivery.NamedDelivery.Issue.Delivery
public import HydraSystemLaws.Delivery.NamedDelivery.Publication.Subscriber
public import HydraSystemLaws.Store.PublicationRefinement.Joint.Interval
import all HydraSystemLaws.Delivery.NamedDelivery.Publication
import all HydraSystemLaws.Delivery.NamedDelivery.Grpc
import all HydraSystemLaws.Store.PublicationRefinement.Joint.Retention
import all HydraWeb.Jobsets.NamedPublication
public import HydraFoundationProof.WP

/-! A timed public path uses the protected first confirmation and a fresh
receiving observation. A sender restart can use a different connection. -/

namespace Hydra.Web.Jobsets.NamedPublication

open Hydra.Controller Hydra.Completion Hydra.Store
open NamedDelivery NamedDelivery.Publication
open Hydra.Protocol.NamedDelivery
open NamedReceipt hiding observe
open PublicationRefinement.Joint (VerifiedRead Interprets)
open Hydra.WP Std.WP

/-- Connection parameters independent of the remaining time budget. -/
public structure Route where
  /-- Host of the configured receiving endpoint. -/
  host : String
  /-- Port of the receiving service. -/
  port : UInt16
  /-- Maximum encoded payload size in bytes. -/
  limit : Nat

/-- Unary client installed on the scheduled reader. -/
public def Route.call (route : Route) (remaining : Nat) : Call :=
  Grpc.client ⟨route.host, route.port, remaining⟩ route.limit

/-- Pair the local exchange with a handler at the provisioned receiver.
No confirmation or successful capture is assumed. -/
public def Route.Paired (route : Route) (registry : Retention.Registry)
    (order : Order) (reference : String) : Prop :=
  ∀ remaining nonce bytes,
    let q : Request := ⟨order, nonce, .observe reference⟩
    Grpc.Received ⟨route.host, route.port, remaining⟩ route.limit q bytes →
    ∃ transfer peer a b x y, Receiver.openCallWith order registry transfer a = .ok peer b ∧
      Grpc.handle route.limit peer (Grpc.encodeRequest q) x = .ok (bytes, .ok) y

/-- An active observation with exact metadata and its receiving query. -/
public def Capture (registry : Retention.Registry) (order : Order)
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
  obtain ⟨_, decoded, _, _, _, action⟩ := Grpc.client_decoded returned
  obtain ⟨_, peer, _, _, _, _, opened, ok⟩ := paired remaining nonce _ received
  obtain ⟨_, _, _, _, _, claim, _, _, _, checked, destination, directory, result,
    x, y, z, live, _, roots, rows, trace⟩ := Grpc.handle_observe opened decoded action ok accepted
  exact ⟨claim, checked, claim, checked, rfl, destination, directory, result,
    x, y, z, live, roots, rows, trace⟩

private theorem indexed {deadline : Nat} {request : Request} {reply : Reply}
    (read : indexedCall route.call deadline request s = .ok reply t) :
    ∃ remaining u, 0 < remaining ∧ route.call remaining request u = .ok reply t := by
  apply Triple.of_ok read
  unfold indexedCall
  set_option experimental.vcgen true in vcgen
  subst_vars
  exact ⟨_, _, Nat.sub_pos_of_lt (by assumption), by assumption⟩

/-- The live indexed call reached the paired receiver for this exact root. -/
public theorem Route.Paired.observed {deadline : Nat} (paired : route.Paired registry order reference)
    (run : NamedDelivery.Publication.observe order reference (indexedCall route.call deadline) s =
      .ok (.observed root) t) : Capture registry order reference root := by
  apply Triple.of_ok run
  unfold NamedDelivery.Publication.observe
  set_option experimental.vcgen true in vcgen
  · rename_i eq _; cases eq
  · rename_i sent ack hresp eq _
    cases eq
    cases hresp
    have prep : prepare order (some reference) = .ok session := by assumption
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
public theorem Capture.restart {budget : Nat} {publish : Publish}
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

private structure IndexedWitness (cap : Capability) (sqlite db : System.FilePath)
    (cfg : NamedQueue.Config) (lineage : LedgerLineage) (scope : String)
    (run : DurableReceipt) (row : RealizationHandoff.SelectedIntent × Key)
    (build : Hydra.Jobset.Build) (pub : Hydra.Jobset.Publication)
    (paths : AckPaths) (route : Route) where
  q : NamedDelivery.Publication.Query
  raw : Lean.Json
  a : World
  b : World
  registered : Lean.Json
  path : System.FilePath
  e : Entry
  u : World
  v : World
  order : Order
  reference : String
  root : PublicationEvidence.Artifact
  selected : paths[(run.scope.1, run.scope.2, toString run.attempt.invocation,
    build.selection.name, build.selection.output)]? = some path
  locked : ReadAck path e u v
  winner : handle e.winner = q.winner
  key : q.winner.key = row.2
  checkpoint : NamedDelivery.SQLite.Registration.read sqlite db cfg.ledger lineage.identity scope
    cfg.resourceLimits run.scope.1 run.scope.2 run.triggerId run.attempt.invocation
    build.selection.name build.selection.output a = .ok (q.citation, q.evidence, registered) b
  same : (registered == raw) = true
  bound : bindEntry q e = some (order, reference)
  first : order.checkReport e.first = .ok reference
  live : ∃ d t, NamedDelivery.Publication.observe order reference
    (indexedCall route.call d) v = .ok (.observed root) t
  output : build.outputPath = some root.path
  publication : pub = ⟨cap.receiver, true, none⟩
  selEq : q.selection = ⟨db.toString, run.scope.1, run.scope.2, run.triggerId,
    toString run.attempt.invocation, build.selection.name, build.selection.output⟩
  attEq : q.attempt = run.attempt.number
  recEq : q.receiver = cap.receiver
  regEq : q.registration = some raw
  wpathEq : ∃ p, q.workerPath = some p ∧ root.path = p

private theorem indexed_witness {gateway : NamedQueue.Gateway} {cap : Capability}
    {sqlite db : System.FilePath} {cfg : NamedQueue.Config} {lineage : LedgerLineage}
    {scope : String} {run : DurableReceipt} {grant : NamedQueue.EvaluationGrant}
    {row : RealizationHandoff.SelectedIntent × Key} {build : Hydra.Jobset.Build}
    {pub : Hydra.Jobset.Publication} {paths : AckPaths} {route : Route}
    (installed : cap.reader = indexedReader paths cap.deadlineMs route.call)
    (seen : Witness gateway (bind cap sqlite db cfg lineage scope) run grant row build pub) :
    Nonempty (IndexedWitness cap sqlite db cfg lineage scope run row build pub paths route) := by
  obtain ⟨q, r, _, _, _, raw, citation, evidence, a, b, registered, path, e, u, v, order,
    reference, d, _, root, _, selected, _, locked, _, _, winner, key, _, checkpoint,
    same, bound, first, live, pathEq, output, publication⟩ := seen.indexed installed
  exact ⟨⟨_, raw, a, b, registered, path, e, u, v, order, reference, root, selected, locked,
    winner, key, checkpoint, same, bound, first, ⟨d, _, live⟩, output,
    publication, rfl, rfl, rfl, rfl, ⟨r.evidence.outputPath, rfl, pathEq⟩⟩⟩

private structure AttributedWitness (q : NamedDelivery.Publication.Query) (event : Entry)
    (order : Order) (reference : String) where
  selection : q.selection = event.issued.request.selection
  history : q.citation.history = event.issued.request.history
  scope : q.citation.scope = event.issued.request.scope
  registration : (event.registration? == q.registration) = true
  first : order.checkReport event.first = .ok reference
  receiver : order.receiver = q.receiver
  directory : order.directory = event.issued.request.directory
  original : Claim
  held : Claim
  drv : event.winner.derivation = q.citation.derivation
  output : event.winner.output = q.selection.output
  cited : q.citation.path = none ∨ q.citation.path = some event.winner.path
  check : order.check = .ok original
  decode : decode event.winner.retained event.issued.request.source = .ok held
  source : original.reference = event.issued.request.source
  path_eq : original.root.path = event.winner.path
  root_eq : held.root = original.root
  rows : ∀ p : String, original.table[p]? = held.table[p]?

private theorem attributed_witness {q : NamedDelivery.Publication.Query} {event : Entry}
    {order : Order} {reference : String}
    (bound : bindEntry q event = some (order, reference)) :
    Nonempty (AttributedWitness q event order reference) := by
  obtain ⟨_, sel, _, hist, scp, _, _, _, _, reg, issued, _, fst⟩ := bindEntry_iff.mp bound
  obtain ⟨_, _, _, _, _, _, _, routeEq, _, _, original, held, _, _, _, _, drv,
    out, cited, checked, decoded, src, _, path, rootEq, rows⟩ := Issue.attributed issued
  exact ⟨⟨sel, hist, scp, reg, fst, by rw [routeEq], by rw [routeEq], original, held, drv, out,
    cited, checked, decoded, src, path, rootEq, rows⟩⟩

/-- The indexed path selects the protected issuance. Its winning dispatch
and worker selection follow from the original worker read. Pairing the
timed call supplies a verified receiving capture at the first reference. -/
public theorem Witness.at_capture {path : System.FilePath} {event : Entry}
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
  obtain ⟨w⟩ := indexed_witness installed seen
  have selected := w.selected
  rw [routed] at selected
  cases Option.some.inj selected
  obtain rfl := stable w.e w.u w.v w.locked
  obtain ⟨_, hwp, wpathEq⟩ := w.wpathEq
  obtain ⟨_, _, live⟩ := w.live
  exact ⟨w.q, w.u, w.v, w.order, w.reference, w.root, w.a, w.b, w.registered, w.raw, w.locked,
    w.selEq, w.attEq, w.recEq, w.key, w.winner, w.checkpoint, w.regEq, w.same, w.bound, w.first,
    by rw [hwp, wpathEq], w.output, w.publication,
    fun issued => issued.dispatch w.bound (by rw [hwp, wpathEq]),
    fun _ paired => paired.observed live⟩

/-- The receiving check verifies the whole table decoded from the issued
worker receipt. Equal output paths alone cannot establish this match. -/
public theorem Capture.issued {q : NamedDelivery.Publication.Query} {event : Entry}
    (bound : bindEntry q event = some (order, reference))
    (captured : Capture registry order reference root) :
    root.path = event.winner.path ∧ (q.citation.path = none ∨ q.citation.path = some root.path) ∧
    ∃ held claim, decode event.winner.retained event.issued.request.source = .ok held ∧
      held.root = root ∧ order.check = .ok claim ∧ claim.root = root ∧
      ∃ (result : Confirmed claim), ∃ x y z,
        NamedReceipt.observe claim registry reference x = .ok result y ∧
        (∀ p : String, held.table[p]? = result.retained.observation.table[p]?) ∧
        VerifiedRead registry (Handoff.answer result).tag result.retained z := by
  obtain ⟨attr⟩ := attributed_witness bound
  obtain ⟨_, valid, rfl, _, _, result, x, y, z, live, _, table, trace⟩ := captured
  rw [attr.check] at valid
  cases valid
  exact ⟨attr.path_eq, by rw [attr.path_eq]; exact attr.cited, attr.held, attr.original, attr.decode,
    attr.root_eq, attr.check, rfl, result, x, y, z, live,
    fun p => (attr.rows p).symm.trans (table p), trace⟩

/-- The indexed observation of one named output certifies its addressed
closure at the receiving query. The worker read must belong to the bound
entry. The admissible interpretations come from the caller, independently
of the dispatch and the successful observation. -/
public theorem Capture.direct_singleton_iff {Fact : Type*}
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
  obtain ⟨attr⟩ := attributed_witness bound
  obtain ⟨claim, checked, pickedRoot, dest, dir, result, x, y, _, observed, roots, table, _⟩ :=
    captured
  have eq := Except.ok.inj (attr.check.symm.trans checked)
  obtain ⟨_, _, tag, _, _, seen, tagEq⟩ := Handoff.observe_active observed
  obtain ⟨_, _, z, read⟩ := Handoff.active_capture seen
  rw [← tagEq] at read
  refine ⟨issued.dispatch bound picked, attr.drv, attr.output, attr.receiver,
    by rw [dir, attr.directory], attr.held, claim, attr.decode, (eq ▸ attr.root_eq).trans pickedRoot,
    checked, dest, result, x, y, z, observed,
    fun p => (eq ▸ attr.rows p).symm.trans (table p), PublicationRefinement.Joint.retained_read read, ?_⟩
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

open PublicationEvidence (Artifact)
open JobPublication (DestinationObservation)
open PublicationRefinement.Joint

private structure CapturedOutput (registry : Retention.Registry) (order : Order)
    (reference : String) (root : Artifact) (q : NamedDelivery.Publication.Query) (event : Entry) where
  claim : Claim
  result : Confirmed claim
  z : World
  dispatch : Subscriber.DispatchRead q root.path
  selection : event.issued.request.selection = q.selection
  drv : event.winner.derivation = q.citation.derivation
  output : event.winner.output = q.selection.output
  receiver : order.receiver = q.receiver
  directory : registry.directory.toString = event.issued.request.directory
  destination : registry.destination = "received:" ++ event.issued.request.source
  check : order.check = .ok claim
  roots : result.retained.observation.roots = #[root]
  observed : ∃ x y, NamedReceipt.observe claim registry reference x = .ok result y
  verified : VerifiedRead registry (Handoff.answer result).tag result.retained z

private theorem captured_output {q : NamedDelivery.Publication.Query} {event : Entry}
    (bound : bindEntry q event = some (order, reference))
    (issued : Subscriber.Issued q event) (picked : q.workerPath = some root.path)
    (captured : Capture registry order reference root) :
    Nonempty (CapturedOutput registry order reference root q event) := by
  obtain ⟨attr⟩ := attributed_witness bound
  obtain ⟨claim, checked, _, dest, directory, result, x, y, z, observed, roots, _, verified⟩ :=
    captured
  have eq := Except.ok.inj (attr.check.symm.trans checked)
  refine ⟨⟨claim, result, z, issued.dispatch bound picked, attr.selection.symm, attr.drv,
    attr.output, attr.receiver, by rw [directory, attr.directory], ?_, checked, roots,
    ⟨x, y, observed⟩, verified⟩⟩
  rw [dest, Claim.destination, ← eq, attr.source]

private theorem through_steps {receipt : PublicationEvidence.Receipt}
    {views : Nat → DestinationObservation Artifact String} {active : Nat → Set Artifact}
    {start last : Nat} (dates : start ≤ last)
    (protectedSteps : ∀ n, start ≤ n → n < last →
      Protected {x | x ∈ receipt.roots} (active n) (views n) (views (n + 1))) :
    ProtectedUntil receipt (views start) (views last) := by
  induction last, dates using Nat.le_induction with
  | base => exact .refl
  | succ n le ih =>
    exact (ih fun j hj lt => protectedSteps j hj (Nat.lt_succ_of_lt lt)).tail
      ⟨active n, protectedSteps n le (Nat.lt_succ_self n)⟩

/-- Each paired observation has its own first confirmation, source handle
and final query. The caller identifies the physical site and dates every
query on an exhaustive history. Protect each root at every subsequent
transition through the common observation. Acceptance is tested there. -/
public theorem Capture.shared_cut_iff {Fact Site : Type*}
    (allowed : Demand Fact (Hydra.Realization.Interpretation String String Artifact))
    (facts : Set Fact) (drv receiver history scope : String) (registration : Lean.Json)
    (selection : Issuance.Selection)
    (names : Set String) (answer : names → Artifact)
    (query : names → NamedDelivery.Publication.Query) (event : names → Entry)
    (orders : names → Order) (refs : names → String) (registries : names → Retention.Registry)
    (selected : ∀ i, (query i).selection = {selection with output := i.val} ∧
      (query i).citation.derivation = drv ∧ (query i).receiver = receiver ∧
      (query i).workerPath = some (answer i).path ∧
      (query i).citation.history = history ∧ (query i).citation.scope = scope ∧
      (query i).registration = some registration)
    (issued : ∀ i, Subscriber.Issued (query i) (event i))
    (bound : ∀ i, bindEntry (query i) (event i) = some (orders i, refs i))
    (captured : ∀ i, Capture (registries i) (orders i) (refs i) (answer i)) :
    ∃ (claim : names → Claim) (result : ∀ i, Confirmed (claim i)) (endQuery : names → World),
      (∀ i, Subscriber.DispatchRead (query i) (answer i).path ∧
        (event i).issued.request.selection = {selection with output := i.val} ∧
        (event i).issued.request.history = history ∧ (event i).issued.request.scope = scope ∧
        ((event i).registration? == some registration) = true ∧
        (orders i).checkReport (event i).first = .ok (refs i) ∧
        (event i).winner.derivation = drv ∧ (event i).winner.output = i.val ∧
        (orders i).receiver = receiver ∧
        (registries i).directory.toString = (event i).issued.request.directory ∧
        (registries i).destination = "received:" ++ (event i).issued.request.source ∧
        (orders i).check = .ok (claim i) ∧ (result i).retained.observation.roots = #[answer i] ∧
        (∃ x y, NamedReceipt.observe (claim i) (registries i) (refs i) x = .ok (result i) y) ∧
        VerifiedRead (registries i) (Handoff.answer (result i)).tag (result i).retained (endQuery i)) ∧
      ∀ (site : Site) (locate : names → Retention.Registry → World → Site × Nat)
          (views : Site → Nat → DestinationObservation Artifact String)
          (cut : names → Nat) (last : Nat) (active : Nat → Set Artifact),
        (∀ i, locate i (registries i) (endQuery i) = (site, cut i)) →
        (∀ i, Interprets (registries i) (Handoff.answer (result i)).tag (result i).retained
          (endQuery i) (Function.uncurry views (locate i (registries i) (endQuery i)))) →
        (∀ i, cut i ≤ last) →
        (∀ i n, cut i ≤ n → n < last →
          Protected {answer i} (active n) (views site n) (views site (n + 1))) →
        (answer ∈ JobPublication.directResults allowed (fun _ => none) drv [] names
            (views site last) facts ↔
          (∃ interpretation ∈ allowed facts, ∀ i, interpretation.output drv i.val = some (answer i)) ∧
          (⋃ i, required (result i).retained.observation) ⊆ (views site last).accepted) := by
  let w i := Classical.choice
    (captured_output (bound i) (issued i) (selected i).2.2.2.1 (captured i))
  refine ⟨fun i => (w i).claim, fun i => (w i).result, fun i => (w i).z, ?_, ?_⟩
  · intro i
    obtain ⟨job, derivation, receiverEq, _, hist, scopeLabel, launch⟩ := selected i
    obtain ⟨attr⟩ := attributed_witness (bound i)
    exact ⟨(w i).dispatch, (w i).selection.trans job, attr.history.symm.trans hist,
      attr.scope.symm.trans scopeLabel, by have h := attr.registration; rwa [launch] at h,
      attr.first, (w i).drv.trans derivation, by rw [(w i).output, job],
      (w i).receiver.trans receiverEq, (w i).directory, (w i).destination, (w i).check,
      (w i).roots, (w i).observed, (w i).verified⟩
  intro site locate views cut last active colocated observed dates steps
  apply protected_direct_iff allowed facts drv names answer
    (fun i => (w i).result.retained.observation)
  intro i
  have meaning := observed i
  rw [colocated i] at meaning
  refine ⟨(w i).roots, views site (cut i), (present_of_coherent ((w i).verified.coherent meaning)).1,
    through_steps (active := active) (dates i) ?_⟩
  intro n before after
  rw [(w i).roots]
  simpa using steps i n before after

end Hydra.Web.Jobsets.NamedPublication
