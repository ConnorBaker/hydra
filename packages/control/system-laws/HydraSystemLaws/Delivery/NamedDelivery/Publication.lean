module

import all Lean.Data.Json.Basic
import Std.Data.TreeMap.Raw.Lemmas
public import HydraDelivery.NamedDelivery.Publication
public import HydraDeliveryNix.NamedDelivery.Publication.Managed
public import HydraDeliveryNixLaws.NamedDelivery.Publication.Managed
public import HydraDeliveryFiles.NamedDelivery.Acknowledgement
public import HydraDeliveryFiles.NamedDelivery.Files
public import HydraDeliveryFiles.NamedDelivery.Publication.Subscriber
public import HydraDeliverySQLite.NamedDelivery.Worker
public import HydraSystemLaws.Delivery.NamedReceipt.Receiver
public import HydraDeliveryLaws.NamedDelivery.Confirmation
public import HydraDeliveryLaws.Protocol.NamedDelivery
public import HydraSystemLaws.Store.PublicationRefinement.Joint.Retention
public import HydraDeliverySession.Protocol.NamedDelivery
public import HydraAdmissionLaws.SharedSubscribers
public import HydraDeliverySQLiteLaws.NamedDelivery.Worker
public import HydraFoundationProof.WP
import all HydraEvaluationLaws.Execution.JobPublication
import HydraStoreLaws.AdmissibleRealization
import all HydraDeliveryFiles.NamedDelivery.Acknowledgement
import all HydraDeliveryFiles.NamedDelivery.Publication.Subscriber
import all HydraDeliveryNix.NamedDelivery.Publication.Managed
import all HydraDeliveryNix.Store.NamedReceipt.Receiver
import all HydraSystemLaws.Delivery.NamedReceipt.Receiver
import all HydraSystemLaws.Store.NamedReceipt.Guard
import all HydraDelivery.NamedDelivery.Publication
import all HydraDelivery.NamedDelivery

namespace Hydra.Controller.NamedDelivery.Publication
open Lean Store Protocol.NamedDelivery
open Hydra.WP Std.WP

variable {q : Query} {e : Entry} {order : Order} {reference : String}

/-- Identify the exact occurrence and dispatch checks, including both JSON comparisons. -/
public theorem bindEntry_iff :
    bindEntry q e = some (order, reference) ↔
      q.attempt = 0 ∧ q.selection = e.issued.request.selection ∧
      q.receiver = e.issued.request.receiver ∧
      q.citation.history = e.issued.request.history ∧ q.citation.scope = e.issued.request.scope ∧
      q.winner = handle e.winner ∧ q.workerPath.all (· == e.winner.path) = true ∧
      (e.issued.citation == q.citation) = true ∧ (e.issued.evidence == q.evidence) = true ∧
      (e.registration? == q.registration) = true ∧
      Issue.assemble q.selection.job q.selection.output q.citation e.winner
        ⟨q.receiver, e.issued.request.directory⟩ e.issued.request.source e.issued.order.receipt =
        .ok order ∧ (order == e.issued.order) = true ∧
      order.checkReport e.first = .ok reference := by
  have option {α : Type} (x : Except String α) (a : α) :
      x.toOption = some a ↔ x = .ok a := by cases x <;> simp [Except.toOption]
  simp [bindEntry, guard, Option.bind_eq_some_iff, and_assoc, option]

variable {s t : World} {call : Call} {root : PublicationEvidence.Artifact}
  {lookup : Query → IO (Option Entry)}

private theorem reader_apply :
    reader lookup call q s = match read lookup call q s with
      | .ok answer u => ⟨answer, u⟩
      | .error _ u => ⟨.unavailable, u⟩ := by
  cases h : read lookup call q s <;> (
    apply Triple.BaseIO_of
    unfold reader
    set_option experimental.vcgen true in vcgen <;> simp_all [Except.toOption])

/-- Failure to read the protected event is inconclusive. -/
public theorem lookup_error {err : IO.Error} (failed : lookup q s = .error err t) :
    reader lookup call q s = ⟨.unavailable, t⟩ := by
  rw [reader_apply, read, EIO.bind_of_error _ failed]

/-- An absent association returns immediately without a receiver request. -/
public theorem missing (absent : lookup q s = .ok none t) :
    reader lookup call q s = ⟨.missing, t⟩ := by
  rw [reader_apply, read, EIO.bind_of_ok _ absent]
  simp only [EIO.pure_eq]

/-- A mismatched association cannot start a receiver request. -/
public theorem conflict (found : lookup q s = .ok (some e) t) (invalid : bindEntry q e = none) :
    reader lookup call q s = ⟨.conflict, t⟩ := by
  rw [reader_apply, read, EIO.bind_of_ok _ found]
  simp only [invalid, EIO.pure_eq]

private theorem observation {u : World}
    (found : lookup q s = .ok (some e) u)
    (bound : bindEntry q e = some (order, reference)) :
    read lookup call q s = observe order reference call u := by
  unfold read
  simp only [EIO.bind_of_ok _ found, bound]

/-- Every reported artifact comes from a bound entry and a successful observation. -/
public theorem observed_iff :
    reader lookup call q s = ⟨.observed root, t⟩ ↔
      ∃ e u order reference, lookup q s = .ok (some e) u ∧
        bindEntry q e = some (order, reference) ∧
        observe order reference call u = .ok (.observed root) t := by
  rw [reader_apply]
  constructor
  · intro h
    cases ok : read lookup call q s <;> rw [ok] at h <;> cases h
    apply Triple.of_ok ok
    unfold read
    set_option experimental.vcgen true in vcgen
    all_goals grind
  · rintro ⟨e, u, order, reference, found, bound, done⟩
    rw [observation found bound, done]

/-- An inconclusive receiving call cannot authorize publication. -/
public theorem unavailable {u : World} {err : IO.Error}
    (found : lookup q s = .ok (some e) u) (bound : bindEntry q e = some (order, reference))
    (failed : observe order reference call u = .error err t) :
    reader lookup call q s = ⟨.unavailable, t⟩ := by
  rw [reader_apply, observation found bound, failed]

/-- Preserve an explicit refusal from the receiving call. -/
public theorem refused {u : World}
    (found : lookup q s = .ok (some e) u) (bound : bindEntry q e = some (order, reference))
    (denied : observe order reference call u = .ok .refused t) :
    reader lookup call q s = ⟨.refused, t⟩ := by
  rw [reader_apply, observation found bound, denied]

open NamedReceipt hiding observe

/-- Verified receiving capture of a checked claim at a pinned reference. -/
public abbrev ObservedCapture (claim : Claim) (registry : Retention.Registry)
    (reference : String) (root : PublicationEvidence.Artifact)
    (table : String → Option PublicationEvidence.Metadata) : Prop :=
  registry.destination = claim.destination ∧
  ∃ (x y : World) (result : Confirmed claim),
    NamedReceipt.observe claim registry reference x = .ok result y ∧
    result.retained.observation.roots = #[root] ∧
    (∀ p : String, table p = result.retained.observation.table[p]?) ∧
    ∃ z, PublicationRefinement.Joint.VerifiedRead registry (Handoff.answer result).tag result.retained z

/-- Invert a positive `observe` call to its underlying `.observe` RPC exchange. -/
public theorem observe_confirmed {order : Order} {reference : String}
    (run : observe order reference call s = .ok (.observed root) t) :
    ∃ claim nonce report u, order.check = .ok claim ∧ claim.root = root ∧
      ∃ echo, call ⟨order, nonce, .observe reference⟩ u = .ok ⟨echo, .confirmed report⟩ t := by
  apply Triple.of_ok run
  unfold observe
  set_option experimental.vcgen true in vcgen
  · contradiction
  · rename_i _ _ world hsend ack sent h1 h2
    cases h1; cases h2; rw [sent] at hsend
    obtain ⟨same, expected, checked, _⟩ := confirmed (by assumption) ack
    obtain ⟨_, nonce, ⟨echo, _⟩, u', routed, request, reply, _⟩ :=
      send_origin (call := call) (p := .observe) (exchange_iff.mpr hsend)
    rw [expected] at routed; rw [same] at request; subst_vars
    exact ⟨_, nonce, _, u', checked, rfl, echo, exchange_iff.mp request⟩

private theorem active {registry : Retention.Registry} {transfer : Transfer} {a b : World}
    (opened : Receiver.openCallWith order registry transfer a = .ok call b)
    (run : observe order reference call s = .ok (.observed root) t) :
    ∃ claim, order.check = .ok claim ∧ root = claim.root ∧
      registry.destination = claim.destination ∧ registry.directory.toString = order.directory ∧
      ∃ u v result, NamedReceipt.observe claim registry reference u = .ok result v ∧
        ∃ y, PublicationRefinement.Joint.VerifiedRead registry (Handoff.answer result).tag result.retained y := by
  obtain ⟨claim, nonce, report, u, checked, rootEq, echo, called⟩ := observe_confirmed run
  obtain ⟨_, _, _, claim', ok, dest, dir, x, y, result, held, _,
    _, _, tag, _, _, _, tagEq, _, z, captured⟩ :=
    Receiver.openCallWith_observe opened rfl called
  rw [checked] at ok; cases ok
  exact ⟨claim, checked, rootEq.symm, dest, dir, x, y, result, held, z,
    by rw [tagEq]; exact PublicationRefinement.Joint.retained_read captured⟩

/-- Issued worker receipt and verified receiving capture at the pinned reference. -/
public abbrev IssuedCapture (e : Entry) (order : Order) (registry : Retention.Registry)
    (reference : String) (root : PublicationEvidence.Artifact) : Prop :=
  ∃ held claim, decode e.winner.retained e.issued.request.source = .ok held ∧
    order.check = .ok claim ∧ held.root = root ∧ claim.root = root ∧
    registry.directory.toString = order.directory ∧
    ObservedCapture claim registry reference root (fun p => held.table[p]?)

/-- Under the protected issue event and the actual receiver callback, a
positive answer identifies the winning artifact, its exact held metadata,
and the receiving observation at the original reference. The two reads
need not be simultaneous. Physical identity, trust and later retention
remain deployment assumptions. -/
public theorem observed_read {registry : Retention.Registry} {transfer : Transfer} {a b u : World}
    (found : lookup q s = .ok (some e) u) (bound : bindEntry q e = some (order, reference))
    (opened : Receiver.openCallWith order registry transfer a = .ok call b)
    (ok : reader lookup call q s = ⟨.observed root, t⟩) :
    q.winner = handle e.winner ∧ order.checkReport e.first = .ok reference ∧
    root.path = e.winner.path ∧ (q.citation.path = none ∨ q.citation.path = some root.path) ∧
    IssuedCapture e order registry reference root := by
  obtain ⟨_, _, _, _, _, winner, _, _, _, _, issued, _, pin⟩ := bindEntry_iff.mp bound
  obtain ⟨_, _, _, _, _, _, _, _, _, _, original, held, _, _, _, _, _, _, cited, checked, decoded, _, _, path, rootEq, rows⟩ :=
    Issue.attributed issued
  rw [reader_apply, observation found bound] at ok
  cases h : observe order reference call u <;> rw [h] at ok <;> cases ok
  obtain ⟨claim, valid, rfl, dest, dir, x, y, result, read, verified⟩ := active opened h
  rw [checked] at valid; cases valid
  exact ⟨winner, pin, path, by rwa [path], held, original, decoded, checked, rootEq, rfl,
    dir, dest, x, y, result, read, result.roots, fun p => (rows p).symm.trans (result.metadata_eq p), verified⟩

/-- A different receiving handle cannot substitute for the original pin.
This requires the actual provisioned callback and excludes every successful
local read of that pin, even when the same bytes are available elsewhere. -/
public theorem no_observation {registry : Retention.Registry} {transfer : Transfer}
    {a b u : World} {claim : NamedReceipt.Claim}
    (found : lookup q s = .ok (some e) u) (bound : bindEntry q e = some (order, reference))
    (opened : Receiver.openCallWith order registry transfer a = .ok call b)
    (checked : order.check = .ok claim)
    (absent : ∀ x y result, NamedReceipt.observe claim registry reference x ≠ .ok result y) :
    reader lookup call q s ≠ ⟨.observed root, t⟩ := by
  intro ok; obtain ⟨_, _, _, _, _, _, _, valid, _, _, _, _, x, y, result, held, _⟩ := observed_read found bound opened ok
  rw [checked] at valid; cases valid; exact absent x y result held

/-- The caller read both protected documents under one shared ACK lock.
The saved worker and registration came from the event. The checked report
came from the ACK. This records calls, without assuming filesystem durability. -/
public def ReadAck (path : System.FilePath) (entry : Entry) (s t : World) : Prop :=
  ∃ h a b c d f g i j event ack reference,
    Command.checkPath path.toString s = .ok () a ∧ Command.regular (path.toString ++ ".lock") a = .ok true b ∧
    IO.FS.Handle.mk (path.toString ++ ".lock") .read b = .ok h c ∧ h.tryLock false c = .ok true d ∧
    Command.regular (path.toString ++ ".publication") d = .ok true f ∧ Command.regular path f = .ok true g ∧
    Command.readExact (α := Issuance.Stored) (path.toString ++ ".publication") g = .ok event i ∧
    Command.readExact (α := Command.Record) path i = .ok ack j ∧
    event.toRecord = entry.issued ∧ event.winner? = some entry.winner ∧
    event.registration? = entry.registration? ∧ entry.registration?.isSome ∧
    (event.order == ack.order) = true ∧ ack.report = some entry.first ∧
    event.order.checkReport entry.first = .ok reference ∧ h.unlock j = .ok () t

/-- A successful load joins the original occurrence and first report on
their checked order. Protection against replacement remains external. -/
public theorem loadAck_read {path : System.FilePath} (ok : loadAck path s = .ok (some e) t) : ReadAck path e s t := by
  apply Triple.of_ok ok; unfold loadAck readPair Command.validateEvent
  set_option experimental.vcgen true in vcgen
  all_goals try contradiction
  simp_all +zetaDelta [Bool.and_eq_true, Command.publicationPath]; subst e
  exact ⟨‹IO.FS.Handle›, _, _, _, _, _, _, _, _, ‹Issuance.Stored›, ‹Command.Record›, _,
    ‹Command.checkPath _ _ = _›, ‹Command.regular { toString := path.toString ++ ".lock" } _ = _›,
    ‹IO.FS.Handle.mk _ _ _ = _›, ‹IO.FS.Handle.tryLock _ _ _ = _›,
    ‹Command.regular { toString := path.toString ++ ".publication" } _ = _›,
    ‹Command.regular path _ = _›, ‹Command.readExact { toString := path.toString ++ ".publication" } _ = _›,
    ‹Command.readExact path _ = _›, rfl, ‹_ = some _›, rfl, ‹Option.isSome _ = true›,
    ‹((_ == _) = true ∧ _) ∧ _›.1.1, ‹_ = some _›, ‹Order.checkReport _ _ = _›, ‹IO.FS.Handle.unlock _ _ = _›⟩

end Hydra.Controller.NamedDelivery.Publication

namespace Hydra.Controller.NamedDelivery.Publication.Managed

open Lean Store Agent Hydra.WP

/-- Supply the authenticated registration, enrolled selection and successful
terminal receipt. The reader premises identify the protected issuance
entry and actual receiver for that order. An observation accepted at the
terminal NAR preserves the invocation, selected output, full dispatch,
launch and citation, first reference and complete receiving table. -/
public theorem received {origin project jobset trigger receiver route registration item}
    {h : Control.DispatchHandle} {receipt : NativeResult.Receipt h .named}
    {q : Query} {e : Entry} {order : Order} {reference : String}
    {lookup : Query → IO (Option Entry)} {call : Call}
    {registry : Retention.Registry} {transfer : NamedReceipt.Transfer} {a b s u t : World}
    (projected : query origin project jobset trigger receiver route registration item receipt = .ok q)
    (found : lookup q s = .ok (some e) u) (bound : bindEntry q e = some (order, reference))
    (opened : NamedReceipt.Receiver.openCallWith order registry transfer a = .ok call b)
    (ok : reader lookup call q s = ⟨.observed receipt.result.artifact, t⟩) :
    item.origin.attempt.number = 0 ∧
    e.issued.request.selection = ⟨"/managed/" ++ origin, project, jobset, trigger,
      toString item.origin.attempt.invocation, item.origin.name, item.origin.selection⟩ ∧
    e.issued.request.receiver = receiver ∧ e.issued.request.history = route.history ∧
    e.issued.request.scope = route.scope ∧ handle e.winner = h ∧
    (e.registration? == some registration) = true ∧
    ∃ evidence, String.fromUTF8? item.evidence = some evidence ∧
      (e.issued.evidence == toJson (item.ordinal, evidence)) = true ∧
      (order == e.issued.order) = true ∧ order.checkReport e.first = .ok reference ∧
      permits receipt.result.artifact order ∧
      IssuedCapture e order registry reference receipt.result.artifact := by
  obtain ⟨zero, selection, target, history, scope, winner, _, _, same, launch, _, issued, pinned⟩ :=
    bindEntry_iff.mp bound
  obtain ⟨_, _, _, _, held, claim, decoded, checked, worker, root, dir, active⟩ :=
    observed_read found bound opened ok
  unfold query at projected; dsimp only at projected
  split at projected
  case isFalse => contradiction
  split at projected
  case h_2 => contradiction
  rename_i evidence text
  cases descriptor : LaunchDescriptor.NamedCapacity.interpret h.dispatch.descriptor with
  | error => rw [descriptor] at projected; cases projected
  | ok pair =>
    rw [descriptor] at projected; cases projected
    exact ⟨zero, selection.symm, target.symm, history.symm, scope.symm, winner.symm,
      launch, evidence, text, same, issued, pinned, permits_iff.mpr ⟨_, checked, root⟩,
      held, claim, decoded, checked, worker, root, dir, active⟩

end Hydra.Controller.NamedDelivery.Publication.Managed

namespace Hydra.Controller.NamedDelivery.Publication.Subscriber

open Hydra.Completion Hydra.Store Hydra.Store.PublicationRefinement Hydra.WP

variable {target : Target} {event : Entry} {order : Order} {receipt : Receipt}
  {s t : World} {call : Call}

public theorem bind_iff :
    target.bind event = some order ↔
      bindEntry target.query event = some (order, target.reference) ∧
      target.query.registration.isSome ∧ target.query.workerPath = some target.root.path ∧
      order.source = target.source ∧ order.directory = target.directory := by
  simp [Target.bind, guard, Option.bind_eq_some_iff, Prod.exists, and_assoc]

/-- A checked receipt records one actual pinned receiving call. -/
public theorem captured (ok : capture target event call s = .ok (some receipt) t) :
    ∃ order, target.bind event = some order ∧
      observe order target.reference call s = .ok (.observed target.root) t ∧
      receipt.event = event ∧ receipt.root = target.root ∧ receipt.scope = target.scope ∧
      receipt.key = target.key ∧ receipt.occurrence = target.occurrence := by
  apply Triple.of_ok ok
  unfold capture
  set_option experimental.vcgen true in vcgen
  · rename_i hrec _
    subst_vars
    cases Option.some.inj hrec
    exact ⟨_, ‹target.bind event = some _›, ‹observe _ target.reference call s = .ok _ _›,
      rfl, rfl, rfl, rfl, rfl⟩
  all_goals exact absurd ‹none = some receipt› (by simp)

public theorem delivered_iff {resolve : SharedSubscribers.Scope → Key → String → Option Target}
    {scope : SharedSubscribers.Scope} {principal agent occurrence : String} {key : Key} :
    delivered resolve agent scope principal key occurrence receipt ↔
      ∃ expected order, resolve scope key occurrence = some expected ∧
        agent = principal ∧ receipt.scope = scope ∧ receipt.key = key ∧
        receipt.occurrence = occurrence ∧ expected.scope = scope ∧ expected.key = key ∧
        expected.occurrence = occurrence ∧ receipt.root = expected.root ∧
        expected.bind receipt.event = some order := by
  unfold delivered
  cases h : resolve scope key occurrence <;>
    simp [Option.isSome_iff_exists, and_assoc, exists_and_left]

/-- A replay against a different selected trigger, winning assignment or
subscriber cannot re-use a prior receipt, even with an identical ACK. -/
public theorem paid_binding {resolve : SharedSubscribers.Scope → Key → String → Option Target}
    {scope : SharedSubscribers.Scope} {principal agent occurrence : String} {key : Key}
    (known : resolve scope key occurrence = some target)
    (ok : delivered resolve agent scope principal key occurrence receipt) :
    receipt.scope = scope ∧ receipt.key = key ∧ receipt.occurrence = occurrence ∧
    target.query.selection = receipt.event.issued.request.selection ∧
    target.query.winner = handle receipt.event.winner ∧
    target.query.receiver = receipt.event.issued.request.receiver ∧
    target.query.attempt = 0 ∧ receipt.root = target.root ∧
    (receipt.event.issued.evidence == target.query.evidence) = true ∧
    (receipt.event.registration? == target.query.registration) = true ∧
    ∃ order : Order, order.checkReport receipt.event.first = .ok target.reference ∧
      order.source = target.source ∧ order.directory = target.directory := by
  obtain ⟨other, order, same, _, group, subscriber, token, _, _, _, root, held⟩ := delivered_iff.mp ok
  cases Option.some.inj (known.symm.trans same)
  obtain ⟨bound, _, _, source, directory⟩ := bind_iff.mp held
  obtain ⟨initial, selection, receiver, _, _, winner, _, _, evidence, registration, _, _, pinned⟩ := bindEntry_iff.mp bound
  exact ⟨group, subscriber, token, selection, winner, receiver, initial, root, evidence, registration,
    order, pinned, source, directory⟩

private theorem recover_captured {path : System.FilePath} (ok : recover target path call s = .ok (some receipt) t) :
    ∃ u order, ReadAck path receipt.event s u ∧ target.bind receipt.event = some order ∧
      observe order target.reference call u = .ok (.observed target.root) t ∧
      receipt.root = target.root ∧ receipt.scope = target.scope ∧
      receipt.key = target.key ∧ receipt.occurrence = target.occurrence := by
  unfold recover at ok
  obtain ⟨_ | e, u, found, rest⟩ := EIO.bind_ok ok
  · cases (EIO.pure_ok rest).1
  obtain ⟨order, bound, live, eventEq, rootEq, scopeEq, keyEq, occEq⟩ := captured rest
  subst e; exact ⟨u, order, loadAck_read found, bound, live, rootEq, scopeEq, keyEq, occEq⟩

/-- A receipt that passed the subscriber command gate can be retried only
against the recovered occurrence, receiver and successful assignment. -/
public theorem payment_after_recovery {Credential : Type}
    {policy : SharedSubscribers.Policy Credential Receipt} {credential : Credential}
    {resolve : SharedSubscribers.Scope → Key → String → Option Target}
    {scope : SharedSubscribers.Scope} {principal agent occurrence : String} {key : Key}
    {path : System.FilePath} {expected : Target}
    (checked : policy.delivered = delivered resolve agent)
    (ok : recover target path call s = .ok (some receipt) t) (known : resolve scope key occurrence = some expected)
    (paid : SharedSubscribers.authorize policy scope ⟨scope, credential, .acknowledge key occurrence receipt⟩ = some principal) :
    principal = agent ∧ target.scope = scope ∧ target.key = key ∧
    target.occurrence = occurrence ∧ target.root = expected.root ∧
    target.query.selection = expected.query.selection ∧ target.query.receiver = expected.query.receiver ∧
    target.query.winner = expected.query.winner ∧ target.query.attempt = expected.query.attempt := by
  obtain ⟨_, _, _, accepted⟩ := (SharedSubscribers.acknowledge_iff ..).mp paid
  rw [checked] at accepted
  obtain ⟨_, _, _, agentEq, _⟩ := delivered_iff.mp accepted
  obtain ⟨group, subscriber, token, selection, winner, receiver, attempt, root, _⟩ := paid_binding known accepted
  obtain ⟨_, _, _, bound, _, rootEq, groupEq, subscriberEq, tokenEq⟩ := recover_captured ok
  obtain ⟨initial, chosen, dest, _, _, grant, _⟩ := bindEntry_iff.mp (bind_iff.mp bound).1
  exact ⟨agentEq.symm, groupEq.symm.trans group, subscriberEq.symm.trans subscriber, tokenEq.symm.trans token,
    rootEq.symm.trans root, chosen.trans selection.symm, dest.trans receiver.symm,
    grant.trans winner.symm, initial.trans attempt.symm⟩

open NamedReceipt hiding observe

/-- The observation point is the receiver's verified capture. A retry,
display read or payment can return later. -/
public def CapturedAt (target : Target) (registry : Retention.Registry) (claim : Claim) (result : Confirmed claim) : Prop :=
  claim.root = target.root ∧ registry.destination = claim.destination ∧ registry.directory.toString = target.directory ∧
    ∃ u v z, NamedReceipt.observe claim registry target.reference u = .ok result v ∧
      Joint.VerifiedRead registry (Handoff.answer result).tag result.retained z

/-- Recover the exact first confirmation together with the live, pinned
observation. A partial push without either document or a failed challenge
cannot produce this evidence. -/
public theorem recovered {path : System.FilePath} {registry : Retention.Registry} {transfer : Transfer}
    (ok : recover target path call s = .ok (some receipt) t)
    (opened : ∀ order, target.bind receipt.event = some order → ∃ a b, Receiver.openCallWith order registry transfer a = .ok call b) :
    ∃ u order, ReadAck path receipt.event s u ∧ target.bind receipt.event = some order ∧
      observe order target.reference call u = .ok (.observed target.root) t ∧
      ∃ claim result, order.check = .ok claim ∧ CapturedAt target registry claim result := by
  obtain ⟨u, order, ack, bound, live, _⟩ := recover_captured ok
  obtain ⟨_, _, provision⟩ := opened order bound
  obtain ⟨claim, checked, root, dest, dir, x, y, result, read, verified⟩ := active provision live
  exact ⟨u, order, ack, bound, live, claim, result, checked, root.symm, dest,
    dir.trans (bind_iff.mp bound).2.2.2.2, x, y, _, read, verified.choose_spec⟩

/-- The protected issuance names the actual worker read at the selected
successful grant. This association is supplied by the issuance authority. -/
public def Issued (q : Query) (e : Entry) : Prop :=
  ∃ (id : NamedRealizationConsumer.Identity) (ledger : NamedRealizationConsumer.Ledger id),
      ∃ sqlite database boundary registry a b,
    id.history = q.citation.history ∧ id.scope = q.citation.scope ∧
    SQLite.Worker.read sqlite database q.winner.dispatch.claimant ledger boundary registry
      q.winner.key e.issued.request.source a = .ok e.winner b

/-- The two actual worker reads at the successful assignment for a
bound publication query. Subscriber state is irrelevant here. -/
public abbrev DispatchRead (q : Query) (path : String) : Prop :=
  ∃ (id : NamedRealizationConsumer.Identity) (ledger : NamedRealizationConsumer.Ledger id),
        ∃ sqlite database boundary registry lineage identity built a b c,
      id.history = q.citation.history ∧ id.scope = q.citation.scope ∧
      ledger.store.authority.lineage = some lineage ∧
      ResourceReservedSQLite.successfulDispatch sqlite database lineage id.scope
        q.winner.key a = .ok (some q.winner.dispatch) b ∧
      NamedRetention.selection ledger boundary registry
        ⟨q.winner.key, q.winner.dispatch.operation,
          ⟨q.winner.dispatch.claimant, none, q.winner.dispatch.descriptor⟩⟩ b =
        .ok (identity, q.winner.dispatch.assignment, built) c ∧
      built.outputPath = path ∧ built.outputName = q.selection.output

/-- Reconstruct the dispatch from the stored worker read and the exact
entry comparison shared by the gateway and subscriber. -/
public theorem Issued.dispatch {q : Query} {reference path : String}
    (issued : Issued q event) (matched : bindEntry q event = some (order, reference))
    (pickedPath : q.workerPath = some path) : DispatchRead q path := by
  obtain ⟨_, _, _, _, _, _, _, _, history, scope, read⟩ := issued
  obtain ⟨_, dispatch, _, built, _, _, _, _, _, _, _, pin, _, success, checked, _, _, _,
    claimant, winner, _⟩ := SQLite.Worker.read_winner read
  obtain ⟨_, _, _, _, _, win, wp, _, _, _, assembled, _⟩ := bindEntry_iff.mp matched
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, out, _⟩ := Issue.attributed assembled
  have eq : q.winner.dispatch = dispatch := by
    rw [win, winner]; cases dispatch; simp only [handle, ← claimant]
  rw [pickedPath, winner] at wp; rw [winner] at out; rw [← eq] at checked success
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, history, scope, pin, success, checked,
    (eq_of_beq wp).symm, out⟩

/-- Link the identity saved under the ACK lock to the successful dispatch,
the exact assignment supplied by the execution boundary and its output. -/
public theorem issued_dispatch (bound : target.bind event = some order)
    (issued : Issued target.query event) : DispatchRead target.query target.root.path := by
  obtain ⟨matched, _, path, _⟩ := bind_iff.mp bound
  exact issued.dispatch matched path

open PublicationEvidence

/-- A successful read alone does not establish simultaneous availability.
For each selected name supply the authenticated association with its exact
output, the protected event and the receiving observation. The same worker
and receiver views must account for every participating table. -/
public theorem published {Fact Id InputKey Provenance Job Diagnostic : Type*}
    {request : Capabilities.Request String String} {transcript : Realization.ChainObservation}
    {origin : PublicationEvidence.Receipt} (selected : Selected request transcript origin)
    (history : Evaluation.MembershipHistory UInt64 Id InputKey Provenance (List String) Job Diagnostic)
    {invocation : UInt64} {name : List String} {source : Evaluation.InputObservation Id InputKey Provenance} {job : Job}
    (member : history.lookup invocation name = some (source, job)) (root : Job → String) (requested : request.root = root job)
    (allowed : Evaluation.InputObservation Id InputKey Provenance → Job → Demand Fact (Hydra.Realization.Interpretation String String Artifact))
    (facts : Set Fact) (admitted : (exactView transcript.observed origin.table).outputs ∈ allowed source job facts)
    (classify : Artifact → Option String)
    (classified : ∀ artifact drv, (exactView transcript.observed origin.table).asDerivation artifact = some drv → classify artifact = some drv)
    {worker receiver : JobPublication.DestinationObservation Artifact String}
    (initial : Coherent origin.table worker.references worker.resolve worker.accepted) (targets : request.names → Target)
    (registrations project jobset trigger destination : String)
    (selectedName : ∀ i, (targets i).query.selection = ⟨registrations, project, jobset, trigger, toString invocation, name, i.val⟩ ∧
      (targets i).query.citation.derivation = selected.result.terminal ∧ (targets i).root = selected.result.output i ∧
      (targets i).query.receiver = destination)
    (deliveredAll : ∀ i, ∃ path call receipt s t registry transfer,
      recover (targets i) path call s = .ok (some receipt) t ∧ Issued (targets i).query receipt.event ∧
      (∀ order, (targets i).bind receipt.event = some order → ∃ a b, Receiver.openCallWith order registry transfer a = .ok call b) ∧
      ∀ claim result, CapturedAt (targets i) registry claim result →
        Coherent claim.table worker.references worker.resolve worker.accepted ∧
        Coherent result.retained.observation.table receiver.references receiver.resolve receiver.accepted) :
    (source, selected.result.output) ∈ JobPublication.citedResults history invocation name
      (fun source job => JobPublication.directResults (allowed source job) classify (root job) request.chain request.names receiver) facts ∧
    ∀ i, ∃ (event : Entry) (order : Order),
      Issued (targets i).query event ∧ (targets i).bind event = some order ∧
      event.issued.request.selection = ⟨registrations, project, jobset, trigger, toString invocation, name, i.val⟩ ∧
      event.winner.derivation = selected.result.terminal ∧ handle event.winner = (targets i).query.winner ∧
      event.issued.request.receiver = destination := by
  constructor
  · obtain ⟨cited, lookup, answer⟩ := selected.cited_realization history member root requested allowed facts admitted classify classified
    refine ⟨cited, lookup, answer, (selected.named_transfer initial fun i => ?_).exact.1⟩
    obtain ⟨_, _, _, _, _, _, _, ok, _, opened, coherent⟩ := deliveredAll i
    obtain ⟨_, _, _, _, _, claim, result, _, live⟩ := recovered ok opened
    exact ⟨claim, result, congrArg Artifact.path (live.1.trans (selectedName i).2.2.1), coherent claim result live⟩
  · intro i
    obtain ⟨_, _, _, _, _, _, _, ok, issued, opened, _⟩ := deliveredAll i
    obtain ⟨_, _, _, bound, _⟩ := recovered ok opened
    obtain ⟨_, sel, rec, _, _, win, _, _, _, _, assembled, _⟩ := bindEntry_iff.mp (bind_iff.mp bound).1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, drv, _⟩ := Issue.attributed assembled
    obtain ⟨registered, terminal, _, receiver⟩ := selectedName i
    exact ⟨_, _, issued, bound, sel.symm.trans registered, drv.trans terminal, win.symm, rec.symm.trans receiver⟩

end Hydra.Controller.NamedDelivery.Publication.Subscriber

namespace Hydra.Store.NamedReceipt.Receiver

open Lean Retention Controller.NamedDelivery PublicationRefinement.Joint Hydra.WP

variable {row : FamilyRow} {item : Publication.Entry × FamilyMember} {s t : World}

/-- Under the sender lock the protected issuance and first ACK agree.
The local receiver separately recorded a checked confirmation of this
order with that exact reference. The deployment supplies the original
worker read and keeps both files stable through family retention. -/
public def ScheduledMember (row : FamilyRow) (item : Publication.Entry × FamilyMember) : Prop :=
  ∃ a b order reference claim,
    Publication.ReadAck row.ack item.1 a b ∧ Publication.bindEntry row.query item.1 = some (order, reference) ∧
    row.original?.all (fun e => toJson e == toJson (Issuance.Stored.mk item.1.issued (some item.1.winner) item.1.registration?)) = true ∧
    (order == row.authorized) = true ∧ order.check = .ok claim ∧ ReadMarker order claim row.registry (some reference) ∧
    row.registry.directory.toString = order.directory ∧ row.registry.destination = claim.destination ∧
    item.2.registry = row.registry ∧ item.2.root = claim.root ∧ item.2.handle.key = claim.key ∧
    item.2.handle.reference = reference.toUTF8 ∧ row.query.workerPath = some item.2.root.path ∧
    (Publication.Subscriber.Issued row.query item.1 → Publication.Subscriber.DispatchRead row.query item.2.root.path)

private theorem scheduled_member (ok : readRow row s = .ok item t) : ScheduledMember row item := by
  apply Triple.of_ok ok; unfold readRow
  set_option experimental.vcgen true in vcgen
  rename_i loaded _ hEvent _ _ hBound hChk hRef valid _ locked hSaved hItem _
  subst hEvent hSaved; rw [← hItem]
  obtain ⟨_, _, _, _, prior, returned⟩ := withOrder_action locked
  obtain ⟨hKnown, _⟩ := EIO.pure_ok returned; rw [hKnown] at prior
  obtain ⟨issuer, original, wp, dir, dest, key, exactRef⟩ := valid
  exact ⟨s, _, _, _, _, Publication.loadAck_read loaded, hBound, issuer, original, hChk,
    prior, dir, dest, rfl, rfl, key, exactRef, wp, fun iss => iss.dispatch hBound wp⟩

private theorem scheduled_rows {rows : List FamilyRow} {result : List (Publication.Entry × FamilyMember)}
    (ok : readRows rows s = .ok result t) : List.Forall₂ ScheduledMember rows result := by
  induction rows generalizing result s with
  | nil => rw [readRows] at ok; obtain ⟨rfl, rfl⟩ := EIO.pure_ok ok; exact .nil
  | cons row rows ih =>
    rw [readRows] at ok
    obtain ⟨_, _, checked, ok⟩ := EIO.bind_ok ok; obtain ⟨_, _, tail, done⟩ := EIO.bind_ok ok
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok done; exact .cons (scheduled_member checked) (ih tail)

/-- A successful scheduled retention checks the caller's exact selection
and both protected histories before the family lock. Its durable evidence
contains the ordered publication entries, even when two occurrences
export the same orders. -/
public theorem retainScheduled_read {registry : Registry} {key tag : String}
    {family : FamilySelection} {rows : List FamilyRow} {pin : Retained} {source : FamilySource}
    (ok : retainScheduled registry key family rows tag s = .ok (some (pin, source)) t) :
    (family.registration == .null) = false ∧ registry.destination = family.receiver ∧
    rows.map (·.query.selection.output) = family.first.output :: family.remaining ∧
    (family.first.output :: family.remaining).Nodup ∧ (∀ r ∈ rows, family.matchesRow r = true) ∧
    ∃ checked u, List.Forall₂ ScheduledMember rows checked ∧
      let members := (checked.map Prod.snd).toArray
      let evidence := some (toJson (checked.map Prod.fst)).compress
      registry.retainFamily key members tag evidence u = .ok (some (pin, source)) t ∧
      pin.observation.roots = members.map (·.root) ∧
      FamilyCheck registry key members tag evidence pin source ∧ ∃ b, VerifiedRead registry tag pin b := by
  unfold retainScheduled at ok; dsimp only at ok; split at ok
  case isFalse => cases (EIO.pure_ok ok).1
  rename_i valid; obtain ⟨_, _, _, rest⟩ := EIO.bind_ok ok
  obtain ⟨checked, u, read, retained⟩ := EIO.bind_ok rest
  obtain ⟨_, _, _, _, _, roots, proof⟩ := retainFamily_read retained
  obtain ⟨nonempty, site, order, unique, allRows⟩ := valid
  exact ⟨nonempty, site, order, unique, List.all_eq_true.mp allRows, checked, u, scheduled_rows read, retained, roots, proof⟩

open PublicationEvidence JobPublication in
/-- Pin the observation to an independently authorized output order and
the exact artifacts returned at capture. With provenance for each original
worker read, recover its dispatch. At the interpreted receiving view the
remaining publication test is one interpretation covering all outputs. -/
public theorem retainScheduled_direct {registry : Registry} {key tag : String}
    {family : FamilySelection} {rows : List FamilyRow} {pin : Retained} {source : FamilySource}
    (ok : retainScheduled registry key family rows tag s = .ok (some (pin, source)) t)
    (authorized : ∀ row ∈ rows, ∀ event a b, Publication.ReadAck row.ack event a b → Publication.Subscriber.Issued row.query event)
    {Fact : Type*} (allowed : Demand Fact (Hydra.Realization.Interpretation String String Artifact))
    (facts : Set Fact) (names : Set String) (answer : names → Artifact) (order : Array names) (covered : ∀ i, i ∈ order)
    (selected : (order.map Subtype.val).toList = family.first.output :: family.remaining)
    (aligned : pin.observation.roots = order.map answer) :
    rows.map (·.query.selection.output) = (order.map Subtype.val).toList ∧
    (∀ row ∈ rows, ∃ path, row.query.workerPath = some path ∧ Publication.Subscriber.DispatchRead row.query path) ∧
    ∃ b, VerifiedRead registry tag pin b ∧
      ∀ receiver, Interprets registry tag pin b receiver →
        (answer ∈ directResults allowed (fun _ => none) family.derivation [] names receiver facts ↔
          ∃ interpretation ∈ allowed facts, ∀ i, interpretation.output family.derivation i.val = some (answer i)) := by
  obtain ⟨_, _, namesEq, _, _, checked, _, related, actual, roots, _⟩ := retainScheduled_read ok
  refine ⟨namesEq.trans selected.symm, fun row member => ?_,
    retainFamily_direct actual allowed facts family.derivation names answer order covered (roots.symm.trans aligned)⟩
  have found : ∃ item, ScheduledMember row item := by
    clear * - member related
    induction related with
    | nil => cases member
    | cons head _ ih => rcases List.mem_cons.mp member with rfl | tail; exact ⟨_, head⟩; exact ih tail
  obtain ⟨item, a, b, _, _, _, loaded, _, _, _, _, _, _, _, _, _, _, _, wp, dispatch⟩ := found
  exact ⟨_, wp, dispatch (authorized row member _ _ _ loaded)⟩

private theorem provisioned {registry : Registry} {inputs : List FamilyInput} {rows : List FamilyRow} {acc : List FamilyRow}
    (ok : List.mapM.loop (provision registry) inputs acc s = .ok rows t) :
    ∃ tail, rows = acc.reverse ++ tail ∧
    List.Forall₂ (fun input row => row.original? = some input.issued ∧
      row.ack.toString = input.ack ∧ row.authorized = input.issued.order) inputs tail := by
  induction inputs generalizing acc s with
  | nil => rw [List.mapM.loop] at ok; obtain ⟨rfl, rfl⟩ := EIO.pure_ok ok; exact ⟨[], by simp, .nil⟩
  | cons input inputs ih =>
    rw [List.mapM.loop] at ok
    obtain ⟨_, _, head, ok⟩ := EIO.bind_ok ok; obtain ⟨tail, eq, covered⟩ := ih ok
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at eq
    refine ⟨_, eq, .cons ?_ covered⟩
    apply Triple.of_ok head; unfold provision; set_option experimental.vcgen true in vcgen <;> (subst_vars; rfl)

/-- Locked policy, opened local receiver, and provisioned row binding for `runFamily`. -/
public abbrev FamilyLoaded (nix file : System.FilePath) (client : Nix.Client) (key : String)
    (policy : FamilyPolicy) (a b : World) (registry : Registry) (release : ReleaseAuthority)
    (u v : World) (rows : List FamilyRow) : Prop :=
  readFamilyPolicy file a = .ok policy b ∧ policy.key = key ∧
  openLocal nix client policy.directory policy.receiver "/nix/store" u = .ok (registry, release) v ∧
  List.Forall₂ (fun input row => row.original? = some input.issued ∧
    row.ack.toString = input.ack ∧ row.authorized = input.issued.order) (policy.first :: policy.remaining) rows

/-- A positive local command used the locked policy at the challenged key.
Each checked row has its independently provisioned original event, order
and ACK path. The output encodes the retained receipt from this invocation. -/
public theorem runFamily_read {nix file : System.FilePath} {client : Nix.Client} {key : String} {report : Json}
    (ok : runFamily nix client file key s = .ok report t) :
    ∃ policy a b registry release u v rows tag x y pin source,
      FamilyLoaded nix file client key policy a b registry release u v rows ∧
      retainScheduled registry key policy.selection rows tag x = .ok (some (pin, source)) y ∧
      familyReport pin source = .ok report ∧ ∃ cut, VerifiedRead registry tag pin cut := by
  rw [runFamily] at ok
  obtain ⟨_, _, _, ok⟩ := EIO.bind_ok ok; obtain ⟨policy, _, locked, ok⟩ := EIO.bind_ok ok
  split at ok; swap; · obtain ⟨_, _, bad, _⟩ := EIO.bind_ok ok; exact absurd bad EIO.throw_ok_absurd
  obtain ⟨_, _, _, ok⟩ := EIO.bind_ok ok
  split at ok; swap; · obtain ⟨_, _, bad, _⟩ := EIO.bind_ok ok; exact absurd bad EIO.throw_ok_absurd
  obtain ⟨_, _, _, ok⟩ := EIO.bind_ok ok
  split at ok; swap; · obtain ⟨_, _, bad, _⟩ := EIO.bind_ok ok; exact absurd bad EIO.throw_ok_absurd
  obtain ⟨⟨registry, release⟩, _, opened, ok⟩ := EIO.bind_ok ok
  obtain ⟨rows, _, built, ok⟩ := EIO.bind_ok ok
  obtain ⟨_, rfl, related⟩ := provisioned (acc := []) (by simpa [List.mapM] using built)
  apply Triple.of_ok ok; set_option experimental.vcgen true in vcgen; subst_vars
  have hret := ‹retainScheduled registry _ policy.selection rows _ _ = EST.Out.ok (some _) _›
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, read⟩ := retainScheduled_read hret
  exact ⟨policy, _, _, _, _, _, _, _, _, _, _, _, _, ⟨locked, rfl, opened, related⟩, hret, ‹familyReport _ _ = Except.ok _›, read⟩

open PublicationEvidence JobPublication
open Hydra.Realization (Interpretation)

/-- The winning worker's original retained output supplies the full NAR
identity for this row. A matching path alone would not imply this. -/
public theorem ScheduledMember.worker (seen : ScheduledMember row item) :
    item.1.issued.request.selection = row.query.selection ∧ item.1.winner.derivation = row.query.citation.derivation ∧
    item.1.winner.output = row.query.selection.output ∧
    ∃ live, decode item.1.winner.retained item.1.issued.request.source = .ok live ∧
      live.root = item.2.root ∧ item.2.root.path = item.1.winner.path := by
  obtain ⟨_, _, order, _, claim, _, bound, _, _, checked, _, _, _, _, root, _⟩ := seen
  obtain ⟨_, sel, _, _, _, _, _, _, _, _, assembled, _⟩ := Publication.bindEntry_iff.mp bound
  obtain ⟨_, _, _, _, _, _, _, _, _, _, original, held, _, _, _, _, drv, out, _, checked', decoded, _, _, path, rootEq, _⟩ :=
    Issue.attributed assembled
  have eq := Except.ok.inj (checked.symm.trans checked')
  exact ⟨sel.symm, drv, out, held, decoded, (eq ▸ rootEq).trans root.symm, by rw [root, eq, path]⟩

private theorem existing_report {pin : Retained} {source : FamilySource} {report : Json}
    (result : familyReport pin source = .ok report) (seen : report.getObjVal? "source" = .ok (.str "existing")) :
    source = .existing ∧ ∃ receipt, report.getObjVal? "receipt" = .ok receipt ∧ encode pin = .ok receipt := by
  unfold familyReport at result
  cases h : encode pin <;> rw [h] at result
  · cases result
  rename_i receipt; cases result; cases source
  · simp only [Json.mkObj, Json.getObjVal?, Std.TreeMap.Raw.get?_eq_getElem?] at seen
    rw [Std.TreeMap.Raw.getElem?_ofList_of_mem (k := "source") (v := toJson "members") (by simp) (by simp) (by simp)] at seen
    exact absurd (Json.str.inj (Except.ok.inj seen)) (by decide)
  · refine ⟨rfl, receipt, ?_, rfl⟩
    simp only [Json.mkObj, Json.getObjVal?, Std.TreeMap.Raw.get?_eq_getElem?]
    rw [Std.TreeMap.Raw.getElem?_ofList_of_mem (k := "receipt") (v := receipt) (by simp) (by simp) (by simp)]; rfl

/-- Admit the original worker event for one selected output only. The
registration authority supplies the protected worker read. The producer
must justify the artifact decoded from that read at this dispatch. -/
public def AdmittedWinner (catalog : Set (Interpretation String String Artifact)) (q : Publication.Query) (e : Publication.Entry) : Prop :=
  Publication.Subscriber.Issued q e ∧
  (Publication.Subscriber.DispatchRead q e.winner.path →
    ∀ live, decode e.winner.retained e.issued.request.source = .ok live →
      ∃ i ∈ catalog, i.output e.winner.derivation e.winner.output = some live.root)

private theorem admitted_rows {family : FamilySelection} {rows : List FamilyRow}
    {checked : List (Publication.Entry × FamilyMember)} {catalog : Set (Interpretation String String Artifact)}
    (related : List.Forall₂ ScheduledMember rows checked) (same : ∀ r ∈ rows, family.matchesRow r = true)
    (admit : List.Forall₂ (fun r item => AdmittedWinner catalog r.query item.1) rows checked) :
    List.Forall₂ (fun n a => ∃ i ∈ catalog, i.output family.derivation n = some a)
      (rows.map (·.query.selection.output)) (checked.map (·.2.root)) := by
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_iff_zip.mpr ⟨related.length_eq, ?_⟩
  intro r item pair
  have seen := List.forall₂_zip related pair
  obtain ⟨_, drv, name, live, decoded, root, path⟩ := seen.worker
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, dispatch⟩ := seen
  obtain ⟨issued, admitted⟩ := List.forall₂_zip admit pair
  have actual := dispatch issued; rw [path] at actual
  obtain ⟨i, ok, value⟩ := admitted actual live decoded
  have member : r ∈ rows := by rw [← List.map_fst_zip related.length_eq.le]; exact List.mem_map.mpr ⟨_, pair, rfl⟩
  have matched := same r member
  simp only [FamilySelection.matchesRow, Bool.and_eq_true] at matched
  rw [drv, eq_of_beq matched.1.1.2, name, root] at value; exact ⟨i, ok, value⟩

/-- Recover the ordered answer from the actual worker response and the
locked request. No answer, output permutation or coverage witness is an
input. Interpret only this verification and final recursive query. -/
public theorem runFamily_existing {nix file : System.FilePath} {client : Nix.Client} {key : String} {report : Json}
    (ok : runFamily nix client file key s = .ok report t) (source : report.getObjVal? "source" = .ok (.str "existing"))
    {Fact : Type*} (allowed : Demand Fact (Interpretation String String Artifact)) (facts : Set Fact) :
    ∃ policy a b registry release u v rows tag pin receipt checked cut,
      FamilyLoaded nix file client key policy a b registry release u v rows ∧
      let family := policy.selection; let names := family.first.output :: family.remaining
      rows.map (·.query.selection.output) = names ∧ names.Nodup ∧ (∀ r ∈ rows, family.matchesRow r = true) ∧
      List.Forall₂ ScheduledMember rows checked ∧ report.getObjVal? "receipt" = .ok receipt ∧ encode pin = .ok receipt ∧
      pin.handle.key = key ∧
      FamilyCheck registry key (checked.map Prod.snd).toArray tag (some (toJson (checked.map Prod.fst)).compress) pin .existing ∧
      VerifiedRead registry tag pin cut ∧
      (List.Forall₂ (fun r item => AdmittedWinner (allowed facts) r.query item.1) rows checked →
        (family.remaining ≠ [] → DirectedOn
          (fun i j => Interpretation.selectedGraph family.derivation {n | n ∈ names} i ⊆
            Interpretation.selectedGraph family.derivation {n | n ∈ names} j) (allowed facts)) →
        ∃ answer : {n // n ∈ names} → Artifact,
          pin.observation.roots.toList = names.attach.map answer ∧
          (∃ i ∈ allowed facts, ∀ n, i.output family.derivation n.val = some (answer n)) ∧
          ∀ view, Interprets registry tag pin cut view →
            answer ∈ directResults allowed (fun _ => none) family.derivation [] {n | n ∈ names} view facts) := by
  obtain ⟨p, a, b, registry, release, u, v, rows, tag, _, _, pin, origin, loaded, actual, result, _⟩ := runFamily_read ok
  obtain ⟨rfl, receipt, field, encoded⟩ := existing_report result source
  obtain ⟨_, _, order, unique, same, checked, _, related, retained, roots, check, cut, verified⟩ := retainScheduled_read actual
  have identity := (retainFamily_read retained).2.2.1
  refine ⟨p, a, b, registry, release, u, v, rows, tag, pin, receipt, checked, cut,
    loaded, order, unique, same, related, field, encoded, identity, check, verified, fun admitted directed => ?_⟩
  have observed := admitted_rows related same admitted; rw [order] at observed
  obtain ⟨i, permitted, answer, supplies, aligned⟩ :=
    Hydra.Realization.joint_of_directed_outputs _ _ _ _ (List.cons_ne_nil _ _) observed directed
  have ordered : pin.observation.roots.toList = (p.selection.first.output :: p.selection.remaining).attach.map answer := by
    rw [roots, Array.toList_map, List.toList_toArray, List.map_map]; exact aligned
  refine ⟨answer, ordered, ⟨i, permitted, supplies⟩, fun view meaning => ?_⟩
  have usable := pin.observation.usable (verified.coherent meaning)
  have range : {a | a ∈ pin.observation.roots} = Set.range answer := by
    ext a; change a ∈ pin.observation.roots ↔ _; rw [Array.mem_def, ordered]; simp only [List.mem_map, List.mem_attach, true_and, Set.mem_range]
  rw [range] at usable
  exact ⟨⟨i, permitted, _, Hydra.Realization.Interpretation.resolveChain_nil .., supplies⟩, usable⟩

end Hydra.Store.NamedReceipt.Receiver
