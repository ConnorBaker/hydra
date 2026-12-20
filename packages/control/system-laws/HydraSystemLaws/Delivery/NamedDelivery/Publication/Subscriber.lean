module

import all Lean.Data.Json.Basic
import Std.Data.TreeMap.Raw.Lemmas
public import HydraDeliveryFiles.NamedDelivery.Publication.Subscriber
public import HydraDeliverySQLite.NamedDelivery.Worker
import all HydraDeliveryNix.Store.NamedReceipt.Receiver
import all HydraSystemLaws.Delivery.NamedReceipt.Receiver
import all HydraEvaluationLaws.Execution.JobPublication
import HydraStoreLaws.AdmissibleRealization
public import HydraSystemLaws.Delivery.NamedDelivery.Publication
public import HydraAdmissionLaws.SharedSubscribers
import all HydraDeliveryFiles.NamedDelivery.Publication.Subscriber
import all HydraSystemLaws.Delivery.NamedDelivery.Publication
public import HydraDeliverySQLiteLaws.NamedDelivery.Worker
public import HydraFoundationProof.WP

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
  unfold capture at ok
  cases bound : target.bind event with
  | none => rw [bound] at ok; cases (EIO.pure_ok ok).1
  | some o =>
    rw [bound] at ok
    obtain ⟨answer, _, observed, returned⟩ := EIO.bind_ok ok
    cases answer with
    | observed root =>
      dsimp only at returned
      split at returned
      · rename_i rootEq
        obtain ⟨heq, rfl⟩ := EIO.pure_ok returned
        cases heq
        rw [rootEq] at observed ⊢
        exact ⟨o, rfl, observed, rfl, rfl, rfl, rfl, rfl⟩
      · cases (EIO.pure_ok returned).1
    | _ => cases (EIO.pure_ok returned).1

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
  obtain ⟨other, order, same, _, group, subscriber, token, _, _, _, root, held⟩ :=
    delivered_iff.mp ok
  cases Option.some.inj (known.symm.trans same)
  obtain ⟨bound, _, _, source, directory⟩ := bind_iff.mp held
  obtain ⟨initial, selection, receiver, _, _, winner, _, _, evidence, registration, _, _, pinned⟩ :=
    bindEntry_iff.mp bound
  exact ⟨group, subscriber, token, selection, winner, receiver, initial, root, evidence, registration,
    order, pinned, source, directory⟩

/-- A receipt that passed the subscriber command gate can be retried only
against the recovered occurrence, receiver and successful assignment. -/
public theorem payment_after_recovery {Credential : Type}
    {policy : SharedSubscribers.Policy Credential Receipt} {credential : Credential}
    {resolve : SharedSubscribers.Scope → Key → String → Option Target}
    {scope : SharedSubscribers.Scope} {principal agent occurrence : String} {key : Key}
    {path : System.FilePath} {expected : Target}
    (checked : policy.delivered = delivered resolve agent)
    (ok : recover target path call s = .ok (some receipt) t)
    (known : resolve scope key occurrence = some expected)
    (paid : SharedSubscribers.authorize policy scope
      ⟨scope, credential, .acknowledge key occurrence receipt⟩ = some principal) :
    principal = agent ∧ target.scope = scope ∧ target.key = key ∧
    target.occurrence = occurrence ∧ target.root = expected.root ∧
    target.query.selection = expected.query.selection ∧
    target.query.receiver = expected.query.receiver ∧
    target.query.winner = expected.query.winner ∧ target.query.attempt = expected.query.attempt := by
  obtain ⟨_, _, _, accepted⟩ := (SharedSubscribers.acknowledge_iff ..).mp paid
  rw [checked] at accepted
  obtain ⟨_, _, _, agentEq, _⟩ := delivered_iff.mp accepted
  obtain ⟨group, subscriber, token, selection, winner, receiver, attempt, root, _⟩ :=
    paid_binding known accepted
  unfold recover at ok
  obtain ⟨_ | e, _, _, rest⟩ := EIO.bind_ok ok
  · cases (EIO.pure_ok rest).1
  obtain ⟨_, bound, _, eventEq, rootEq, groupEq, subscriberEq, tokenEq⟩ := captured rest
  subst e
  obtain ⟨initial, chosen, dest, _, _, grant, _⟩ := bindEntry_iff.mp (bind_iff.mp bound).1
  exact ⟨agentEq.symm, groupEq.symm.trans group, subscriberEq.symm.trans subscriber,
    tokenEq.symm.trans token, rootEq.symm.trans root, chosen.trans selection.symm,
    dest.trans receiver.symm, grant.trans winner.symm, initial.trans attempt.symm⟩

open NamedReceipt hiding observe

/-- The observation point is the receiver's verified capture. A retry,
display read or payment can return later. -/
public def CapturedAt (target : Target) (registry : Retention.Registry)
    (claim : Claim) (result : Confirmed claim) : Prop :=
  claim.root = target.root ∧ registry.destination = claim.destination ∧
  registry.directory.toString = target.directory ∧
    ∃ u v z, NamedReceipt.observe claim registry target.reference u = .ok result v ∧
      Joint.VerifiedRead registry (Handoff.answer result).tag result.retained z

/-- Recover the exact first confirmation together with the live, pinned
observation. A partial push without either document or a failed challenge
cannot produce this evidence. -/
public theorem recovered {path : System.FilePath} {registry : Retention.Registry}
    {transfer : Transfer}
    (ok : recover target path call s = .ok (some receipt) t)
    (opened : ∀ order, target.bind receipt.event = some order →
      ∃ a b, Receiver.openCallWith order registry transfer a = .ok call b) :
    ∃ u order, ReadAck path receipt.event s u ∧ target.bind receipt.event = some order ∧
      observe order target.reference call u = .ok (.observed target.root) t ∧
      ∃ claim result, order.check = .ok claim ∧ CapturedAt target registry claim result := by
  unfold recover at ok
  obtain ⟨_ | e, u, found, rest⟩ := EIO.bind_ok ok
  · cases (EIO.pure_ok rest).1
  obtain ⟨order, bound, live, eventEq, _⟩ := captured rest
  subst e
  obtain ⟨_, _, provision⟩ := opened order bound
  obtain ⟨claim, checked, root, dest, dir, x, y, result, read, verified⟩ := active provision live
  exact ⟨u, order, loadAck_read found, bound, live, claim, result, checked, root.symm, dest,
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
public def DispatchRead (q : Query) (path : String) : Prop :=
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

private structure AttributedWitness (q : Query) (e : Entry) (order : Order)
    (reference : String) where
  selection : q.selection = e.issued.request.selection
  receiver : q.receiver = e.issued.request.receiver
  winner : q.winner = handle e.winner
  workerPath : q.workerPath.all (· == e.winner.path) = true
  original : Store.NamedReceipt.Claim
  held : Store.NamedReceipt.Claim
  drv : e.winner.derivation = q.citation.derivation
  output : e.winner.output = q.selection.output
  check : order.check = .ok original
  decode : Store.NamedReceipt.decode e.winner.retained e.issued.request.source = .ok held
  path_eq : original.root.path = e.winner.path
  root_eq : held.root = original.root

private theorem attributed_witness {q : Query} {e : Entry} {order : Order} {reference : String}
    (bound : bindEntry q e = some (order, reference)) :
    Nonempty (AttributedWitness q e order reference) := by
  obtain ⟨_, sel, rec, _, _, win, wp, _, _, _, assembled, _⟩ := bindEntry_iff.mp bound
  obtain ⟨_, _, _, _, _, _, _, _, _, _, original, held, _, _, _, _, drv, out, _,
    checked, decoded, _, _, path, rootEq, _⟩ := Issue.attributed assembled
  exact ⟨⟨sel, rec, win, wp, original, held, drv, out, checked, decoded, path, rootEq⟩⟩

/-- Reconstruct the dispatch from the stored worker read and the exact
entry comparison shared by the gateway and subscriber. -/
public theorem Issued.dispatch {q : Query} {reference path : String}
    (issued : Issued q event)
    (matched : bindEntry q event = some (order, reference))
    (pickedPath : q.workerPath = some path) :
    DispatchRead q path := by
  obtain ⟨_, _, _, _, _, _, _, _, history, scope, read⟩ := issued
  obtain ⟨_, dispatch, _, built, _, _, _, _, _, _, _, pin, _, success, checked, _, _, _,
    claimant, winner, _⟩ := SQLite.Worker.read_winner read
  obtain ⟨attr⟩ := attributed_witness matched
  have eq : q.winner.dispatch = dispatch := by
    rw [attr.winner, winner]
    cases dispatch
    simp only [handle, ← claimant]
  have known := attr.workerPath
  rw [pickedPath] at known
  have actual : built.outputPath = path := by
    rw [winner] at known
    exact (eq_of_beq known).symm
  have picked := attr.output
  rw [winner] at picked
  rw [← eq] at checked success
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, history, scope, pin, success, checked, actual, picked⟩

/-- Link the identity saved under the ACK lock to the successful dispatch,
the exact assignment supplied by the execution boundary and its output. -/
public theorem issued_dispatch (bound : target.bind event = some order)
    (issued : Issued target.query event) :
    ∃ (id : NamedRealizationConsumer.Identity) (ledger : NamedRealizationConsumer.Ledger id),
        ∃ sqlite database boundary registry lineage identity built a b c,
      id.history = target.query.citation.history ∧ id.scope = target.query.citation.scope ∧
      ledger.store.authority.lineage = some lineage ∧
      ResourceReservedSQLite.successfulDispatch sqlite database lineage id.scope
        target.query.winner.key a = .ok (some target.query.winner.dispatch) b ∧
      NamedRetention.selection ledger boundary registry
        ⟨target.query.winner.key, target.query.winner.dispatch.operation,
          ⟨target.query.winner.dispatch.claimant, none, target.query.winner.dispatch.descriptor⟩⟩ b =
        .ok (identity, target.query.winner.dispatch.assignment, built) c ∧
      built.outputPath = target.root.path ∧ built.outputName = target.query.selection.output := by
  obtain ⟨matched, _, path, _⟩ := bind_iff.mp bound
  exact issued.dispatch matched path

open PublicationEvidence

/-- A successful read alone does not establish simultaneous availability.
For each selected name supply the authenticated association with its exact
output, the protected event and the receiving observation. The same worker
and receiver views must account for every participating table. -/
public theorem published
    {Fact Id InputKey Provenance Job Diagnostic : Type*}
    {request : Capabilities.Request String String} {transcript : Realization.ChainObservation} {origin : PublicationEvidence.Receipt}
    (selected : Selected request transcript origin)
    (history : Evaluation.MembershipHistory UInt64 Id InputKey Provenance (List String) Job Diagnostic)
    {invocation : UInt64} {name : List String}
    {source : Evaluation.InputObservation Id InputKey Provenance} {job : Job}
    (member : history.lookup invocation name = some (source, job))
    (root : Job → String) (requested : request.root = root job)
    (allowed : Evaluation.InputObservation Id InputKey Provenance → Job →
      Demand Fact (Hydra.Realization.Interpretation String String Artifact)) (facts : Set Fact)
    (admitted : (exactView transcript.observed origin.table).outputs ∈ allowed source job facts)
    (classify : Artifact → Option String)
    (classified : ∀ artifact drv, (exactView transcript.observed origin.table).asDerivation artifact =
      some drv → classify artifact = some drv)
    {worker receiver : JobPublication.DestinationObservation Artifact String}
    (initial : Coherent origin.table worker.references worker.resolve worker.accepted)
    (targets : request.names → Target)
    (registrations project jobset trigger destination : String)
    (selectedName : ∀ i, (targets i).query.selection =
        ⟨registrations, project, jobset, trigger, toString invocation, name, i.val⟩ ∧
      (targets i).query.citation.derivation = selected.result.terminal ∧
      (targets i).root = selected.result.output i ∧ (targets i).query.receiver = destination)
    (deliveredAll : ∀ i, ∃ path call receipt s t registry transfer,
      recover (targets i) path call s = .ok (some receipt) t ∧
      Issued (targets i).query receipt.event ∧
      (∀ order, (targets i).bind receipt.event = some order →
        ∃ a b, Receiver.openCallWith order registry transfer a = .ok call b) ∧
      ∀ claim result, CapturedAt (targets i) registry claim result →
        Coherent claim.table worker.references worker.resolve worker.accepted ∧
        Coherent result.retained.observation.table receiver.references receiver.resolve receiver.accepted) :
    (source, selected.result.output) ∈ JobPublication.citedResults history invocation name
      (fun source job => JobPublication.directResults (allowed source job) classify
        (root job) request.chain request.names receiver) facts ∧
    ∀ i, ∃ (event : Entry) (order : Order),
      Issued (targets i).query event ∧ (targets i).bind event = some order ∧
      event.issued.request.selection =
        ⟨registrations, project, jobset, trigger, toString invocation, name, i.val⟩ ∧
      event.winner.derivation = selected.result.terminal ∧
      handle event.winner = (targets i).query.winner ∧ event.issued.request.receiver = destination := by
  constructor
  · obtain ⟨cited, lookup, answer⟩ := selected.cited_realization history member root requested
      allowed facts admitted classify classified
    refine ⟨cited, lookup, answer, (selected.named_transfer initial ?_).exact.1⟩
    intro i
    obtain ⟨_, _, _, _, _, _, _, ok, _, opened, coherent⟩ := deliveredAll i
    obtain ⟨_, _, _, _, _, claim, result, _, live⟩ := recovered ok opened
    exact ⟨claim, result, congrArg Artifact.path (live.1.trans (selectedName i).2.2.1),
      coherent claim result live⟩
  · intro i
    obtain ⟨_, _, _, _, _, _, _, ok, issued, opened, _⟩ := deliveredAll i
    obtain ⟨_, _, _, bound, _⟩ := recovered ok opened
    obtain ⟨attr⟩ := attributed_witness (bind_iff.mp bound).1
    obtain ⟨registered, terminal, _, receiver⟩ := selectedName i
    exact ⟨_, _, issued, bound, attr.selection.symm.trans registered, attr.drv.trans terminal,
      attr.winner.symm, attr.receiver.symm.trans receiver⟩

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
    Publication.ReadAck row.ack item.1 a b ∧
    Publication.bindEntry row.query item.1 = some (order, reference) ∧
    row.original?.all (fun e => toJson e ==
      toJson (Issuance.Stored.mk item.1.issued (some item.1.winner) item.1.registration?)) = true ∧
    (order == row.authorized) = true ∧ order.check = .ok claim ∧
    ReadMarker order claim row.registry (some reference) ∧
    row.registry.directory.toString = order.directory ∧
    row.registry.destination = claim.destination ∧
    item.2.registry = row.registry ∧ item.2.root = claim.root ∧
    item.2.handle.key = claim.key ∧ item.2.handle.reference = reference.toUTF8 ∧
    row.query.workerPath = some item.2.root.path ∧
    (Publication.Subscriber.Issued row.query item.1 →
      Publication.Subscriber.DispatchRead row.query item.2.root.path)

private theorem scheduled_member (ok : readRow row s = .ok item t) : ScheduledMember row item := by
  unfold readRow at ok
  obtain ⟨event, u, loaded, ok⟩ := EIO.bind_ok ok
  cases event
  · exact (EIO.throw_ok_absurd ok).elim
  rename_i event
  dsimp only at ok
  cases bound : Publication.bindEntry row.query event
  · rw [bound] at ok; exact (EIO.throw_ok_absurd ok).elim
  rename_i pair
  obtain ⟨order, reference⟩ := pair
  rw [bound] at ok
  obtain ⟨claim, _, checked, ok⟩ := EIO.bind_ok ok
  obtain ⟨handle, _, _, ok⟩ := EIO.bind_ok ok
  split at ok
  case isFalse => obtain ⟨_, _, bad, _⟩ := EIO.bind_ok ok; exact (EIO.throw_ok_absurd bad).elim
  rename_i valid
  obtain ⟨saved, _, locked, ok⟩ := EIO.bind_ok ok
  split at ok
  case isFalse => obtain ⟨_, _, bad, _⟩ := EIO.bind_ok ok; exact (EIO.throw_ok_absurd bad).elim
  rename_i agreed
  obtain ⟨heq, rfl⟩ := EIO.pure_ok ok
  cases heq
  obtain ⟨_, _, _, _, prior, returned⟩ := withOrder_action locked
  obtain ⟨hKnown, _⟩ := EIO.pure_ok returned
  rw [hKnown, agreed] at prior
  subst saved
  obtain ⟨issuer, original, picked, dir, dest, key, exactRef⟩ := valid
  exact ⟨s, u, order, reference, claim, Publication.loadAck_read loaded,
    bound, issuer, original, (IO.ofExcept_ok checked).1, prior, dir, dest, rfl, rfl, key, exactRef, picked,
    fun issued => issued.dispatch bound picked⟩

private theorem scheduled_rows {rows : List FamilyRow}
    {result : List (Publication.Entry × FamilyMember)}
    (ok : readRows rows s = .ok result t) : List.Forall₂ ScheduledMember rows result := by
  induction rows generalizing result s with
  | nil => rw [readRows] at ok; obtain ⟨rfl, rfl⟩ := EIO.pure_ok ok; exact .nil
  | cons row rows ih =>
    rw [readRows] at ok
    obtain ⟨_, _, checked, ok⟩ := EIO.bind_ok ok
    obtain ⟨_, _, tail, done⟩ := EIO.bind_ok ok
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok done
    exact .cons (scheduled_member checked) (ih tail)

/-- A successful scheduled retention checks the caller's exact selection
and both protected histories before the family lock. Its durable evidence
contains the ordered publication entries, even when two occurrences
export the same orders. -/
public theorem retainScheduled_read {registry : Registry} {key tag : String}
    {family : FamilySelection} {rows : List FamilyRow} {pin : Retained} {source : FamilySource}
    (ok : retainScheduled registry key family rows tag s = .ok (some (pin, source)) t) :
    (family.registration == .null) = false ∧ registry.destination = family.receiver ∧
    rows.map (·.query.selection.output) = family.first.output :: family.remaining ∧
    (family.first.output :: family.remaining).Nodup ∧
    (∀ r ∈ rows, family.matchesRow r = true) ∧
    ∃ checked u,
      List.Forall₂ ScheduledMember rows checked ∧
      let members := (checked.map Prod.snd).toArray
      let evidence := some (toJson (checked.map Prod.fst)).compress
      registry.retainFamily key members tag evidence u = .ok (some (pin, source)) t ∧
      pin.observation.roots = members.map (·.root) ∧
      FamilyCheck registry key members tag evidence pin source ∧
      ∃ b, VerifiedRead registry tag pin b := by
  unfold retainScheduled at ok
  dsimp only at ok
  split at ok
  case isFalse => cases (EIO.pure_ok ok).1
  rename_i valid
  obtain ⟨_, _, _, rest⟩ := EIO.bind_ok ok
  obtain ⟨checked, u, read, retained⟩ := EIO.bind_ok rest
  obtain ⟨_, _, _, _, _, roots, proof⟩ := retainFamily_read retained
  obtain ⟨nonempty, site, order, unique, allRows⟩ := valid
  exact ⟨nonempty, site, order, unique, List.all_eq_true.mp allRows, checked, u,
    scheduled_rows read, retained, roots, proof⟩

private structure ScheduledWitness (row : FamilyRow) (item : Publication.Entry × FamilyMember) where
  a : World
  b : World
  order : Order
  reference : String
  claim : Claim
  loaded : Publication.ReadAck row.ack item.1 a b
  bound : Publication.bindEntry row.query item.1 = some (order, reference)
  checked : order.check = .ok claim
  root : item.2.root = claim.root
  workerPath : row.query.workerPath = some item.2.root.path
  dispatch : Publication.Subscriber.Issued row.query item.1 →
    Publication.Subscriber.DispatchRead row.query item.2.root.path

private theorem scheduled_witness {row : FamilyRow} {item : Publication.Entry × FamilyMember}
    (seen : ScheduledMember row item) : Nonempty (ScheduledWitness row item) := by
  obtain ⟨a, b, order, reference, claim, loaded, bound, _, _, checked, _, _, _, _, root, _, _,
    workerPath, dispatch⟩ := seen
  exact ⟨⟨a, b, order, reference, claim, loaded, bound, checked, root, workerPath, dispatch⟩⟩

open PublicationEvidence JobPublication in
/-- Pin the observation to an independently authorized output order and
the exact artifacts returned at capture. With provenance for each original
worker read, recover its dispatch. At the interpreted receiving view the
remaining publication test is one interpretation covering all outputs. -/
public theorem retainScheduled_direct {registry : Registry} {key tag : String}
    {family : FamilySelection} {rows : List FamilyRow} {pin : Retained} {source : FamilySource}
    (ok : retainScheduled registry key family rows tag s = .ok (some (pin, source)) t)
    (authorized : ∀ row ∈ rows, ∀ event a b, Publication.ReadAck row.ack event a b →
      Publication.Subscriber.Issued row.query event)
    {Fact : Type*} (allowed : Demand Fact (Hydra.Realization.Interpretation String String Artifact))
    (facts : Set Fact) (names : Set String) (answer : names → Artifact)
    (order : Array names) (covered : ∀ i, i ∈ order)
    (selected : (order.map Subtype.val).toList = family.first.output :: family.remaining)
    (aligned : pin.observation.roots = order.map answer) :
    rows.map (·.query.selection.output) = (order.map Subtype.val).toList ∧
    (∀ row ∈ rows, ∃ path, row.query.workerPath = some path ∧
      Publication.Subscriber.DispatchRead row.query path) ∧
    ∃ b, VerifiedRead registry tag pin b ∧
      ∀ receiver, Interprets registry tag pin b receiver →
        (answer ∈ directResults allowed (fun _ => none) family.derivation [] names receiver facts ↔
          ∃ interpretation ∈ allowed facts, ∀ i,
            interpretation.output family.derivation i.val = some (answer i)) := by
  obtain ⟨_, _, namesEq, _, _, checked, _, related, actual, roots, _⟩ := retainScheduled_read ok
  refine ⟨namesEq.trans selected.symm, ?_, retainFamily_direct actual allowed facts
    family.derivation names answer order covered (roots.symm.trans aligned)⟩
  intro row member
  have found : ∃ item, ScheduledMember row item := by
    clear * - member related
    induction related with
    | nil => cases member
    | cons head _ ih =>
      rcases List.mem_cons.mp member with rfl | tail
      · exact ⟨_, head⟩
      · exact ih tail
  obtain ⟨item, evidence⟩ := found
  obtain ⟨sw⟩ := scheduled_witness evidence
  exact ⟨_, sw.workerPath, sw.dispatch (authorized row member _ _ _ sw.loaded)⟩

private theorem provisioned {registry : Registry} {inputs : List FamilyInput} {rows : List FamilyRow}
    {acc : List FamilyRow}
    (ok : List.mapM.loop (provision registry) inputs acc s = .ok rows t) :
    ∃ tail, rows = acc.reverse ++ tail ∧
    List.Forall₂ (fun input row => row.original? = some input.issued ∧
      row.ack.toString = input.ack ∧ row.authorized = input.issued.order) inputs tail := by
  induction inputs generalizing acc s with
  | nil =>
    rw [List.mapM.loop] at ok
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok ok
    exact ⟨[], by simp, .nil⟩
  | cons input inputs ih =>
    rw [List.mapM.loop] at ok
    obtain ⟨_, _, head, ok⟩ := EIO.bind_ok ok
    obtain ⟨tail, eq, covered⟩ := ih ok
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at eq
    refine ⟨_, eq, .cons ?_ covered⟩
    unfold provision at head
    dsimp only at head
    cases h : input.issued.winner? <;> rw [h] at head
    · exact (EIO.throw_ok_absurd head).elim
    obtain ⟨_, _, _, head⟩ := EIO.bind_ok head
    obtain ⟨⟨_, _⟩, _, _, head⟩ := EIO.bind_ok head
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok head
    exact ⟨rfl, rfl, rfl⟩

/-- A positive local command used the locked policy at the challenged key.
Each checked row has its independently provisioned original event, order
and ACK path. The output encodes the retained receipt from this invocation. -/
public theorem runFamily_read {nix file : System.FilePath} {client : Nix.Client}
    {key : String} {report : Json}
    (ok : runFamily nix client file key s = .ok report t) :
    ∃ policy a b registry release u v rows tag x y pin source,
      readFamilyPolicy file a = .ok policy b ∧
      policy.key = key ∧
      openLocal nix client policy.directory policy.receiver "/nix/store" u =
        .ok (registry, release) v ∧
      List.Forall₂ (fun input row => row.original? = some input.issued ∧
        row.ack.toString = input.ack ∧ row.authorized = input.issued.order)
        (policy.first :: policy.remaining) rows ∧
      retainScheduled registry key policy.selection rows tag x = .ok (some (pin, source)) y ∧
      familyReport pin source = .ok report ∧
      ∃ cut, VerifiedRead registry tag pin cut := by
  unfold runFamily at ok
  obtain ⟨_, _, _, ok⟩ := EIO.bind_ok ok
  obtain ⟨policy, _, locked, ok⟩ := EIO.bind_ok ok
  dsimp +zetaHave only at ok
  split at ok
  case isFalse => obtain ⟨_, _, bad, _⟩ := EIO.bind_ok ok; exact (EIO.throw_ok_absurd bad).elim
  rename_i keyEq
  obtain ⟨_, _, _, ok⟩ := EIO.bind_ok ok
  split at ok
  case isFalse => obtain ⟨_, _, bad, _⟩ := EIO.bind_ok ok; exact (EIO.throw_ok_absurd bad).elim
  obtain ⟨_, _, _, ok⟩ := EIO.bind_ok ok
  split at ok
  case isFalse => obtain ⟨_, _, bad, _⟩ := EIO.bind_ok ok; exact (EIO.throw_ok_absurd bad).elim
  obtain ⟨⟨registry, release⟩, _, opened, ok⟩ := EIO.bind_ok ok
  obtain ⟨rows, _, built, ok⟩ := EIO.bind_ok ok
  obtain ⟨_, _, _, ok⟩ := EIO.bind_ok ok
  obtain ⟨result, _, retained, out⟩ := EIO.bind_ok ok
  cases result with
  | none => exact (EIO.throw_ok_absurd out).elim
  | some pair =>
    obtain ⟨pin, source⟩ := pair
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, read⟩ := retainScheduled_read retained
    obtain ⟨_, rfl, related⟩ := provisioned (acc := []) built
    exact ⟨policy, _, _, registry, release, _, _, _, _, _, _, pin, source,
      locked, keyEq, opened, related, retained, (IO.ofExcept_ok out).1, read⟩

open PublicationEvidence JobPublication
open Hydra.Realization (Interpretation)

/-- The winning worker's original retained output supplies the full NAR
identity for this row. A matching path alone would not imply this. -/
public theorem ScheduledMember.worker (seen : ScheduledMember row item) :
    item.1.issued.request.selection = row.query.selection ∧
    item.1.winner.derivation = row.query.citation.derivation ∧
    item.1.winner.output = row.query.selection.output ∧
    ∃ live, decode item.1.winner.retained item.1.issued.request.source = .ok live ∧
      live.root = item.2.root ∧ item.2.root.path = item.1.winner.path := by
  obtain ⟨sw⟩ := scheduled_witness seen
  obtain ⟨attr⟩ := Publication.Subscriber.attributed_witness sw.bound
  have eq := Except.ok.inj (sw.checked.symm.trans attr.check)
  exact ⟨attr.selection.symm, attr.drv, attr.output, attr.held, attr.decode,
    (eq ▸ attr.root_eq).trans sw.root.symm, by rw [sw.root, eq, attr.path_eq]⟩

private theorem existing_report {pin : Retained} {source : FamilySource} {report : Json}
    (result : familyReport pin source = .ok report)
    (seen : report.getObjVal? "source" = .ok (.str "existing")) :
    source = .existing ∧ ∃ receipt, report.getObjVal? "receipt" = .ok receipt ∧ encode pin = .ok receipt := by
  unfold familyReport at result
  cases h : encode pin <;> rw [h] at result
  · cases result
  rename_i receipt
  cases result
  cases source with
  | members =>
    simp only [Json.mkObj, Json.getObjVal?, Std.TreeMap.Raw.get?_eq_getElem?] at seen
    rw [Std.TreeMap.Raw.getElem?_ofList_of_mem (k := "source") (v := toJson "members")
      (by simp) (by simp) (by simp)] at seen
    exact False.elim ((by decide : "members" ≠ "existing") (Json.str.inj (Except.ok.inj seen)))
  | existing =>
    refine ⟨rfl, receipt, ?_, rfl⟩
    simp only [Json.mkObj, Json.getObjVal?, Std.TreeMap.Raw.get?_eq_getElem?]
    rw [Std.TreeMap.Raw.getElem?_ofList_of_mem (k := "receipt") (v := receipt)
      (by simp) (by simp) (by simp)]
    rfl

/-- Admit the original worker event for one selected output only. The
registration authority supplies the protected worker read. The producer
must justify the artifact decoded from that read at this dispatch. -/
public def AdmittedWinner (catalog : Set (Interpretation String String Artifact))
    (q : Publication.Query) (e : Publication.Entry) : Prop :=
  Publication.Subscriber.Issued q e ∧
  (Publication.Subscriber.DispatchRead q e.winner.path →
    ∀ live, decode e.winner.retained e.issued.request.source = .ok live →
      ∃ i ∈ catalog, i.output e.winner.derivation e.winner.output = some live.root)

private theorem admitted_rows {family : FamilySelection} {rows : List FamilyRow}
    {checked : List (Publication.Entry × FamilyMember)}
    {catalog : Set (Interpretation String String Artifact)}
    (related : List.Forall₂ ScheduledMember rows checked)
    (same : ∀ r ∈ rows, family.matchesRow r = true)
    (admit : List.Forall₂ (fun r item => AdmittedWinner catalog r.query item.1) rows checked) :
    List.Forall₂ (fun n a => ∃ i ∈ catalog, i.output family.derivation n = some a)
      (rows.map (·.query.selection.output)) (checked.map (·.2.root)) := by
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_iff_zip.mpr ⟨related.length_eq, ?_⟩
  intro r item pair
  have seen := List.forall₂_zip related pair
  obtain ⟨_, drv, name, live, decoded, root, path⟩ := seen.worker
  obtain ⟨sw⟩ := scheduled_witness seen
  obtain ⟨issued, admitted⟩ := List.forall₂_zip admit pair
  have actual := sw.dispatch issued
  rw [path] at actual
  obtain ⟨i, ok, value⟩ := admitted actual live decoded
  have member : r ∈ rows := by
    rw [← List.map_fst_zip related.length_eq.le]
    exact List.mem_map.mpr ⟨_, pair, rfl⟩
  have matched := same r member
  simp only [FamilySelection.matchesRow, Bool.and_eq_true] at matched
  have derivation : r.query.citation.derivation = family.derivation := eq_of_beq matched.1.1.2
  rw [drv, derivation, name, root] at value
  exact ⟨i, ok, value⟩

/-- Recover the ordered answer from the actual worker response and the
locked request. No answer, output permutation or coverage witness is an
input. Interpret only this verification and final recursive query. -/
public theorem runFamily_existing {nix file : System.FilePath} {client : Nix.Client}
    {key : String} {report : Json}
    (ok : runFamily nix client file key s = .ok report t)
    (source : report.getObjVal? "source" = .ok (.str "existing"))
    {Fact : Type*} (allowed : Demand Fact (Interpretation String String Artifact))
    (facts : Set Fact) :
    ∃ policy a b registry release u v rows tag pin receipt checked cut,
      readFamilyPolicy file a = .ok policy b ∧ policy.key = key ∧
      openLocal nix client policy.directory policy.receiver "/nix/store" u =
        .ok (registry, release) v ∧
      List.Forall₂ (fun input row => row.original? = some input.issued ∧
        row.ack.toString = input.ack ∧ row.authorized = input.issued.order)
        (policy.first :: policy.remaining) rows ∧
      let family := policy.selection
      let names := family.first.output :: family.remaining
      rows.map (·.query.selection.output) = names ∧ names.Nodup ∧
      (∀ r ∈ rows, family.matchesRow r = true) ∧
      List.Forall₂ ScheduledMember rows checked ∧
      report.getObjVal? "receipt" = .ok receipt ∧ encode pin = .ok receipt ∧
      pin.handle.key = key ∧
      FamilyCheck registry key (checked.map Prod.snd).toArray tag
        (some (toJson (checked.map Prod.fst)).compress) pin .existing ∧
      VerifiedRead registry tag pin cut ∧
      (List.Forall₂ (fun r item => AdmittedWinner (allowed facts) r.query item.1) rows checked →
        (family.remaining ≠ [] → DirectedOn
          (fun i j => Interpretation.selectedGraph family.derivation {n | n ∈ names} i ⊆
            Interpretation.selectedGraph family.derivation {n | n ∈ names} j) (allowed facts)) →
        ∃ answer : {n // n ∈ names} → Artifact,
          pin.observation.roots.toList = names.attach.map answer ∧
          (∃ i ∈ allowed facts, ∀ n, i.output family.derivation n.val = some (answer n)) ∧
          ∀ view, Interprets registry tag pin cut view →
            answer ∈ directResults allowed (fun _ => none) family.derivation []
              {n | n ∈ names} view facts) := by
  obtain ⟨p, a, b, registry, release, u, v, rows, tag, _, _, pin, origin,
    locked, keyEq, opened, provision, actual, result, _⟩ := runFamily_read ok
  obtain ⟨rfl, receipt, field, encoded⟩ := existing_report result source
  obtain ⟨_, _, order, unique, same, checked, _, related, retained, roots, check, cut, verified⟩ :=
    retainScheduled_read actual
  have identity := (retainFamily_read retained).2.2.1
  refine ⟨p, a, b, registry, release, u, v, rows, tag, pin, receipt, checked, cut,
    locked, keyEq, opened, provision, order, unique, same, related, field, encoded,
    identity, check, verified, ?_⟩
  intro admitted directed
  have observed := admitted_rows related same admitted
  rw [order] at observed
  obtain ⟨i, permitted, answer, supplies, aligned⟩ :=
    Hydra.Realization.joint_of_directed_outputs _ _ _ _ (List.cons_ne_nil _ _) observed directed
  have ordered : pin.observation.roots.toList =
      (p.selection.first.output :: p.selection.remaining).attach.map answer := by
    rw [roots, Array.toList_map, List.toList_toArray, List.map_map]
    exact aligned
  refine ⟨answer, ordered, ⟨i, permitted, supplies⟩, ?_⟩
  intro view meaning
  have usable := pin.observation.usable (verified.coherent meaning)
  have range : {a | a ∈ pin.observation.roots} = Set.range answer := by
    ext a
    change a ∈ pin.observation.roots ↔ _
    rw [Array.mem_def, ordered]
    simp only [List.mem_map, List.mem_attach, true_and, Set.mem_range]
  rw [range] at usable
  exact ⟨⟨i, permitted, _, Hydra.Realization.Interpretation.resolveChain_nil .., supplies⟩, usable⟩

end Hydra.Store.NamedReceipt.Receiver
