module

public import HydraDelivery.NamedDelivery.Publication.Subscriber
public import HydraDeliverySQLite.NamedDelivery.Worker
import all HydraExecutionLaws.JobPublication
public import HydraDeliveryLaws.NamedDelivery.Publication
import all HydraDelivery.NamedDelivery.Publication.Subscriber
import all HydraDeliveryLaws.NamedDelivery.Publication
import all Init.System.ST
import HydraFoundation.EST

namespace Hydra.Controller.NamedDelivery.Publication.Subscriber

open Hydra.Completion Hydra.Store Hydra.Store.PublicationRefinement

local notation "World" => ST.Internal.Void IO.RealWorld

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
  | none => rw [bound] at ok; cases ok
  | some o =>
    rw [bound] at ok
    obtain ⟨answer, _, observed, returned⟩ := EST.bind_ok.mp ok
    cases answer <;> try cases returned
    dsimp only at returned
    split at returned <;> cases returned
    subst_vars
    exact ⟨o, rfl, observed, rfl, rfl, rfl, rfl, rfl⟩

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
  obtain ⟨_ | e, _, _, rest⟩ := EST.bind_ok.mp ok
  · cases rest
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
  obtain ⟨_ | e, u, found, rest⟩ := EST.bind_ok.mp ok
  · cases rest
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
  obtain ⟨_, _, _, _, _, same, known, _, _, _, assembled, _⟩ := bindEntry_iff.mp matched
  obtain ⟨_, output, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, picked, _⟩ :=
    Issue.attributed assembled
  have eq : q.winner.dispatch = dispatch := by
    rw [same, winner]
    cases dispatch
    simp only [handle, ← claimant]
  rw [pickedPath] at known
  have actual : built.outputPath = path := by
    rw [winner] at known
    exact (eq_of_beq known).symm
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
    obtain ⟨_, selection, dest, _, _, winner, _, _, _, _, assembled, _⟩ :=
      bindEntry_iff.mp (bind_iff.mp bound).1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, drv, _⟩ :=
      Issue.attributed assembled
    obtain ⟨registered, terminal, _, receiver⟩ := selectedName i
    exact ⟨_, _, issued, bound, selection.symm.trans registered, drv.trans terminal,
      winner.symm, dest.symm.trans receiver⟩

end Hydra.Controller.NamedDelivery.Publication.Subscriber
