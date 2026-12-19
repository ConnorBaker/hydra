module

public import HydraSystemLaws.Delivery.NamedDelivery.Grpc
public import HydraSystemLaws.Delivery.NamedDelivery.Publication.Subscriber
public import HydraDeliveryFiles.NamedDelivery.Command
public import HydraStore.PublicationEvidence
public import HydraEvaluationLaws.Execution.JobPublication
public import HydraFoundationProof.WP
public import HydraDeliveryFilesLaws.NamedDelivery.Command
import all HydraDeliveryFiles.NamedDelivery.Command
import all HydraSystemLaws.Delivery.NamedDelivery.Grpc
import all HydraSystemLaws.Delivery.NamedDelivery.Publication.Subscriber
import all HydraSystemLaws.Store.PublicationRefinement.Joint.Retention

namespace Hydra.Controller.NamedDelivery
open Store.NamedReceipt Store.PublicationRefinement.Joint Issue
open Hydra.WP

/-- Client constructed from the worker sender configuration. -/
public def configured (cfg : Command.Sender) : Call :=
  Grpc.client ⟨cfg.host, cfg.port.toUInt16, cfg.deadlineMs⟩ cfg.maxBytes

variable {file orderFile state : System.FilePath} {stage : Command.Sender → Publish}
  {s t : World} {report : Lean.Json}

private structure LoadedWitness (state : System.FilePath) (stage : Command.Sender → Publish)
    (t : World) (report : Lean.Json) where
  a : System.FilePath
  b : System.FilePath
  cfg : Command.Sender
  o : Order
  x : World
  y : World
  route : Option Command.DirectRoute
  u : World
  picked : Command.sender a b x = .ok (cfg, o) y
  run : Command.run o state true (configured cfg) (stage cfg) route u = .ok report t

private structure AttributedWitness {job : List String} {output source : String} {c : Citation}
    {w : Winner} {target : Target} {receipt : Lean.Json} {o : Order} where
  w_request : w.request = c.request
  w_generation : w.generation = c.generation
  order_eq : o = ⟨target.receiver, target.directory, w.history, w.scope, toString w.request,
    toString w.generation, toString w.offer.operation, toString w.assignment,
    toString w.offer.claimant, w.offer.descriptor, source, receipt⟩
  original : Claim
  held : Claim
  check : o.check = .ok original
  decode : decode w.retained source = .ok held
  path_eq : original.root.path = w.path
  root_eq : held.root = original.root
  rows : ∀ p : String, original.table[p]? = held.table[p]?

private theorem attributed_witness {job : List String} {output source : String} {c : Citation}
    {w : Winner} {target : Target} {receipt : Lean.Json} {o : Order}
    (issued : assemble job output c w target source receipt = .ok o) :
    Nonempty (@AttributedWitness job output source c w target receipt o) := by
  obtain ⟨_, _, _, _, request, generation, _, orderEq, _, _, original, held, _, _, _, _, _, _, _,
    ok, read, _, _, path, root, rows⟩ := attributed issued
  exact ⟨⟨request, generation, orderEq, original, held, ok, read, path, root, rows⟩⟩

private theorem loaded (done : Command.runSender file orderFile state true configured stage s =
    .ok report t) :
    Nonempty (LoadedWitness state stage t report) := by
  unfold Command.runSender at done
  obtain ⟨a, _, _, ha⟩ := EIO.bind_ok done
  obtain ⟨b, _, _, hb⟩ := EIO.bind_ok ha
  obtain ⟨_, _, _, hc⟩ := EIO.bind_ok hb
  dsimp +zetaHave only at hc
  split at hc
  case isFalse => obtain ⟨_, _, err, _⟩ := EIO.bind_ok hc; exact (EIO.throw_ok_absurd err).elim
  obtain ⟨⟨cfg, o⟩, _, picked, he⟩ := EIO.bind_ok hc
  obtain ⟨route, _, _, hf⟩ := EIO.bind_ok he
  dsimp +zetaHave only at hf
  simp only [↓reduceIte] at hf
  exact ⟨⟨a, b, cfg, o, _, _, route, _, picked, hf⟩⟩

open Store.PublicationEvidence

private theorem singleton {claim : Claim} (result : Confirmed claim)
    (view : JobPublication.DestinationObservation Artifact String)
    (coherent : Coherent result.retained.observation.table view.references view.resolve view.accepted)
    {Fact : Type*} (allowed : Demand Fact (Realization.Interpretation String String Artifact))
    (facts : Set Fact) (classify : Artifact → Option String) (drv output : String) :
    (fun _ => claim.root) ∈ JobPublication.directResults allowed classify drv []
        {output} view facts ↔
      ∃ i ∈ allowed facts, i.output drv output = some claim.root := by
  have usable := checkClosure_sound result.retained.observation.checked coherent
  rw [result.roots] at usable
  have roots : Set.range (fun _ : ↥({output} : Set String) => claim.root) =
      {root | root ∈ #[claim.root]} := by
    ext
    simp
  rw [JobPublication.mem_directResults_iff, roots, ← AddressedClosure.usable_iff_exists_closed_subset]
  rw [and_iff_left usable]
  simp [Realization.Interpretation.resolveChain_nil]

/-- Supply a protected issuance matching the loaded order. The saved ACK must
belong to this event. The peer implication requires the paired payload and
the view must interpret the receiving capture made by that handler. -/
public theorem checked_sender {Fact : Type*}
    (allowed : Demand Fact (Realization.Interpretation String String Artifact))
    (facts : Set Fact) (classify : Artifact → Option String)
    (done : Command.runSender file orderFile state true configured stage s = .ok report t) :
    ∃ a b cfg o x y route u, Command.sender a b x = .ok (cfg, o) y ∧
      Command.run o state true (configured cfg) (stage cfg) route u = .ok report t ∧
      ∀ (q : Publication.Query) (e : Publication.Entry) (reference : String),
        Publication.Subscriber.Issued q e →
        Publication.bindEntry q e = some (o, reference) →
        ∃ prior ref i j nonce k, let req : Request := ⟨o, nonce, .observe ref⟩
          ReadConfirmation o route state prior i j ∧ o.checkReport prior = .ok ref ∧
          configured cfg req k = .ok ⟨req, .confirmed report⟩ t ∧
          o.checkReport report = .ok ref ∧ (prior = e.first → ref = reference) ∧
          ∀ {registry : Store.Retention.Registry} {transfer : Transfer}
              {peer : Call} {l m r z : World},
            Receiver.openCallWith o registry transfer l = .ok peer m →
            Grpc.handle cfg.maxBytes peer (Grpc.encodeRequest req) r =
              .ok (Grpc.encodeReply ⟨req, .confirmed report⟩, .ok) z →
            ∃ (claim : Claim) (result : Confirmed claim) (f g h : World),
              o.check = .ok claim ∧ claim.root.path = e.winner.path ∧
              registry.directory.toString = e.issued.request.directory ∧
              registry.destination = claim.destination ∧
              observe claim registry ref f = .ok result g ∧
              VerifiedRead registry (Handoff.answer result).tag result.retained h ∧
              ∀ view : JobPublication.DestinationObservation Artifact String,
                Coherent result.retained.observation.table view.references view.resolve view.accepted →
                ((fun _ => claim.root) ∈ JobPublication.directResults allowed classify
                    q.citation.derivation [] {q.selection.output} view facts ↔
                  ∃ i ∈ allowed facts, i.output q.citation.derivation q.selection.output =
                    some claim.root) := by
  obtain ⟨⟨a, b, cfg, o, x, y, route, u, picked, run⟩⟩ := loaded done
  refine ⟨a, b, cfg, o, x, y, route, u, picked, run, ?_⟩
  intro q e reference issued matched
  obtain ⟨_, _, _, _, _, same, _, _, _, _, assembled, _, first⟩ :=
    Publication.bindEntry_iff.mp matched
  obtain ⟨_, _, _, _, _, _, _, _, _, _, winner⟩ := issued
  obtain ⟨attr⟩ := attributed_witness assembled
  have key : q.winner.key = ⟨q.citation.request, q.citation.generation⟩ := by
    rw [same]
    simp [Publication.handle, attr.w_request, attr.w_generation]
  rw [key] at winner
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, held, prior, ref, i, j, nonce, k, _, _, _, _, _, _, path, read, checked,
    accepted, _, rest⟩ := Grpc.restart_reads winner assembled run
  obtain ⟨reply, _, handler⟩ := rest
  refine ⟨prior, ref, i, j, nonce, k, read, checked, reply, accepted, ?_, ?_⟩
  · intro saved
    rw [saved, first] at checked
    cases checked
    rfl
  intro registry transfer peer l m r z opened paired
  obtain ⟨_, _, claim, _, _, _, checked, _, directory, destination, result, f, g, h, observed, _, _, roots, _, verified⟩ :=
    handler opened paired
  have eq : claim.root = held.root := by simpa using result.roots.symm.trans roots
  refine ⟨claim, result, f, g, h, checked, by rw [eq, path], directory, destination,
    observed, verified, ?_⟩
  exact fun view coherent => singleton result view coherent allowed facts classify _ _

open Protocol.NamedDelivery (Routed)

private theorem paired_publication {Fact : Type*} {cfg : Command.Sender}
    {job output citation winner target source receipt o} {nonce action}
    (allowed : Demand Fact (Realization.Interpretation String String Artifact))
    (facts : Set Fact) (classify : Artifact → Option String)
    (assembled : assemble job output citation winner target source receipt = .ok o)
    (preflight : ∃ seen, Grpc.Decoded cfg.maxBytes ⟨o, nonce, action⟩ seen)
    (decoded : let req : Request := ⟨o, nonce, action⟩
      Grpc.decodeReply cfg.maxBytes req (Grpc.encodeReply ⟨req, .confirmed report⟩) =
      some ⟨req, .confirmed report⟩) :
    let req : Request := ⟨o, nonce, action⟩
    ∀ {registry : Store.Retention.Registry} {transfer : Transfer}
        {peer : Call} {l m r z : World},
      Receiver.openCallWith o registry transfer l = .ok peer m →
      Grpc.handle cfg.maxBytes peer (Grpc.encodeRequest req) r =
        .ok (Grpc.encodeReply ⟨req, .confirmed report⟩, .ok) z →
      ∃ seen actual held claim, Grpc.Decoded cfg.maxBytes req seen ∧
        peer seen r = .ok ⟨seen, .confirmed actual⟩ z ∧
        (report == actual) = true ∧ decode winner.retained source = .ok held ∧
        o.check = .ok claim ∧ claim.root = held.root ∧ claim.root.path = winner.path ∧
        registry.directory.toString = target.directory ∧
        registry.destination = claim.destination ∧
        ∃ (result : Confirmed claim) (h : World), encode result.retained = .ok actual ∧
          (∀ p : String, held.table[p]? = result.retained.observation.table[p]?) ∧
          VerifiedRead registry (Handoff.answer result).tag result.retained h ∧
          ∀ view, Interprets registry (Handoff.answer result).tag result.retained h view →
            ((fun _ => claim.root) ∈ JobPublication.directResults allowed classify
                citation.derivation [] {output} view facts ↔
              ∃ i ∈ allowed facts, i.output citation.derivation output =
                some claim.root) := by
  intro req registry transfer peer l m r z opened paired
  obtain ⟨seen, request⟩ := preflight
  obtain ⟨echo, actual, call, _, equal⟩ := Grpc.handled request.1 paired decoded
  obtain ⟨rfl, _, _, claim, valid, dest, dir, result, encoding, _, _, _, h, captured⟩ :=
    Receiver.openCallWith_confirmed opened call
  obtain ⟨attr⟩ := attributed_witness assembled
  have eq := Except.ok.inj (valid.symm.trans attr.check)
  rw [← result.roots] at captured
  refine ⟨_, actual, attr.held, claim, request, call, equal, attr.decode, valid,
    by rw [eq, attr.root_eq], by rw [eq, attr.path_eq], by rw [dir, attr.order_eq], dest, result,
    h, encoding, fun p => (attr.rows p).symm.trans (eq ▸ result.metadata_eq p), retained_read captured, ?_⟩
  intro view meaning
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, verify, last, sameRows⟩ := capture_calls captured
  obtain ⟨registered, trusted⟩ := meaning _ _ _ _ verify last
  exact singleton result view (verified_rows sameRows registered trusted) allowed facts classify _ _

/-- Fresh and resumed deliveries select a terminal call under the ACK lock.
Publication additionally requires the protected event actually loaded by
this command, the original worker read and the paired receiving handler. -/
public theorem delivered_sender {Fact : Type*}
    (allowed : Demand Fact (Realization.Interpretation String String Artifact))
    (facts : Set Fact) (classify : Artifact → Option String)
    (done : Command.runSender file orderFile state false configured stage s = .ok report t) :
    ∃ a b cfg o x y route event first expected u v w,
      Command.sender a b x = .ok (cfg, o) y ∧ LoadedIssuance b event ∧
      (∀ saved, event = some saved → Companion state saved) ∧
      deliver o expected (configured cfg) (stage cfg) u = .ok report v ∧
      Confirmation o state route expected first report u v w ∧
      ∃ action nonce k, let req : Request := ⟨o, nonce, action⟩
        (∃ phase, Routed expected phase action) ∧
        configured cfg req k = .ok ⟨req, .confirmed report⟩ v ∧
        (event ≠ none → ∃ e : Publication.Entry,
          event = some ⟨e.issued, some e.winner, e.registration?⟩ ∧ first = e.first ∧
          e.registration?.isSome = true ∧
          ∀ (q : Publication.Query) (reference : String),
          Publication.Subscriber.Issued q e → q.workerPath = some e.winner.path →
          Publication.bindEntry q e = some (o, reference) →
          Publication.Subscriber.DispatchRead q e.winner.path ∧
          o.checkReport report = .ok reference ∧
          ((expected = none ∧ report = e.first) ∨ expected = some reference) ∧
          ∀ {registry : Store.Retention.Registry} {transfer : Transfer}
              {peer : Call} {l m r z : World},
            Receiver.openCallWith o registry transfer l = .ok peer m →
            Grpc.handle cfg.maxBytes peer (Grpc.encodeRequest req) r =
              .ok (Grpc.encodeReply ⟨req, .confirmed report⟩, .ok) z →
            ∃ seen actual held claim, Grpc.Decoded cfg.maxBytes req seen ∧
              peer seen r = .ok ⟨seen, .confirmed actual⟩ z ∧
              (report == actual) = true ∧ decode e.winner.retained e.issued.request.source = .ok held ∧
              o.check = .ok claim ∧ claim.root = held.root ∧ claim.root.path = e.winner.path ∧
              registry.directory.toString = e.issued.request.directory ∧
              registry.destination = claim.destination ∧
              ∃ (result : Confirmed claim) (h : World), encode result.retained = .ok actual ∧
                (∀ p : String, held.table[p]? = result.retained.observation.table[p]?) ∧
                VerifiedRead registry (Handoff.answer result).tag result.retained h ∧
                ∀ view, Interprets registry (Handoff.answer result).tag result.retained h view →
                  ((fun _ => claim.root) ∈ JobPublication.directResults allowed classify
                      q.citation.derivation [] {q.selection.output} view facts ↔
                    ∃ i ∈ allowed facts, i.output q.citation.derivation q.selection.output =
                      some claim.root)) := by
  obtain ⟨a, b, cfg, o, x, y, route, event, first, expected, u, v, w,
    loaded, input, index, sent, ack⟩ := Issue.sent done
  obtain ⟨action, nonce, echo, k, called, phase⟩ := confirmed_call sent
  obtain ⟨same, _, decoded⟩ := Grpc.client_received called
  change echo = _ at same
  subst echo
  refine ⟨a, b, cfg, o, x, y, route, event, first, expected, u, v, w,
    loaded, input, index, sent, ack, action, nonce, k, phase, called, ?_⟩
  intro indexed
  obtain ⟨e, selected, recorded, registered⟩ := input.entry indexed first
  refine ⟨e, selected, recorded.symm, registered, ?_⟩
  intro q reference issued picked bound
  obtain ⟨_, _, _, _, _, _, _, _, _, _, assembled, _, stored⟩ := Publication.bindEntry_iff.mp bound
  rw [recorded] at stored
  obtain ⟨_, ref, _, _, _, _, checked, pinned, _⟩ := delivered_report assembled sent
  have history := ack.reference stored
  refine ⟨issued.dispatch bound picked, ?_, ?_, ?_⟩
  · rcases history with ⟨_, rfl⟩ | known
    · exact stored
    · rwa [← pinned reference known] at checked
  · exact history.imp (fun h => ⟨h.1, h.2.symm.trans recorded.symm⟩) id
  exact paired_publication (cfg := cfg) (nonce := nonce) (action := action)
    allowed facts classify assembled (Grpc.client_decoded called) decoded

/-- Relate a first direct export to a sender using that export. The caller
identifies the original issuing occurrence, protects the export and ACK
history, authenticates both reads and pairs the confirming client call
with its receiving handler. The order alone omits the submission token. -/
public theorem direct_sender {Fact : Type*}
    (allowed : Demand Fact (Realization.Interpretation String String Artifact))
    (facts : Set Fact) (classify : Artifact → Option String)
    {destination request receipt readers} {i j : World}
    (issued : Direct.run destination request receipt readers i = .ok () j)
    (done : Command.runSender file orderFile state false configured stage s = .ok report t) :
    ∃ a b cfg o x y route event first expected u v w,
      Command.sender a b x = .ok (cfg, o) y ∧ LoadedIssuance b event ∧
      deliver o expected (configured cfg) (stage cfg) u = .ok report v ∧
      Confirmation o state route expected first report u v w ∧
      ∃ action nonce k, let req : Request := ⟨o, nonce, action⟩
        (∃ phase, Routed expected phase action) ∧
        configured cfg req k = .ok ⟨req, .confirmed report⟩ v ∧
        ∃ before after present,
          Command.regular (destination.toString ++ ".direct") before = .ok present after ∧
          (present = false → ∃ q offers registration winner original,
            Direct.Export destination request receipt readers q offers registration winner original after ∧
            q.grant.operation = winner.offer.operation ∧ q.grant.assignment = winner.assignment ∧
            winner.offer ∈ offers ∧ winner.path = q.expectedPath ∧
            original.receiver = request.receiver ∧ original.directory = request.directory ∧
            original.source = request.source ∧ original.receipt = receipt ∧
            (b = destination → o = original → event = none →
              ∃ reference, o.checkReport first = .ok reference ∧ o.checkReport report = .ok reference ∧
              ((expected = none ∧ first = report) ∨ expected = some reference) ∧
              ∀ {registry : Store.Retention.Registry} {transfer : Transfer}
                  {peer : Call} {l m r z : World},
                Receiver.openCallWith o registry transfer l = .ok peer m →
                Grpc.handle cfg.maxBytes peer (Grpc.encodeRequest req) r =
                  .ok (Grpc.encodeReply ⟨req, .confirmed report⟩, .ok) z →
                ∃ seen actual held claim, Grpc.Decoded cfg.maxBytes req seen ∧
                  peer seen r = .ok ⟨seen, .confirmed actual⟩ z ∧
                  (report == actual) = true ∧ decode winner.retained request.source = .ok held ∧
                  o.check = .ok claim ∧ claim.root = held.root ∧ claim.root.path = winner.path ∧
                  registry.directory.toString = request.directory ∧
                  registry.destination = claim.destination ∧
                  ∃ (result : Confirmed claim) (h : World), encode result.retained = .ok actual ∧
                    (∀ p : String, held.table[p]? = result.retained.observation.table[p]?) ∧
                    VerifiedRead registry (Handoff.answer result).tag result.retained h ∧
                    ∀ view, Interprets registry (Handoff.answer result).tag result.retained h view →
                      ((fun _ => claim.root) ∈ JobPublication.directResults allowed classify
                          q.build.derivationPath [] {q.build.outputName} view facts ↔
                        ∃ i ∈ allowed facts, i.output q.build.derivationPath q.build.outputName =
                          some claim.root))) := by
  obtain ⟨a, b, cfg, o, x, y, route, event, first, expected, u, v, w,
    loaded, input, _, sent, ack⟩ := Issue.sent done
  obtain ⟨action, nonce, echo, k, called, phase⟩ := confirmed_call sent
  obtain ⟨same, _, decoded⟩ := Grpc.client_received called
  change echo = _ at same
  subst echo
  obtain ⟨before, after, present, lookup, initial⟩ := Direct.first_export issued
  refine ⟨a, b, cfg, o, x, y, route, event, first, expected, u, v, w,
    loaded, input, sent, ack, action, nonce, k, phase, called, before, after,
    present, lookup, ?_⟩
  intro fresh
  obtain ⟨q, offers, registration, winner, original, exported⟩ := initial fresh
  obtain ⟨operation, assignment, _, offer, path, receiver, directory, source, evidence,
    citation, _, drv, assembled⟩ := exported.assembled
  refine ⟨q, offers, registration, winner, original, exported, operation, assignment, offer,
    path, receiver, directory, source, evidence, ?_⟩
  rintro rfl rfl rfl
  obtain ⟨_, ref, _, _, _, _, checked, pinned, _⟩ := delivered_report assembled sent
  have stored := ack.first_reference checked pinned
  refine ⟨ref, stored, checked, ack.reference stored, ?_⟩
  rw [← drv]
  exact paired_publication (cfg := cfg) (nonce := nonce) (action := action)
    allowed facts classify assembled (Grpc.client_decoded called) decoded

end Hydra.Controller.NamedDelivery
