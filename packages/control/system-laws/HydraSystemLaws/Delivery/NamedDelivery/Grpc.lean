module

public import HydraDeliveryFiles.NamedDelivery.Command
public import HydraDeliveryFiles.NamedDelivery.Direct.Command
public import HydraDelivery.NamedDelivery.Issue
public import HydraDeliverySQLite.NamedDelivery.Worker
public import HydraDeliveryRpc.NamedDelivery.Grpc
public import HydraDeliveryRpc.NamedDelivery.Archive
public import HydraDeliveryRpcLaws.NamedDelivery.Grpc
public import HydraSystemLaws.Delivery.NamedDelivery.Publication
public import HydraSystemLaws.Delivery.ManagedPublication.Reclaim
public import HydraSystemLaws.Store.PublicationRefinement
public import HydraSystemLaws.Store.PublicationRefinement.Joint
public import HydraDeliveryPostgres.NamedDelivery.Journal.Handoff
public import HydraDeliveryPostgres.NamedDelivery.Journal.Group
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.GroupObservation
public import HydraDeliveryPostgresLaws.NamedDelivery.Journal
public import HydraDeliveryPostgresLaws.NamedDelivery.Managed
public import HydraDeliverySession.Protocol.NamedDelivery
public import HydraDeliveryLaws.Protocol.NamedDelivery
public import HydraStore.PublicationEvidence
public import HydraEvaluationLaws.Execution.JobPublication
public import HydraDeliveryFilesLaws.NamedDelivery.Command
public import HydraDeliverySQLiteLaws.NamedDelivery.Worker
public import HydraFoundationProof.WP
import HydraTransportLaws.Grpc.Unary
import all HydraDeliveryFiles.NamedDelivery.Command
import all HydraDeliveryApi.NamedDelivery.Core
import all HydraDelivery.NamedDelivery.Direct
import all HydraDeliveryFiles.NamedDelivery.Direct.Command
import all HydraDeliveryFiles.NamedDelivery.Files
import all HydraDelivery.NamedDelivery.Issue
import all HydraStoreApi.NamedReceipt.Report
import all HydraDeliveryRpc.NamedDelivery.Grpc
import all HydraDeliveryRpc.NamedDelivery.Archive
import all HydraSystemLaws.Delivery.NamedDelivery.Publication
import all HydraSystemLaws.Delivery.ManagedPublication.Reclaim
import all HydraSystemLaws.Store.PublicationRefinement.Joint
import all HydraDeliveryPostgres.NamedDelivery.Journal.Handoff
import all HydraDeliveryPostgres.NamedDelivery.Journal.Read

/-! Follow issued, direct, and unary gRPC deliveries through pinned
confirmations and paired receiving observations. -/

open Hydra.WP Std.WP

namespace Hydra.Controller.NamedDelivery.Issue

open Lean Store.NamedReceipt

private theorem fields {claim : Claim} {directory ref : String} {json : Json} (ok : Receiver.checkReport claim directory json = .ok ref) :
    json.getObjValAs? String "reference" = .ok ref ∧ ∃ tag, json.getObjValAs? String "tag" = .ok tag ∧ Handoff.matchesReport claim json ref tag = true := by
  simp only [Receiver.checkReport, Handoff.checkBound, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok; grind

variable {job : List String} {output source : String} {c : Citation} {w : Winner} {target : Target} {receipt : Json} {o : Order}

/-- The actual delivery report carries the resolved selected path and
complete held closure. Its decoded reference is the one accepted for
the issued order, including any prior pin. This statement concerns
checked evidence. The receiver must establish its own live observation. -/
public theorem delivered_report {expected : Option String} {call : Call} {publish : Publish} {s t : World} {json : Json}
    (issued : assemble job output c w target source receipt = .ok o) (done : deliver o expected call publish s = .ok json t) :
    ∃ held ref tag, decode w.retained source = .ok held ∧ held.root.path = w.path ∧
      (c.path = none ∨ c.path = some held.root.path) ∧ o.checkReport json = .ok ref ∧
      (∀ r, expected = some r → r = ref) ∧ json.getObjValAs? String "reference" = .ok ref ∧
      json.getObjValAs? String "tag" = .ok tag ∧ Handoff.matchesReport held json ref tag = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, held, _, _, _, _, _, _, cited, checked, observed, _, _, path, root, rows⟩ := attributed issued
  obtain ⟨_, a, prepared, rfl, _⟩ := Protocol.NamedDelivery.delivered done
  obtain ⟨rfl, _, claim, pinned, _⟩ := confirmed prepared a; cases checked.symm.trans claim
  obtain ⟨reference, tag, label, wire⟩ := fields a.valid
  have entries := (Std.TreeMap.Equiv.of_forall_constGet?_eq rows).toList_eq
  refine ⟨held, a.reference, tag, observed, by rw [root, path], by rw [root, path]; exact cited,
    by simpa only [Order.checkReport, claim, bind, Except.bind] using a.valid,
    pinned, reference, label, by simpa only [Handoff.matchesReport, report, root, entries] using wire⟩

/-- A pending retry of an issued order commits a report matching the
retained closure. The same report permits a later local skip. Persistence
of the callback's input is an independent filesystem obligation. -/
public theorem reconciled_report {call : Call} {publish : Publish} {commit : Json → IO Unit} {s t : World}
    (issued : assemble job output c w target source receipt = .ok o)
    (done : Command.retry o none call publish commit s = .ok .confirmed t) :
    ∃ held json ref tag u, decode w.retained source = .ok held ∧ held.root.path = w.path ∧
      Handoff.matchesReport held json ref tag = true ∧ commit json u = .ok () t ∧
      ∀ later stage write, Command.retry o (some json) later stage write = pure .skipped := by
  obtain ⟨_, report, u, returned, committed⟩ := Command.retry_pending done
  obtain ⟨held, ref, tag, read, path, _, checked, _, _, _, agrees⟩ := delivered_report issued returned
  exact ⟨held, report, ref, tag, u, read, path, agrees, committed, fun later stage write => Command.retry_saved o later stage write checked⟩

/-- Rechecking the first report supplies the pin used in recovery.
Even with different callbacks, both successful reports describe the
same held closure under one reference. The tags can differ. -/
public theorem pinned_retry {call call' : Call} {publish publish' : Publish} {s t u v : World} {first later : Json}
    (issued : assemble job output c w target source receipt = .ok o)
    (start : deliver o none call publish s = .ok first t)
    (retry : deliver o (o.checkReport first).toOption call' publish' u = .ok later v) :
    ∃ held ref a b, decode w.retained source = .ok held ∧
      first.getObjValAs? String "reference" = .ok ref ∧ later.getObjValAs? String "reference" = .ok ref ∧
      Handoff.matchesReport held first ref a = true ∧ Handoff.matchesReport held later ref b = true := by
  obtain ⟨held, ref, a, read, _, _, saved, _, before, _, old⟩ := delivered_report issued start; rw [saved] at retry
  obtain ⟨other, next, b, check, _, _, _, pin, after, _, new⟩ := delivered_report issued retry
  cases pin ref rfl; rw [read] at check; cases check; exact ⟨held, ref, a, b, read, before, after, old, new⟩

/-- The assembly check compares job names, but a substituted name on
both sides produces the same order. Preserve the trusted citation. -/
public theorem substitute_job (replacement : List String) (issued : assemble job output c w target source receipt = .ok o) :
    assemble replacement output {c with job := replacement} w target source receipt = .ok o := by
  have h := (attributed issued).1; unfold assemble assembleChecked at issued ⊢; simpa only [h, true_and, eq_self] using issued

open Protocol.NamedDelivery in
/-- The terminal confirmation came from the phase permitted by the
existing pin, or from Probe or Install on an unconfirmed delivery. -/
public theorem confirmed_call {expected : Option String} {call : Call} {publish : Publish} {s t : World} {json : Json}
    (done : deliver o expected call publish s = .ok json t) :
    ∃ action nonce echo u, call ⟨o, nonce, action⟩ u = .ok ⟨echo, .confirmed json⟩ t ∧ ∃ phase, Routed expected phase action := by
  obtain ⟨session, ack, _, rfl, order, pin, history⟩ := delivered done
  have ⟨_, _, step⟩ : ∃ phase u, Exchange phase (session.send call phase) (.confirmed ack) u t := by
    unfold Conversation at history; split at history
    · exact ⟨.observe, _, history⟩
    · rcases history with direct | ⟨_, v, _, _, installed⟩; exact ⟨.probe, _, direct⟩; exact ⟨.install, v, installed⟩
  obtain ⟨action, nonce, ⟨echo, outcome⟩, u, routed, actual, accepted, _⟩ := send_origin step
  cases accepted; rw [order] at actual; rw [pin] at routed; exact ⟨action, nonce, echo, u, exchange_iff.mp actual, _, routed⟩

open Store.PublicationRefinement.Joint in
/-- Shared worker-read, dispatch-selection, and assembled-order witness. -/
public abbrev WorkerDispatchWin {id : NamedRealizationConsumer.Identity} (job : List String)
    (output source : String) (c : Citation) (w : Winner) (target : Target) (receipt : Json) (o : Order)
    (sqlite database : System.FilePath) (claimant : UInt64) (ledger : NamedRealizationConsumer.Ledger id)
    (boundary : Agent.ExecutionAuthority.ManagedExecution UInt64 UInt64 String Store.Realization.Bundle)
    (worker : Store.Retention.Registry) : Prop :=
  c.job = job ∧ c.output = output ∧ c.history = id.history ∧ c.scope = id.scope ∧ w.offer ∈ c.offers ∧
  ∃ lineage dispatch identity built u v z,
    ledger.store.authority.lineage = some lineage ∧
    Completion.ResourceReservedSQLite.successfulDispatch sqlite database lineage id.scope ⟨c.request, c.generation⟩ u = .ok (some dispatch) v ∧
    NamedRetention.selection ledger boundary worker ⟨⟨c.request, c.generation⟩, dispatch.operation, ⟨claimant, none, dispatch.descriptor⟩⟩ v =
      .ok (identity, dispatch.assignment, built) z ∧
    dispatch.claimant = claimant ∧ built.outputName = output ∧ built.outputPath = w.path ∧
    o = ⟨target.receiver, target.directory, id.history, id.scope, toString c.request, toString c.generation,
      toString dispatch.operation, toString dispatch.assignment, toString claimant, dispatch.descriptor, source, receipt⟩

open Store.PublicationRefinement.Joint in
/-- Retained worker observation decoded at `source` for an issued selection. -/
public abbrev WorkerRetainedWin {id : NamedRealizationConsumer.Identity} (c : Citation) (w : Winner)
    (source : String) (worker : Store.Retention.Registry) (current : Store.Retention.Retained) (tag : String) (x : World) (held : Claim) : Prop :=
  current.handle.reference = source.toUTF8 ∧ current.handle.key = NamedRetention.retentionKey id ⟨c.request, c.generation⟩ ∧
  current.observation.roots.map (·.path) = #[w.path] ∧ VerifiedRead worker tag current x ∧
  encode current = .ok w.retained ∧ decode w.retained source = .ok held ∧ held.root.path = w.path

open Store.PublicationRefinement.Joint in
private theorem worker_win {id sqlite database claimant ledger boundary worker p q}
    (winner : SQLite.Worker.read (id := id) sqlite database claimant ledger boundary worker ⟨c.request, c.generation⟩ source p = .ok w q)
    (issued : assemble job output c w target source receipt = .ok o) :
    WorkerDispatchWin job output source c w target receipt o sqlite database claimant ledger boundary worker ∧
    ∃ (current : Store.Retention.Retained) (tag : String) (x : World) (original held : Claim),
      WorkerRetainedWin (id := id) c w source worker current tag x held ∧ o.check = .ok original ∧ original.root = held.root ∧
      original.source.reference = source.toUTF8 ∧ (∀ path : String, held.table[path]? = original.table[path]?) := by
  obtain ⟨lineage, dispatch, identity, built, _, current, _, _, _, _, _, origin, _, success, selection, _, seen, _, owner, won, encoded, canonical, key, roots⟩ :=
    SQLite.Worker.read_winner winner
  obtain ⟨_, _, x, first⟩ := Handoff.active_capture seen
  obtain ⟨name, out, history, scope, _, _, member, order, _, _, original, held, _, _, _, _, _, chosen, _, checked, observed, cited, _, path, root, rows⟩ := attributed issued
  rw [won] at history scope chosen
  exact ⟨⟨name, out, history.symm, scope.symm, member, lineage, dispatch, identity, built, _, _, _, origin, success, selection, owner, chosen, by rw [won], by rw [order, won]⟩,
    current, _, x, original, held, ⟨canonical, key, by rw [won]; exact roots, retained_read first, encoded, observed, by rw [root, path]⟩,
    checked, root.symm, original.canonical.trans (congrArg String.toUTF8 cited), fun p => (rows p).symm⟩

open Store.PublicationRefinement.Joint in
/-- With the actual worker reader and the locally provisioned receiver, the
issued order follows a successful dispatch and reaches a verified receiving
read. These two reads need not overlap. The citation and the provenance of
the databases and registries are supplied by the caller. -/
public theorem delivered_reads {id : NamedRealizationConsumer.Identity}
    {sqlite database : System.FilePath} {claimant : UInt64} {ledger : NamedRealizationConsumer.Ledger id}
    {boundary : Agent.ExecutionAuthority.ManagedExecution UInt64 UInt64 String Store.Realization.Bundle}
    {worker registry : Store.Retention.Registry} {transfer : Transfer}
    {expected : Option String} {call : Call} {publish : Publish} {p q a b s t : World} {json : Json}
    (winner : SQLite.Worker.read sqlite database claimant ledger boundary worker ⟨c.request, c.generation⟩ source p = .ok w q)
    (issued : assemble job output c w target source receipt = .ok o)
    (opened : Receiver.openCallWith o registry transfer a = .ok call b) (done : deliver o expected call publish s = .ok json t) :
    WorkerDispatchWin job output source c w target receipt o sqlite database claimant ledger boundary worker ∧
    ∃ (current : Store.Retention.Retained) (tag : String) (x : World) (held claim : Claim) (result : Confirmed claim) (y : World),
      WorkerRetainedWin (id := id) c w source worker current tag x held ∧
      o.check = .ok claim ∧ registry.directory.toString = target.directory ∧ registry.destination = claim.destination ∧
      encode result.retained = .ok json ∧ result.retained.observation.roots = #[held.root] ∧
      (∀ path : String, held.table[path]? = result.retained.observation.table[path]?) ∧
      VerifiedRead registry (Handoff.answer result).tag result.retained y := by
  obtain ⟨win, current, tag, x, original, held, ret, checked, root, _, rows⟩ := worker_win winner issued
  obtain ⟨_, _, _, _, accepted, _⟩ := confirmed_call done
  obtain ⟨_, _, _, claim, selected, dest, dir, result, report, _, _, _, y, cap⟩ := Receiver.openCallWith_confirmed opened accepted
  cases Except.ok.inj (selected.symm.trans checked); obtain ⟨_, _, _, _, _, _, _, order, _⟩ := attributed issued
  refine ⟨win, current, tag, x, held, original, result, y, ret, checked, by rw [dir, order], dest, report, by rw [← root, result.roots],
    fun address => (rows address).trans (result.metadata_eq address), by apply retained_read; rw [result.roots]; exact cap⟩

/-- The restarted sender read an order comparing equal to this one and a
specific prior report from the protected state. File provenance is external. -/
public def ReadConfirmation (o : Order) (route : Option Command.DirectRoute) (state : System.FilePath) (report : Json) (s t : World) : Prop :=
  ∃ prior : Command.Record, Command.readExact state s = .ok prior t ∧
    (prior.order == o) = true ∧ (prior.directRoute? == route) = true ∧ prior.report = some report

open Command in
private theorem recover_ok {route : Option DirectRoute} {state : System.FilePath} {s t : World} {reference : String}
    (ok : recover o state route s = .ok (some reference) t) :
    ∃ prior, ReadConfirmation o route state prior s t ∧ o.checkReport prior = .ok reference := by
  apply Triple.of_ok ok; unfold recover; set_option experimental.vcgen true in vcgen
  · exact absurd ‹none = some reference› (by simp)
  · cases Option.some.inj ‹some _ = some reference›; subst_vars
    exact ⟨_, ⟨_, ‹readExact state s = _›, ‹(_ == o) = true›, ‹(_ == route) = true›, ‹_ = some _›⟩, ‹Order.checkReport _ _ = .ok reference›⟩

/-- Observing after restart uses exactly the previously confirmed reference.
There is no unpinned delivery on this path. -/
public theorem restart_pinned {route : Option Command.DirectRoute} {state : System.FilePath} {call : Call} {publish : Publish}
    {s t : World} {json : Json} (ok : Command.run o state true call publish route s = .ok json t) :
    ∃ prior reference a b, ReadConfirmation o route state prior a b ∧ o.checkReport prior = .ok reference ∧
      deliver o (some reference) call publish b = .ok json t := by
  apply Triple.of_ok ok; unfold Command.run; set_option experimental.vcgen true in vcgen; simp_all
  obtain ⟨prior, read, valid⟩ := recover_ok ‹Command.recover o state route _ = _›; exact ⟨prior, _, _, _, read, valid, by assumption⟩

open Command in
private theorem withLock_ok {path : System.FilePath} {α : Type} {x : IO α} {a : α} {s t : World}
    (ok : withLock path x s = .ok a t) : ∃ u v, x u = .ok a v := by
  apply Triple.of_ok ok; unfold withLock discard; simp only [IO.FS.withFile_eq]; set_option experimental.vcgen true in (vcgen; simp_all); exact ⟨_, _, by assumption⟩

open Command in
/-- The companion was compared under the lock or first saved before an
ACK existed. JSON comparison is the command’s actual test. -/
public def Companion (state : System.FilePath) (event : Issuance.Stored) : Prop :=
  (∃ prior : Issuance.Stored, ∃ u v, readExact (publicationPath state) u = .ok prior v ∧ (toJson prior == toJson event) = true) ∨
  ∃ u v, save (publicationPath state) event u = .ok () v

open Command in
/-- A pending or absent ACK receives its first confirmation. An existing
confirmation pins a reference and the sender leaves that report in place. -/
public def Confirmation (o : Order) (state : System.FilePath) (route : Option DirectRoute)
    (expected : Option String) (first report : Json) (u v w : World) : Prop :=
  (expected = none ∧ first = report ∧ save state (Record.mk o (some report) route) v = .ok () w) ∨
  (∃ reference a, expected = some reference ∧ ReadConfirmation o route state first a u ∧ o.checkReport first = .ok reference ∧ v = w)

open Command in
private theorem started {state : System.FilePath} {route : Option DirectRoute}
    {event : Option Issuance.Stored} {call : Call} {stage : Publish} {s t : World} {report : Json}
    (done : start o state event route call stage s = .ok report t) :
    (∀ saved, event = some saved → Companion state saved) ∧
    ∃ first expected u v w, deliver o expected call stage u = .ok report v ∧
      Confirmation o state route expected first report u v w := by
  unfold start at done; obtain ⟨_, w, body⟩ := withLock_ok done
  suffices h : ∃ first expected u v w, (∀ saved, event = some saved → Companion state saved) ∧
      deliver o expected call stage u = .ok report v ∧ Confirmation o state route expected first report u v w from
    ⟨h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1, _, _, _, _, _, h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2⟩
  apply Triple.of_ok body; cases event <;> (
    set_option experimental.vcgen true in vcgen
    all_goals (try cases ‹Option String›)
    all_goals (subst_vars; try contradiction)
    all_goals first
      | (obtain ⟨first, rec, checked⟩ := recover_ok ‹recover o state route _ = _›; refine ⟨_, _, _, _, _, ?_, by assumption, .inr ⟨_, _, rfl, rec, checked, rfl⟩⟩)
      | refine ⟨_, _, _, _, _, ?_, by assumption, .inl ⟨rfl, rfl, by assumption⟩⟩)
  all_goals (rintro _ h; cases h)
  all_goals first | exact .inr ⟨_, _, by assumption⟩ | exact .inl ⟨_, _, _, by assumption, by assumption⟩

/-- A pinned replay uses the reference checked in the first report. -/
public theorem Confirmation.reference {state route expected first report u v w ref}
    (ack : Confirmation o state route expected first report u v w) (stored : o.checkReport first = .ok ref) :
    (expected = none ∧ first = report) ∨ expected = some ref := by
  rcases ack with ⟨fresh, eq, _⟩ | ⟨r, _, pinned, _, valid, _⟩; · exact .inl ⟨fresh, eq⟩
  rw [stored] at valid; cases valid; exact .inr pinned

/-- Recover the first checked reference from the returned confirmation
and the session’s requirement to respect an existing pin. -/
public theorem Confirmation.first_reference {state route expected first report u v w ref}
    (ack : Confirmation o state route expected first report u v w)
    (checked : o.checkReport report = .ok ref) (pinned : ∀ r, expected = some r → r = ref) :
    o.checkReport first = .ok ref := by
  rcases ack with ⟨_, rfl, _⟩ | ⟨_, _, known, _, valid, _⟩; · exact checked
  exact (pinned _ known) ▸ valid

open Command in
/-- Select the exact issuance companion or establish why the command
took the ordinary path. Missing and legacy files confer no authority. -/
public def LoadedIssuance (file : System.FilePath) (event : Option Issuance.Stored) : Prop :=
  let input : System.FilePath := file.toString ++ ".issuance"
  match event with
  | some saved => (∃ a b, readExact input a = .ok saved b) ∧ saved.registration?.isSome = true ∧ ∃ winner, saved.winner? = some winner
  | none => (∃ a b, regular input a = .ok false b) ∨
      ∃ saved : Issuance.Stored, ∃ a b, readExact input a = .ok saved b ∧ (saved.winner?.isSome || saved.registration?.isSome) = false

open Command in
/-- A non-observation sender can also complete an ordinary delivery with
no publication event. If it selected one, it read the companion of the
loaded order and checked or installed that event at the ACK path. -/
public theorem sent {file orderFile state : System.FilePath}
    {call : Sender → Call} {stage : Sender → Publish} {s t : World} {report : Json}
    (done : runSender file orderFile state false call stage s = .ok report t) :
    ∃ a b cfg o x y route event first expected u v w, sender a b x = .ok (cfg, o) y ∧ LoadedIssuance b event ∧
      (∀ saved, event = some saved → Companion state saved) ∧ deliver o expected (call cfg) (stage cfg) u = .ok report v ∧
      Confirmation o state route expected first report u v w := by
  apply Triple.of_ok done; unfold runSender discard
  set_option experimental.vcgen true in vcgen <;> subst_vars <;>
    obtain ⟨index, first, expected, u, v, w, delivered, ack⟩ := started ‹start _ _ _ _ _ _ _ = _›
  · have ⟨reg, winner⟩ : saved.registration?.isSome = true ∧ ∃ win, saved.winner? = some win := by
      obtain ⟨_, _, _, hmap⟩ : ∃ u r v, discard (validateEvent order saved) u = .ok r v := ⟨_, _, _, by assumption⟩
      unfold discard at hmap; obtain ⟨_, _, valid, _⟩ := EIO.bind_ok hmap
      apply Triple.of_ok valid; unfold validateEvent; set_option experimental.vcgen true in vcgen <;> first | assumption | exact ⟨_, ‹_›⟩
    exact ⟨_, _, _, _, _, _, _, some _, _, _, _, _, _, ‹_›, ⟨⟨_, _, ‹_›⟩, reg, winner⟩, index, delivered, ack⟩
  · exact ⟨_, _, _, _, _, _, _, none, _, _, _, _, _, ‹_›, .inr ⟨_, _, _, ‹_›, by simp_all⟩, index, delivered, ack⟩
  · have hf : _ = false := Bool.eq_false_iff.mpr ‹¬ _ = true›
    have hreg := ‹regular { toString := orderFile.toString ++ ".issuance" } _ = .ok _ _›
    rw [hf] at hreg; exact ⟨_, _, _, _, _, _, _, none, _, _, _, _, _, ‹_›, .inl ⟨_, _, hreg⟩, index, delivered, ack⟩

/-- Recover a concrete publication entry in the indexed case. The
command supplies the first report from its ACK transition. -/
public theorem LoadedIssuance.entry {file event} (input : LoadedIssuance file event) (indexed : event ≠ none) (first : Json) :
    ∃ e : Publication.Entry, event = some ⟨e.issued, some e.winner, e.registration?⟩ ∧ e.first = first ∧ e.registration?.isSome = true := by
  cases event with
  | none => contradiction
  | some saved => obtain ⟨_, registered, _, found⟩ := input; exact ⟨⟨saved.toRecord, _, first, saved.registration?⟩, by rw [← found], rfl, registered⟩

open Store.Retention Store.PublicationRefinement.Joint in
/-- For the issued claim, replaying the protected confirmation and rechecking
its answer under the local receiver pins the original receiving reference.
Source release inside the guard matches the worker handle and the provisioned
store selector. A positive reply can repeat an earlier release. This does
not grant permission to release. -/
public theorem restart_release {route : Option Command.DirectRoute} {state : System.FilePath} {call : Call} {publish : Publish}
    {claim : Claim} {registry : Registry} {nix : System.FilePath} {client : Store.Nix.Client}
    {s v : World} {json : Json} {missing : IO.Error}
    (issued : assemble job output c w target source receipt = .ok o) (selected : o.check = .ok claim)
    (done : (do
      let report ← Command.run o state true call publish route
      let (_, authority) ← openLocal nix client claim.source.directory "local" "/nix/store"
      let result ← Handoff.recheck claim registry report
      registry.withRetained claim.key result.retained do unless ← authority.release claim.source do throw missing
      return report : IO Json) s = .ok json v) :
    claim.source.reference = source.toUTF8 ∧
    ∃ prior reference a b t u worker authority held result x y,
      ReadConfirmation o route state prior a b ∧ o.checkReport prior = .ok reference ∧ o.checkReport json = .ok reference ∧
      deliver o (some reference) call publish b = .ok json t ∧
      openLocal nix client claim.source.directory "local" "/nix/store" t = .ok (worker, authority) u ∧
      authority.Provisioned worker client "/nix/store" "local" ∧ Handoff.recheck claim registry json u = .ok result x ∧
      (Handoff.answer result).reference = reference.toUTF8 ∧ decode w.retained source = .ok held ∧ held.root.path = w.path ∧
      result.retained.observation.roots = #[held.root] ∧
      (∀ path : String, held.table[path]? = result.retained.observation.table[path]?) ∧
      VerifiedRead registry (Handoff.answer result).tag result.retained y ∧
      GuardedBy registry claim.key result.retained (RecordedRelease authority claim.source) x v := by
  obtain ⟨report, t, restarted, done⟩ := EIO.bind_ok done; obtain ⟨⟨worker, authority⟩, u, opened, done⟩ := EIO.bind_ok done
  obtain ⟨_, x, fresh, done⟩ := EIO.bind_ok done; obtain ⟨_, _, guarded, final⟩ := EIO.bind_ok done
  obtain ⟨_, rfl⟩ := EIO.pure_ok final; subst report; obtain ⟨prior, reference, a, b, read, before, returned⟩ := restart_pinned restarted
  obtain ⟨_, _, _, _, _, _, checked, pin, field, _⟩ := delivered_report issued returned; cases pin reference rfl
  obtain ⟨saved, result, x, valid, observed, binding, ⟨_, y, capture⟩, guard⟩ := Handoff.recheck_release (by rw [EIO.bind_of_ok _ fresh]; exact guarded)
  have savedField : json.getObjValAs? String "reference" = .ok saved.reference := by
    simp only [Handoff.checkSaved, Handoff.checkBound, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at valid; grind
  have eq := Except.ok.inj (savedField.symm.trans field)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, held, _, _, _, _, _, _, _, order, decoded, canonical, _, path, root, rows⟩ := attributed issued
  cases Except.ok.inj (order.symm.trans selected)
  exact ⟨claim.canonical.trans (congrArg String.toUTF8 canonical), prior, reference, a, b, t, u, worker, authority, held, result, x, y,
    read, before, checked, returned, opened, openLocal_release opened, observed, by rw [binding, ← eq]; exact saved.canonical,
    decoded, by rw [root, path], by rw [root, result.roots], fun p => (rows p).symm.trans (result.metadata_eq p),
    by apply retained_read; rw [result.roots]; exact capture, guard⟩

end Hydra.Controller.NamedDelivery.Issue

namespace Hydra.Controller.NamedDelivery.Direct

open Lean

/-- Save the complete private direct binding, including the original
registration evidence and worker read, at this order’s companion path. -/
public def Saved (destination : System.FilePath) (request : Request)
    (registration : Json) (winner : Issue.Winner) (order : Order) (u v : World) : Prop :=
  Command.save (destination.toString ++ ".direct") (Record.mk request registration winner order) u = .ok () v

/-- The ordered registration and worker calls and the two successful writes
for one first export. Keep the writer and its files protected through use. -/
@[expose] public def Export (destination : System.FilePath) (request : Request) (receipt : Json)
    (readers : Readers) (q : BuildIngress.CheckedExpectation) (offers : Array Issue.Offer)
    (registration : Json) (winner : Issue.Winner) (order : Order) (a : World) : Prop :=
  let id : BuildIngress.Identity := ⟨⟨request.authority, request.history, request.scope⟩, request.token⟩
  let key : Completion.Key := ⟨request.request, request.generation⟩
  let target : Issue.Target := ⟨request.receiver, request.directory⟩
  ∃ b c d e, readers.registration request a = .ok (q, offers, registration) b ∧
    readers.worker request b = .ok winner c ∧ q.identity = id ∧ q.key = key ∧ q.grant.operation = request.operation ∧
    toString q.grant.assignment = request.assignment ∧
    issue q target ⟨id, key, q.build, offers, winner, target, request.source, receipt⟩ = .ok order ∧
    Saved destination request registration winner order c d ∧ Command.save destination order d = .ok () e

/-- Separate the initial write from a retry against a prior binding. -/
public theorem first_export {destination request receipt readers} {s t : World}
    (issued : run destination request receipt readers s = .ok () t) :
    ∃ a b present, Command.regular (destination.toString ++ ".direct") a = .ok present b ∧
      (present = false → ∃ q offers registration winner order, Export destination request receipt readers q offers registration winner order b) := by
  unfold run at issued; split at issued; case isFalse => obtain ⟨_, _, bad, _⟩ := EIO.bind_ok issued; exact (EIO.throw_ok_absurd bad).elim
  obtain ⟨_, _, locked⟩ := Issue.withLock_ok issued; obtain ⟨scheduled, _, _, rest⟩ := EIO.bind_ok locked
  cases scheduled
  · obtain ⟨exported, _, _, rest⟩ := EIO.bind_ok rest; obtain ⟨present, _, checked, rest⟩ := EIO.bind_ok rest
    refine ⟨_, _, present, checked, fun h => ?_⟩; subst h
    cases exported
    · simp only [Bool.false_eq_true, ↓reduceIte] at rest; apply Triple.of_ok rest; set_option experimental.vcgen true in vcgen; subst_vars
      obtain ⟨identity, requestKey, _⟩ := issue_matches ‹issue _ _ _ = Except.ok _›; simp only [Bool.and_eq_true, beq_iff_eq] at *
      rcases ‹((_ = _ ∧ _ = _) ∧ _ = request.operation) ∧ toString _ = request.assignment› with ⟨⟨⟨_, _⟩, hop⟩, hass⟩
      exact ⟨_, _, _, _, _, _, _, _, _, by assumption, by assumption, identity, requestKey, hop, hass, by assumption, by assumption, by assumption⟩
    · obtain ⟨_, _, bad, _⟩ := EIO.bind_ok rest; exact (EIO.throw_ok_absurd bad).elim
  · obtain ⟨_, _, bad, _⟩ := EIO.bind_ok rest; exact (EIO.throw_ok_absurd bad).elim

/-- Recover the scoped direct citation and frozen offer from the exported order. -/
public theorem Export.assembled {destination request receipt readers q offers registration winner order a}
    (issued : Export destination request receipt readers q offers registration winner order a) :
    q.grant.operation = winner.offer.operation ∧ q.grant.assignment = winner.assignment ∧
    q.build.expectedPath = some q.expectedPath ∧ winner.offer ∈ offers ∧
    winner.path = q.expectedPath ∧ order.receiver = request.receiver ∧
    order.directory = request.directory ∧ order.source = request.source ∧ order.receipt = receipt ∧
    ∃ citation : Issue.Citation,
      citation.job = ["hydra.adhoc.v1", request.authority, request.history, request.scope, request.token] ∧
      citation.derivation = q.build.derivationPath ∧
      Issue.assemble citation.job q.build.outputName citation winner ⟨request.receiver, request.directory⟩ request.source receipt = .ok order := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, built, _⟩ := issued; obtain ⟨_, _, _, _, expected, op, assignment, _⟩ := issue_matches built
  let job := ["hydra.adhoc.v1", request.authority, request.history, request.scope, request.token]
  let cit : Issue.Citation := ⟨request.history, request.scope, request.request, request.generation, job, q.build.outputName, q.build.derivationPath, q.build.expectedPath, offers⟩
  unfold issue at built; dsimp only at built; split at built <;> try contradiction
  cases hchk : Issue.assembleChecked job q.build.outputName cit winner ⟨request.receiver, request.directory⟩ request.source receipt with
  | error _ => rw [hchk] at built; cases built
  | ok pair =>
    rw [hchk] at built; dsimp only at built; split at built <;> cases built
    have hasm : Issue.assemble job q.build.outputName cit winner ⟨request.receiver, request.directory⟩ request.source receipt = .ok pair.1 := by unfold Issue.assemble; rw [hchk]; rfl
    obtain ⟨_, _, _, _, _, _, offer, exported, _, _, _, _, _, _, _, _, _, _, path, _⟩ := Issue.attributed hasm
    change q.build.expectedPath = none ∨ q.build.expectedPath = some winner.path at path; rw [expected] at path
    exact ⟨op, assignment, expected, offer, (Option.some.inj (path.resolve_left (by simp))).symm, by rw [exported], by rw [exported], by rw [exported], by rw [exported], cit, rfl, rfl, hasm⟩

end Hydra.Controller.NamedDelivery.Direct

namespace Hydra.Controller.NamedDelivery.Command

open Store

/-- The local source check and process result for one selected order.
A direct copy runs under the registry lock. A cache publisher holds
only the exact source key after a lock-protected handoff. -/
public def Attempted (config : Sender) (nix : System.FilePath) (client : Nix.Client)
    (order : Order) (exit : PublicationExit) (s t : World) : Prop :=
  ∃ claim name work registry authority current u v,
    order.check = .ok claim ∧ Agent.LaunchDescriptor.NamedCapacity.interpret order.descriptor = .ok (name, work) ∧
    work.targetStore = some "local" ∧ work.storeDir = some "/nix/store" ∧
    claim.source.directory = config.directory ∧ order.receiver = config.receiver ∧
    (System.FilePath.mk config.directory).isAbsolute = true ∧ config.directory.contains '\x00' = false ∧
    Retention.openLocal nix client ⟨config.directory⟩ "local" "/nix/store" s = .ok (registry, authority) u ∧
    registry.observeReference order.source.toUTF8 "publish" u = .ok (.retained current) v ∧
    current.handle.reference = order.source.toUTF8 ∧ current.observation.roots = #[claim.root] ∧
    (∀ path : String, current.observation.table[path]? = claim.table[path]?) ∧
    (∃ y, PublicationRefinement.Joint.VerifiedRead registry "publish" current y) ∧
    ((∃ socket, exit = .direct ∧ config.directSocket? = some socket ∧ config.publisher? = none ∧
      validSocket socket = true ∧ current.handle.key = claim.source.key ∧
      Retention.Guarded registry claim.source.key current
        (Nix.Client.copyTo client nix ⟨client.executable, "unix://" ++ socket⟩ claim.root.path) v t) ∨
    (∃ publisher bin, config.directSocket? = none ∧ config.publisher? = some publisher ∧
      (System.FilePath.mk publisher).isAbsolute = true ∧ publisher.contains '\x00' = false ∧
      nix.parent = some bin ∧ current.handle.key = claim.source.key ∧
      Retention.UsedBy registry claim.source.key current (fun a b => ∃ pushed,
        (IO.Process.output {
          cmd := publisher, args := #["push", claim.root.path]
          env := #[("NIX_REMOTE", some client.store), ("PATH", some bin.toString)] } : IO IO.Process.Output)
            a = .ok pushed b ∧ exit = .cache pushed.exitCode) v t))

variable {config : Sender} {nix nixStore : System.FilePath} {order : Order} {s t : World}

public theorem publishAttempt_checked {client : Nix.Client} {exit : PublicationExit}
    (ok : publishAttempt config nix client order s = .ok exit t) : Attempted config nix client order exit s t := by
  apply Triple.of_ok ok; unfold publishAttempt localClaim
  set_option experimental.vcgen true in vcgen <;> subst_vars
  all_goals simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at *
  all_goals
    have hchk : order.check = .ok ‹CheckedOrder›.claim := by unfold Order.check; rw [‹order.validate = _›]; rfl
    rcases ‹Agent.LaunchDescriptor.Expected.targetStore _ = some "local" ∧ _› with ⟨htarget, hstore⟩
    rcases ‹((System.FilePath.isAbsolute _ = true ∧ _) ∧ _) ∧ order.receiver = config.receiver› with ⟨⟨⟨habs, hnul⟩, hdir⟩, hrec⟩
    rcases ‹(_ = order.source.toUTF8 ∧ _) ∧ PublicationEvidence.sameMetadata _ _ = true› with ⟨⟨href, hroots⟩, hmeta⟩
    obtain ⟨_, _, y, capture⟩ := NamedReceipt.Handoff.active_capture ‹Retention.Registry.observeReference _ _ _ _ = _›
    refine ⟨_, _, _, _, _, _, _, _, hchk, Issue.validate_interpret ‹order.validate = _›, htarget, hstore,
      hdir, hrec, habs, hnul, ‹Retention.openLocal _ _ _ _ _ _ = _›, ‹Retention.Registry.observeReference _ _ _ _ = _›,
      href, hroots, fun _ => PublicationEvidence.sameMetadata_lookup hmeta, ⟨y, PublicationRefinement.Joint.retained_read capture⟩, ?_⟩
  · exact .inl ⟨_, rfl, ‹config.directSocket? = some _›, ‹config.publisher? = none ∧ _›.1, ‹config.publisher? = none ∧ _›.2,
      Retention.Registry.withRetained_guarded ‹Retention.Registry.withRetained _ _ _ _ _ = _›⟩
  · obtain ⟨key, used⟩ := Retention.Registry.withUse_checked ‹Retention.Registry.withUse _ _ _ _ _ = _›
    have hsock : config.directSocket? = none := by
      cases hs : config.directSocket? with | none => rfl | some tok => exact absurd hs (‹∀ s, _ = some s → False› tok)
    exact .inr ⟨_, _, hsock, ‹config.publisher? = some _›, ‹System.FilePath.isAbsolute ⟨_⟩ = true ∧ _›.1,
      ‹System.FilePath.isAbsolute ⟨_⟩ = true ∧ _›.2, ‹nix.parent = some _›, key, used.map fun _ _ act => ⟨_, act, rfl⟩⟩

/-- A nonzero child status still records the protected use. It fails
the sender stage even if the child happened to copy every path. -/
public theorem cache_failure {client : Nix.Client} {code : UInt32}
    (ran : publishAttempt config nix client order s = .ok (.cache code) t) (failed : code ≠ 0) :
    Attempted config nix client order (.cache code) s t ∧
    publishFrom config nix client order s = .error (IO.userError "named delivery cache publication failed") t :=
  ⟨publishAttempt_checked ran, by unfold publishFrom; rw [EIO.bind_of_ok _ ran]; simp only [beq_iff_eq, failed, ↓reduceIte]; exact EIO.throw_eq _ t⟩

/-- Successful publication in the production worker's local store. -/
public def Pushed (config : Sender) (nix nixStore : System.FilePath) (order : Order) (s t : World) : Prop :=
  ∃ exit, Attempted config nix ⟨nixStore, "local"⟩ order exit s t ∧ (exit = .direct ∨ exit = .cache 0)

public theorem publish_checked (ok : publish config nix nixStore order s = .ok () t) :
    Pushed config nix nixStore order s t := by
  unfold publish publishFrom at ok; obtain ⟨exit, _, ran, done⟩ := EIO.bind_ok ok
  apply Triple.of_ok done; set_option experimental.vcgen true in vcgen <;> subst_vars
  · exact ⟨_, publishAttempt_checked ran, .inl rfl⟩
  · simp_all; exact ⟨_, publishAttempt_checked ran, .inr rfl⟩

/-- A cold probe followed by a nonzero cache exit ends the delivery at
the publisher's return state, before the installation branch. -/
public theorem delivery_cache_failure {call : Call} {session : Session}
    {getNix getStore : IO System.FilePath} {u a b : World} {code : UInt32}
    (ready : prepare order none = .ok session) (need : session.send call .probe s = .ok .need u)
    (first : getNix u = .ok nix a) (second : getStore a = .ok nixStore b)
    (ran : publishAttempt config nix ⟨nixStore, "local"⟩ order b = .ok (.cache code) t) (failed : code ≠ 0) :
    deliver order none call (fun selected => do
        let nix ← getNix; let nixStore ← getStore; publish config nix nixStore selected) s =
      .error (IO.userError "named delivery cache publication failed") t := by
  have shape : session.order = order ∧ session.expected = none := by unfold prepare at ready; split at ready <;> cases ready; exact ⟨rfl, rfl⟩
  unfold deliver; rw [ready]; refine (EIO.bind_of_ok _ (IO.ofExcept_ok_iff.mpr ⟨rfl, rfl⟩)).trans ?_
  unfold Session.run; rw [shape.1, shape.2]; simp only [perform, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bind_assoc]
  refine (EIO.bind_of_ok _ need).trans ?_; dsimp only; simp only [bind_assoc, publish]
  exact (EIO.bind_of_ok _ first).trans <| (EIO.bind_of_ok _ second).trans <| EIO.bind_of_error _ (cache_failure ran failed).2

open Protocol.NamedDelivery in
/-- With no saved reference, the worker resolves the tool paths and
publishes only on the installation branch of a successful session. -/
public theorem delivered_with_push {call : Call} {json : Lean.Json} {getNix getStore : IO System.FilePath}
    (done : deliver order none call (fun selected => do
        let nix ← getNix; let nixStore ← getStore; publish config nix nixStore selected) s = .ok json t) :
    ∃ (session : Session) (ack : Ack session), prepare order none = .ok session ∧ ack.json = json ∧
      (session.send call .probe s = .ok (.confirmed ack) t ∨
        ∃ u v a b nix nixStore, session.send call .probe s = .ok .need u ∧
          getNix u = .ok nix a ∧ getStore a = .ok nixStore b ∧ Pushed config nix nixStore order b v ∧
          session.send call .install v = .ok (.confirmed ack) t) := by
  obtain ⟨session, ack, prepared, report, selected, pending, conversation⟩ := delivered done
  simp only [Conversation, selected, pending, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, exchange_iff, terminal] at conversation
  rcases conversation with hit | ⟨u, v, need, staged, installed⟩
  · exact ⟨session, ack, prepared, report, .inl hit⟩
  · obtain ⟨nix, a, first, rest⟩ := EIO.bind_ok staged; obtain ⟨nixStore, b, second, pushed⟩ := EIO.bind_ok rest
    exact ⟨session, ack, prepared, report, .inr ⟨u, v, a, b, nix, nixStore, need, first, second, publish_checked pushed, installed⟩⟩

end Hydra.Controller.NamedDelivery.Command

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
  apply Triple.of_ok ok; unfold handle; rw [decoded]; set_option experimental.vcgen true in vcgen
  all_goals cases (Prod.mk.inj ‹(_, _) = (_, _)›).2
  rename_i r _ hcalled _ hdec hpair ht; cases ht; have heq : response = output := (Prod.mk.inj hpair).1
  rw [← heq] at accepted
  cases readback : decodeReply limit q (encodeReply r) with
  | none => rw [readback] at hdec; cases hdec
  | some dec =>
    rw [readback] at hdec; obtain ⟨echo, outcome⟩ := dec
    have eq := same_outcome readback accepted; change outcome = .confirmed report at eq; subst outcome
    rcases r with ⟨echoed, _ | actual | _⟩
    all_goals change ((_ == _) && _ : Bool) = true at hdec; have compared := (Bool.and_eq_true_iff.mp hdec).2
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
  obtain ⟨_, actual, called, bytes, same⟩ := handled decoded ok accepted
  obtain ⟨rfl, agreed, checked, claim, selected, dest, dir, u, v, result, observed, encoded, _, _, _, _, _, _, label, _, y, capture⟩ := Receiver.openCallWith_observe opened action called
  exact ⟨eq_of_beq (Option.filter_eq_some_iff.mp decoded).2, (decodeReply_exact accepted).2.1, agreed, checked, actual, claim, called, bytes, same,
    selected, dest, dir, result, u, v, y, observed, encoded, result.roots, result.metadata_eq, by rw [label]; exact retained_read capture⟩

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
  apply Triple.of_ok returned; unfold client
  set_option experimental.vcgen true in vcgen <;> cases ‹_ = reply›
  · exact (decodeReply_exact ‹decodeReply limit q _ = some reply›).1
  · rename_i hcall _ _ _ _ _ hdec _; rw [Hydra.Transport.Grpc.UnaryEndpoint.callBodyBefore_eq] at hcall
    obtain ⟨_, rfl, _⟩ := decodeReply_exact hdec; exact ⟨_, _, _, hcall⟩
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
  apply Triple.of_ok returned; unfold client; set_option experimental.vcgen true in vcgen
  have hbeq : (decodeRequest limit (encodeRequest q) == some q) = true := by assumption
  cases decoded : decodeRequest limit (encodeRequest q) with
  | none => rw [decoded] at hbeq; cases hbeq
  | some actual =>
    rw [decoded] at hbeq; have canonical := (Option.filter_eq_some_iff.mp decoded).2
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
    (opened : Receiver.openCall order registry origin a = .ok call b) (also : Receiver.openCall order remote source c = .ok peer d)
    (direct : call q s = .ok ⟨echoed, .confirmed report⟩ t) (returned : client endpoint limit q i = .ok ⟨echo, .confirmed reply⟩ j)
    (decoded : decodeRequest limit (encodeRequest q) = some q)
    (paired : handle limit peer (encodeRequest q) x = .ok (encodeReply ⟨echo, .confirmed reply⟩, .ok) y) :
    echoed = q ∧ echo = q ∧ ∃ actual claim, peer q x = .ok ⟨q, .confirmed actual⟩ y ∧
      Received endpoint limit q (encodeReply ⟨q, .confirmed actual⟩) ∧ (reply == actual) = true ∧ order.check = .ok claim ∧
      ∃ left right : Confirmed claim, encode left.retained = .ok report ∧ encode right.retained = .ok actual ∧
        (Handoff.answer left).subject = (Handoff.answer right).subject ∧
        ∀ path : String, left.retained.original[path]? = right.retained.original[path]? ∧
          left.retained.observation.table[path]? = right.retained.observation.table[path]? := by
  obtain ⟨same, received, accepted⟩ := client_received returned; change echo = q at same; subst echo
  obtain ⟨_, actual, invoked, bytes, compared⟩ := handled decoded paired accepted
  obtain ⟨agreed, rfl, claim, checked, results⟩ := Receiver.openCallWith_agree (transfer := cacheTransfer registry.nix origin registry.client)
    (other := cacheTransfer remote.nix source remote.client) opened also direct invoked
  rw [bytes] at received; exact ⟨agreed, rfl, actual, claim, invoked, received, compared, checked, results⟩

open Protocol.NamedDelivery in
private theorem observe_call {order : Order} {reference : String} {publish : Publish}
    (done : deliver order (some reference) call publish s = .ok report t) :
    ∃ nonce echo u, call ⟨order, nonce, .observe reference⟩ u = .ok ⟨echo, .confirmed report⟩ t := by
  obtain ⟨action, nonce, echo, u, called, phase, routed⟩ := Issue.confirmed_call done
  cases phase <;> simp [Routed] at routed; subst routed; exact ⟨nonce, echo, u, called⟩

open Store.PublicationRefinement.Joint Issue in
/-- Paired receiver callback, order check, and verified capture. -/
public abbrev PairedCapture (limit : Nat) (o : Order) (req : Request) (report : Lean.Json) (directory : String)
    (P : Request → Lean.Json → Store.Retention.Registry → (claim : Claim) → Confirmed claim → World → Prop) : Prop :=
  ∀ {registry : Store.Retention.Registry} {transfer : Transfer} {peer : Call} {l m r z : World},
    Receiver.openCallWith o registry transfer l = .ok peer m →
    handle limit peer (encodeRequest req) r = .ok (encodeReply ⟨req, .confirmed report⟩, .ok) z →
    ∃ seen actual claim, Decoded limit req seen ∧ peer seen r = .ok ⟨seen, .confirmed actual⟩ z ∧
      (report == actual) = true ∧ o.check = .ok claim ∧ registry.directory.toString = directory ∧
      registry.destination = claim.destination ∧
      ∃ (result : Confirmed claim) (h : World), VerifiedRead registry (Handoff.answer result).tag result.retained h ∧
        P seen actual registry claim result h

open Store.PublicationRefinement.Joint Issue in
/-- The issued assignment, saved reference and actual client call agree.
The client's preflight identifies the request decoded by a paired
handler at the same payload limit. The pinned reference survives decoding
and the receiving read matches the worker's verified read.
Endpoint identity, pairing and history provenance remain external. -/
public theorem restart_reads {id : NamedRealizationConsumer.Identity} {job : List String} {output source : String}
    {c : Citation} {w : Winner} {target : Target} {receipt : Lean.Json} {o : Order} {endpoint : Transport.Grpc.Endpoint}
    {route : Option Command.DirectRoute} {state : System.FilePath} {publish : Publish}
    {sqlite database : System.FilePath} {claimant : UInt64} {ledger : NamedRealizationConsumer.Ledger id}
    {boundary : Agent.ExecutionAuthority.ManagedExecution UInt64 UInt64 String Store.Realization.Bundle}
    {worker : Store.Retention.Registry} {p q : World}
    (winner : SQLite.Worker.read sqlite database claimant ledger boundary worker ⟨c.request, c.generation⟩ source p = .ok w q)
    (issued : assemble job output c w target source receipt = .ok o)
    (done : Command.run o state true (client endpoint limit) publish route s = .ok report t) :
    WorkerDispatchWin job output source c w target receipt o sqlite database claimant ledger boundary worker ∧
    ∃ (current : Store.Retention.Retained) (tag : String) (x : World) (held : Claim)
        (prior : Lean.Json) (ref : String) (a b : World) (nonce : String) (k : World),
      WorkerRetainedWin (id := id) c w source worker current tag x held ∧
      ReadConfirmation o route state prior a b ∧ o.checkReport prior = .ok ref ∧ o.checkReport report = .ok ref ∧
      deliver o (some ref) (client endpoint limit) publish b = .ok report t ∧
      let req : Request := ⟨o, nonce, .observe ref⟩
      client endpoint limit req k = .ok ⟨req, .confirmed report⟩ t ∧ Received endpoint limit req (encodeReply ⟨req, .confirmed report⟩) ∧
      PairedCapture limit o req report target.directory fun _ actual registry claim result _ =>
        claim.source.reference = source.toUTF8 ∧ (∃ f g, observe claim registry ref f = .ok result g) ∧
        result.retained.handle.reference = ref.toUTF8 ∧ encode result.retained = .ok actual ∧
        result.retained.observation.roots = #[held.root] ∧ ∀ path : String, held.table[path]? = result.retained.observation.table[path]? := by
  obtain ⟨prior, ref, a, b, saved, pinned, delivered⟩ := restart_pinned done
  obtain ⟨_, _, _, _, _, _, check, same, _⟩ := delivered_report issued delivered; rw [← same ref rfl] at check
  obtain ⟨nonce, echo, k, returned⟩ := observe_call delivered; obtain ⟨exactEcho, received, accepted⟩ := client_received returned
  change echo = _ at exactEcho; subst echo; obtain ⟨win, current, tag, x, original, held, ret, checked, rootEq, src, rows⟩ := worker_win winner issued
  obtain ⟨_, _, _, _, _, _, _, order, _⟩ := attributed issued
  refine ⟨win, current, tag, x, held, prior, ref, a, b, nonce, k, ret, saved, pinned, check, delivered, returned, received, ?_⟩
  intro registry transfer peer l m r z opened paired; obtain ⟨request, decoded, wire, comparedOrder, challenge, action⟩ := client_decoded returned
  obtain ⟨_, _, _, _, actual, claim, invoked, _, compared, selected, dest, dir, result, f, g, y, read, bytes, roots, entries, verified'⟩ :=
    handle_observe opened decoded action paired accepted
  cases Except.ok.inj (selected.symm.trans checked)
  exact ⟨request, actual, original, ⟨decoded, wire, comparedOrder, challenge, action⟩, invoked, compared, checked,
    by rw [dir, order], dest, result, y, verified', src, ⟨f, g, read⟩, (Handoff.observe_returns read).2, bytes,
    by rw [roots, ← rootEq], fun a => (rows a).trans (entries a)⟩

end Hydra.Controller.NamedDelivery.Grpc

namespace Hydra.Controller.NamedDelivery.Archive
open Hydra.Controller.NamedDelivery.Publication

/-- A paired lookup returning an entry used the original sender lock,
issuance and first confirmation. The caller separately authenticates this
peer and supplies fidelity of the codec at this payload. Current receiver
retention still requires a fresh Observe. -/
public theorem handled {limit resolve input output q e} {s t : World}
    (decoded : decodeRequest limit input = some q) (ok : handle limit resolve input s = .ok (output, .ok) t)
    (accepted : decodeReply limit q output = some (some e)) (faithful : ∀ saved, encodeReply q saved = output → saved = some e) :
    e.issued.request.selection = q.selection ∧ e.issued.request.receiver = q.receiver ∧
    ∃ path, resolve q.selection q.receiver = some path ∧ loadAck path s = .ok (some e) t ∧ ReadAck path e s t := by
  obtain ⟨_, selection, receiver⟩ := decodeReply_exact accepted
  apply Triple.of_ok ok; unfold handle; rw [decoded]; set_option experimental.vcgen true in vcgen
  all_goals cases (Prod.mk.inj ‹(_, _) = (_, _)›).2
  · exact selection
  · exact receiver
  · rename_i path hpath saved _ hload _ _ hpair ht; cases ht
    rw [faithful saved (Prod.mk.inj hpair).1] at hload; exact ⟨path, hpath, hload, loadAck_read hload⟩
end Hydra.Controller.NamedDelivery.Archive

namespace Hydra.Controller.NamedDelivery
open Store.NamedReceipt Store.PublicationRefinement.Joint Issue Hydra.WP

/-- Client constructed from the worker sender configuration. -/
public def configured (cfg : Command.Sender) : Call := Grpc.client ⟨cfg.host, cfg.port.toUInt16, cfg.deadlineMs⟩ cfg.maxBytes

variable {file orderFile state : System.FilePath} {stage : Command.Sender → Publish} {s t : World} {report : Lean.Json}

private theorem loaded (done : Command.runSender file orderFile state true configured stage s = .ok report t) :
    ∃ a b cfg o x y route u, Command.sender a b x = .ok (cfg, o) y ∧
      Command.run o state true (configured cfg) (stage cfg) route u = .ok report t := by
  apply Triple.of_ok done; unfold Command.runSender; set_option experimental.vcgen true in vcgen
  simp_all; refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?p1⟩, ⟨?_, ?_, ?p2⟩⟩; (case p1 => assumption); (case p2 => assumption)

open Store.PublicationEvidence

private theorem singleton {claim : Claim} (result : Confirmed claim) (view : JobPublication.DestinationObservation Artifact String)
    (coherent : Coherent result.retained.observation.table view.references view.resolve view.accepted)
    {Fact : Type*} (allowed : Demand Fact (Realization.Interpretation String String Artifact))
    (facts : Set Fact) (classify : Artifact → Option String) (drv output : String) :
    (fun _ => claim.root) ∈ JobPublication.directResults allowed classify drv [] {output} view facts ↔
      ∃ i ∈ allowed facts, i.output drv output = some claim.root := by
  have usable := checkClosure_sound result.retained.observation.checked coherent; rw [result.roots] at usable
  have roots : Set.range (fun _ : ↥({output} : Set String) => claim.root) = {root | root ∈ #[claim.root]} := by ext; simp
  rw [JobPublication.mem_directResults_iff, roots, ← AddressedClosure.usable_iff_exists_closed_subset, and_iff_left usable]
  simp [Realization.Interpretation.resolveChain_nil]

/-- Paired receiving capture and direct-publication equivalence for a confirmed reply. -/
public abbrev PairedPublication {Fact : Type*} (allowed : Demand Fact (Realization.Interpretation String String Artifact))
    (facts : Set Fact) (classify : Artifact → Option String) (limit : Nat) (o : Order) (req : Request)
    (report : Lean.Json) (retained : Lean.Json) (source directory drv output path : String) : Prop :=
  Grpc.PairedCapture limit o req report directory fun _ actual registry claim result h =>
    ∃ held, decode retained source = .ok held ∧ claim.root = held.root ∧ claim.root.path = path ∧
      encode result.retained = .ok actual ∧ (∀ p : String, held.table[p]? = result.retained.observation.table[p]?) ∧
      ∀ view, Interprets registry (Handoff.answer result).tag result.retained h view →
        ((fun _ => claim.root) ∈ JobPublication.directResults allowed classify drv [] {output} view facts ↔
          ∃ i ∈ allowed facts, i.output drv output = some claim.root)

/-- Supply a protected issuance matching the loaded order. The saved ACK must
belong to this event. The peer implication requires the paired payload and
the view must interpret the receiving capture made by that handler. -/
public theorem checked_sender {Fact : Type*} (allowed : Demand Fact (Realization.Interpretation String String Artifact))
    (facts : Set Fact) (classify : Artifact → Option String)
    (done : Command.runSender file orderFile state true configured stage s = .ok report t) :
    ∃ a b cfg o x y route u, Command.sender a b x = .ok (cfg, o) y ∧
      Command.run o state true (configured cfg) (stage cfg) route u = .ok report t ∧
      ∀ (q : Publication.Query) (e : Publication.Entry) (reference : String),
        Publication.Subscriber.Issued q e → Publication.bindEntry q e = some (o, reference) →
        ∃ prior ref i j nonce k, let req : Request := ⟨o, nonce, .observe ref⟩
          ReadConfirmation o route state prior i j ∧ o.checkReport prior = .ok ref ∧
          configured cfg req k = .ok ⟨req, .confirmed report⟩ t ∧ o.checkReport report = .ok ref ∧ (prior = e.first → ref = reference) ∧
          Grpc.PairedCapture cfg.maxBytes o req report e.issued.request.directory fun _ _ registry claim result _ =>
            claim.root.path = e.winner.path ∧ (∃ f g, observe claim registry ref f = .ok result g) ∧
            ∀ view : JobPublication.DestinationObservation Artifact String,
              Coherent result.retained.observation.table view.references view.resolve view.accepted →
              ((fun _ => claim.root) ∈ JobPublication.directResults allowed classify q.citation.derivation [] {q.selection.output} view facts ↔
                ∃ i ∈ allowed facts, i.output q.citation.derivation q.selection.output = some claim.root) := by
  obtain ⟨a, b, cfg, o, x, y, route, u, picked, run⟩ := loaded done
  refine ⟨a, b, cfg, o, x, y, route, u, picked, run, fun q e reference issued matched => ?_⟩
  obtain ⟨_, _, _, _, _, same, _, _, _, _, assembled, _, first⟩ := Publication.bindEntry_iff.mp matched
  obtain ⟨_, _, _, _, _, _, _, _, _, _, winner⟩ := issued; obtain ⟨_, _, _, _, request, generation, _⟩ := attributed assembled
  have key : q.winner.key = ⟨q.citation.request, q.citation.generation⟩ := by rw [same]; simp [Publication.handle, request, generation]
  rw [key] at winner
  obtain ⟨_, current, tag, x, held, prior, ref, i, j, nonce, k, ret, read, checked, accepted, _, reply, _, handler⟩ := Grpc.restart_reads winner assembled run
  obtain ⟨_, _, _, _, _, _, path⟩ := ret
  refine ⟨prior, ref, i, j, nonce, k, read, checked, reply, accepted,
    fun saved => by rw [saved, first] at checked; cases checked; rfl, fun opened paired => ?_⟩
  obtain ⟨seen, actual, claim, dec, invoked, cmp, valid, dir, dest, result, h, verified, _, obs, _, _, roots, _⟩ := handler opened paired
  exact ⟨seen, actual, claim, dec, invoked, cmp, valid, dir, dest, result, h, verified,
    by rw [show claim.root = held.root by simpa using result.roots.symm.trans roots, path],
    obs, fun view coherent => singleton result view coherent allowed facts classify _ _⟩

open Protocol.NamedDelivery (Routed)

private theorem paired_publication {Fact : Type*} {cfg : Command.Sender} {job output citation winner target source receipt o} {nonce action}
    (allowed : Demand Fact (Realization.Interpretation String String Artifact)) (facts : Set Fact) (classify : Artifact → Option String)
    (assembled : assemble job output citation winner target source receipt = .ok o)
    (preflight : ∃ seen, Grpc.Decoded cfg.maxBytes ⟨o, nonce, action⟩ seen)
    (decoded : let req : Request := ⟨o, nonce, action⟩
      Grpc.decodeReply cfg.maxBytes req (Grpc.encodeReply ⟨req, .confirmed report⟩) = some ⟨req, .confirmed report⟩) :
    PairedPublication allowed facts classify cfg.maxBytes o ⟨o, nonce, action⟩ report
      winner.retained source target.directory citation.derivation output winner.path := by
  intro registry transfer peer l m r z opened paired; obtain ⟨seen, request⟩ := preflight
  obtain ⟨echo, actual, call, _, equal⟩ := Grpc.handled request.1 paired decoded
  obtain ⟨rfl, _, _, claim, valid, dest, dir, result, encoding, _, _, _, h, captured⟩ := Receiver.openCallWith_confirmed opened call
  obtain ⟨_, _, _, _, _, _, _, order_eq, _, _, _, held, _, _, _, _, _, _, _, valid', decoded, _, _, path_eq, root_eq, rows⟩ := attributed assembled
  have eq := Except.ok.inj (valid.symm.trans valid'); rw [← result.roots] at captured
  refine ⟨_, actual, claim, request, call, equal, valid, by rw [dir, order_eq], dest, result, h, retained_read captured,
    held, decoded, by rw [eq, root_eq], by rw [eq, path_eq], encoding, fun p => (rows p).symm.trans (eq ▸ result.metadata_eq p), fun view meaning => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, verify, last, sameRows⟩ := capture_calls captured
  obtain ⟨registered, trusted⟩ := meaning _ _ _ _ verify last
  exact singleton result view (verified_rows sameRows registered trusted) allowed facts classify _ _

/-- Common confirmed sender prefix shared by resumed and direct paths. -/
public abbrev SenderConfirm (state : System.FilePath) (stage : Command.Sender → Publish)
    (report : Lean.Json) (a b : System.FilePath) (cfg : Command.Sender) (o : Order)
    (x y : World) (route : Option Command.DirectRoute) (event : Option Issuance.Stored)
    (first : Lean.Json) (expected : Option String) (u v w : World)
    (action : Action) (nonce : String) (k : World) : Prop :=
  let req : Request := ⟨o, nonce, action⟩
  Command.sender a b x = .ok (cfg, o) y ∧ LoadedIssuance b event ∧
  deliver o expected (configured cfg) (stage cfg) u = .ok report v ∧
  Confirmation o state route expected first report u v w ∧
  (∃ phase, Protocol.NamedDelivery.Routed expected phase action) ∧
  configured cfg req k = .ok ⟨req, .confirmed report⟩ v

private theorem sender_confirmed_call {stage : Command.Sender → Publish}
    (done : Command.runSender file orderFile state false configured stage s = .ok report t) :
    ∃ a b cfg o x y route event first expected u v w, (∀ saved, event = some saved → Companion state saved) ∧
      ∃ action nonce k, let req : Request := ⟨o, nonce, action⟩
        SenderConfirm state stage report a b cfg o x y route event first expected u v w action nonce k ∧
        Grpc.decodeReply cfg.maxBytes req (Grpc.encodeReply ⟨req, .confirmed report⟩) = some ⟨req, .confirmed report⟩ := by
  obtain ⟨a, b, cfg, o, x, y, route, event, first, expected, u, v, w, loaded, input, index, sent, ack⟩ := Issue.sent done
  obtain ⟨action, nonce, echo, k, called, phase⟩ := confirmed_call sent
  obtain ⟨same, _, decoded⟩ := Grpc.client_received called; change echo = _ at same; subst echo
  exact ⟨a, b, cfg, o, x, y, route, event, first, expected, u, v, w, index, action, nonce, k, ⟨loaded, input, sent, ack, phase, called⟩, decoded⟩

/-- Fresh and resumed deliveries select a terminal call under the ACK lock.
Publication additionally requires the protected event actually loaded by
this command, the original worker read and the paired receiving handler. -/
public theorem delivered_sender {Fact : Type*} (allowed : Demand Fact (Realization.Interpretation String String Artifact))
    (facts : Set Fact) (classify : Artifact → Option String)
    (done : Command.runSender file orderFile state false configured stage s = .ok report t) :
    ∃ a b cfg o x y route event first expected u v w, (∀ saved, event = some saved → Companion state saved) ∧
      ∃ action nonce k, let req : Request := ⟨o, nonce, action⟩
        SenderConfirm state stage report a b cfg o x y route event first expected u v w action nonce k ∧
        (event ≠ none → ∃ e : Publication.Entry, event = some ⟨e.issued, some e.winner, e.registration?⟩ ∧ first = e.first ∧
          e.registration?.isSome = true ∧ ∀ (q : Publication.Query) (reference : String),
          Publication.Subscriber.Issued q e → q.workerPath = some e.winner.path → Publication.bindEntry q e = some (o, reference) →
          Publication.Subscriber.DispatchRead q e.winner.path ∧ o.checkReport report = .ok reference ∧
          ((expected = none ∧ report = e.first) ∨ expected = some reference) ∧
          PairedPublication allowed facts classify cfg.maxBytes o req report
            e.winner.retained e.issued.request.source e.issued.request.directory q.citation.derivation q.selection.output e.winner.path) := by
  obtain ⟨a, b, cfg, o, x, y, route, event, first, expected, u, v, w, index, action, nonce, k, base, decoded⟩ := sender_confirmed_call done
  refine ⟨a, b, cfg, o, x, y, route, event, first, expected, u, v, w, index, action, nonce, k, base, fun indexed => ?_⟩
  obtain ⟨e, selected, recorded, registered⟩ := base.2.1.entry indexed first
  refine ⟨e, selected, recorded.symm, registered, fun q reference issued picked bound => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, assembled, _, stored⟩ := Publication.bindEntry_iff.mp bound
  rw [recorded] at stored; obtain ⟨_, ref, _, _, _, _, checked, pinned, _⟩ := delivered_report assembled base.2.2.1
  have history := base.2.2.2.1.reference stored
  refine ⟨issued.dispatch bound picked, ?_, history.imp (fun h => ⟨h.1, h.2.symm.trans recorded.symm⟩) id,
    paired_publication (cfg := cfg) (nonce := nonce) (action := action) allowed facts classify assembled (Grpc.client_decoded base.2.2.2.2.2) decoded⟩
  rcases history with ⟨_, rfl⟩ | known; exact stored; rwa [← pinned reference known] at checked

/-- Relate a first direct export to a sender using that export. The caller
identifies the original issuing occurrence, protects the export and ACK
history, authenticates both reads and pairs the confirming client call
with its receiving handler. The order alone omits the submission token. -/
public theorem direct_sender {Fact : Type*} (allowed : Demand Fact (Realization.Interpretation String String Artifact))
    (facts : Set Fact) (classify : Artifact → Option String) {destination request receipt readers} {i j : World}
    (issued : Direct.run destination request receipt readers i = .ok () j)
    (done : Command.runSender file orderFile state false configured stage s = .ok report t) :
    ∃ a b cfg o x y route event first expected u v w, ∃ action nonce k, let req : Request := ⟨o, nonce, action⟩
        SenderConfirm state stage report a b cfg o x y route event first expected u v w action nonce k ∧
        ∃ before after present, Command.regular (destination.toString ++ ".direct") before = .ok present after ∧
          (present = false → ∃ q offers registration winner original,
            Direct.Export destination request receipt readers q offers registration winner original after ∧
            q.grant.operation = winner.offer.operation ∧ q.grant.assignment = winner.assignment ∧
            winner.offer ∈ offers ∧ winner.path = q.expectedPath ∧ original.receiver = request.receiver ∧
            original.directory = request.directory ∧ original.source = request.source ∧ original.receipt = receipt ∧
            (b = destination → o = original → event = none → ∃ reference, o.checkReport first = .ok reference ∧
              o.checkReport report = .ok reference ∧ ((expected = none ∧ first = report) ∨ expected = some reference) ∧
              PairedPublication allowed facts classify cfg.maxBytes o req report winner.retained request.source
                request.directory q.build.derivationPath q.build.outputName winner.path)) := by
  obtain ⟨a, b, cfg, o, x, y, route, event, first, expected, u, v, w, _, action, nonce, k, base, decoded⟩ := sender_confirmed_call done
  obtain ⟨before, after, present, lookup, initial⟩ := Direct.first_export issued
  refine ⟨a, b, cfg, o, x, y, route, event, first, expected, u, v, w, action, nonce, k, base, before, after, present, lookup, fun fresh => ?_⟩
  obtain ⟨q, offers, registration, winner, original, exported⟩ := initial fresh
  obtain ⟨operation, assignment, _, offer, path, receiver, directory, source, evidence, _, _, drv, assembled⟩ := exported.assembled
  refine ⟨q, offers, registration, winner, original, exported, operation, assignment, offer, path, receiver, directory, source, evidence, ?_⟩
  rintro rfl rfl rfl; obtain ⟨_, ref, _, _, _, _, checked, pinned, _⟩ := delivered_report assembled base.2.2.1
  have stored := base.2.2.2.1.first_reference checked pinned
  refine ⟨ref, stored, checked, base.2.2.2.1.reference stored, ?_⟩
  rw [← drv]; exact paired_publication (cfg := cfg) (nonce := nonce) (action := action) allowed facts classify assembled (Grpc.client_decoded base.2.2.2.2.2) decoded

end Hydra.Controller.NamedDelivery

namespace Hydra.Controller.NamedDelivery.Postgres.Journal
open Lean Store Store.PublicationRefinement.Joint Protocol.NamedDelivery NamedDelivery.Publication Hydra.WP Std.WP
open Store.NamedReceipt hiding observe

/-- A successful handoff loads the exact protected issue and first report,
verifies its receiving closure afresh, and requests release of just the
authorized source under the receiving operation's shared use lock.
The release can finish or repeat an earlier retirement. -/
public theorem releaseSource_checked {j : Journal} {scope : Scope} {pin : ReleasePin}
    {receiver : Store.Retention.Registry} {authority : Store.Retention.ReleaseAuthority} {s t : World}
    (ok : j.releaseSource scope pin receiver authority s = .ok () t) :
    ∃ (state : State scope) (first : Json) (claim : Claim) (result : Confirmed claim) (a b c : World),
      j.load scope s = .ok (some state) a ∧ (toJson state.event).compress = (toJson pin.issue).compress ∧
      state.first = some first ∧ state.event.order.check = .ok claim ∧ claim.root = scope.artifact ∧
      claim.source = pin.source ∧ claim.source.directory ≠ receiver.directory.toString ∧
      state.event.order.checkReport first = .ok pin.reference ∧ Handoff.recheck claim receiver first a = .ok result b ∧
      (Handoff.answer result).reference = pin.reference.toUTF8 ∧ result.retained.observation.roots = #[scope.artifact] ∧
      (∀ path : String, claim.table[path]? = result.retained.observation.table[path]?) ∧
      VerifiedRead receiver (Handoff.answer result).tag result.retained c ∧
      Store.Retention.UsedBy receiver claim.key result.retained (Store.Retention.RecordedRelease authority pin.source) b t := by
  apply Triple.of_ok ok; unfold releaseSource; set_option experimental.vcgen true in vcgen
  rename_i _ a loaded st hst first prior claim selected same ref reported accepted b seen res u held hres hu
  subst hst hres hu; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at same
  obtain ⟨⟨⟨⟨issue, handle⟩, dirEq⟩, dest⟩, _⟩ := same; obtain ⟨saved, checked, _, _, linked⟩ := Handoff.recheck_returns seen
  have report : st.event.order.checkReport first = .ok saved.reference := by
    unfold Handoff.checkSaved at checked; change order.checkReport first = _
    simp only [Order.checkReport, selected, bind, Except.bind, Receiver.checkReport, pure, Except.pure]; rw [← dirEq, ← dest, checked]
  have refEq := (Except.ok.inj (report.symm.trans reported)).trans (beq_iff_eq.mp accepted)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, valid, root⟩ := st.bound; cases Except.ok.inj (valid.symm.trans selected)
  have active := seen; unfold Handoff.recheck at active; rw [checked] at active
  obtain ⟨_, _, _, _, _, observed, tag⟩ := Handoff.observe_active active; obtain ⟨_, _, c, captured⟩ := Handoff.active_capture observed
  refine ⟨st, first, claim, result, a, b, c, loaded, issue, prior, selected, root, handle, by rwa [dirEq], by rw [← refEq]; exact report, seen,
    by rw [linked, ← refEq]; exact saved.canonical, by rw [result.roots, root], result.metadata_eq, by rw [tag]; exact retained_read captured,
    (Store.Retention.Registry.withUse_checked held).2.map fun x y ran => ?_⟩
  apply Triple.of_ok ran; set_option experimental.vcgen true in vcgen
  rename_i _ released _ call hres hstate; cases released <;> cases hres; subst hstate; exact Store.Retention.ReleaseAuthority.release_recorded call

variable {j : Journal} {scope : Scope} {s t : World} {call : Call} {root : PublicationEvidence.Artifact}

/-- An unconfirmed issue ends the read at the journal, before any receiver call. -/
public theorem pending {state : State scope} (read : j.load scope s = .ok (some state) t) (noneYet : state.first = none) :
    reader (j.lookup scope.directory scope.artifact) call scope.query s = ⟨.missing, t⟩ := by
  apply Publication.missing; unfold lookup
  exact Triple.ok_of (by have : j.load ⟨scope.query, scope.directory, scope.artifact⟩ s = .ok (some state) t := read; set_option experimental.vcgen true in vcgen <;> simp_all)

-- JSON comparison alone would not prove this. The assembler copies the
-- original receipt without reserializing it, and all other fields are strings.
private theorem assembled {q : Query} {entry : Entry} {order : Order} {reference : String}
    (bound : bindEntry q entry = some (order, reference)) : order = entry.issued.order := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, made, _⟩ := bindEntry_iff.mp bound
  obtain ⟨_, _, _, _, _, _, _, same, _⟩ := Issue.attributed made
  cases original : entry.issued.order; cases order; simp_all [BEq.beq, instBEqOrder.beq]

/-- The successful reader actually loaded a confirmed issue and challenged
its exact stored order at the first receiving reference. -/
public theorem observed (ok : reader (j.lookup scope.directory scope.artifact) call scope.query s = ⟨.observed root, t⟩) :
    ∃ state : State scope, ∃ first u reference claim, j.load scope s = .ok (some state) u ∧ state.first = some first ∧
      Issue.assemble scope.query.selection.job scope.query.selection.output scope.query.citation
        state.winner ⟨scope.query.receiver, state.event.request.directory⟩ state.event.request.source
        state.event.order.receipt = .ok state.event.order ∧
      state.event.order.checkReport first = .ok reference ∧ state.event.order.check = .ok claim ∧
      claim.root = root ∧ root = scope.artifact ∧ observe state.event.order reference call u = .ok (.observed root) t := by
  obtain ⟨e, u, order, ref, found, bound, done⟩ := observed_iff.mp ok
  have same := assembled bound; obtain ⟨_, _, _, _, _, _, _, _, _, _, issued, _, pinned⟩ := bindEntry_iff.mp bound; subst order
  have ⟨state, first, loaded, saved, horder⟩ : ∃ state : State scope, ∃ first,
      j.load scope s = .ok (some state) u ∧ state.first = some first ∧ e = ⟨state.event.toRecord, state.winner, first, state.event.registration?⟩ := by
    apply Triple.of_ok found; unfold lookup; set_option experimental.vcgen true in vcgen
    · rename_i _ _ _ _ st _ _ _; cases hfirst : st.first <;> simp_all
    · contradiction
  subst horder; obtain ⟨_, _, _, _, _, _, _, _, _, _, claim, checked, artifact⟩ := state.bound
  obtain ⟨_, _, _, _, checked', rootEq, _⟩ := Publication.observe_confirmed done
  rw [show state.event.order.check = _ from checked] at checked'; cases checked'
  exact ⟨state, first, _, ref, claim, loaded, saved, issued, pinned, checked, rootEq, rootEq.symm.trans artifact, done⟩

/-- A successful client observation issued a challenge at the recovered
reference. Pair that exchange with the appointed handler to recover the
actual full-table capture. The handler pairing is external. -/
public theorem observed_client {endpoint limit order reference claim} (checked : Order.check order = .ok claim)
    (ok : observe order reference (Grpc.client endpoint limit) s = .ok (.observed root) t) :
    ∃ nonce report u, let q : Request := ⟨order, nonce, .observe reference⟩; let bytes := Grpc.encodeReply ⟨q, .confirmed report⟩
      Grpc.client endpoint limit q u = .ok ⟨q, .confirmed report⟩ t ∧ Grpc.Received endpoint limit q bytes ∧
      ∀ registry transfer peer a b x y, Receiver.openCallWith order registry transfer a = .ok peer b →
        Grpc.handle limit peer (Grpc.encodeRequest q) x = .ok (bytes, .ok) y →
        registry.destination = claim.destination ∧ registry.directory.toString = order.directory ∧
        ∃ result : Confirmed claim, ∃ v w z, NamedReceipt.observe claim registry reference v = .ok result w ∧
          result.retained.handle.reference = reference.toUTF8 ∧ result.retained.observation.roots = #[root] ∧
          (∀ path : String, claim.table[path]? = result.retained.observation.table[path]?) ∧
          VerifiedRead registry (Handoff.answer result).tag result.retained z := by
  obtain ⟨_, nonce, report, u, check, rootEq, echo, invoked⟩ := Publication.observe_confirmed ok
  rw [checked] at check; cases check; obtain ⟨same, received, accepted⟩ := Grpc.client_received invoked
  change echo = _ at same; subst echo
  refine ⟨nonce, report, u, invoked, received, fun registry transfer peer a b x y opened paired => ?_⟩
  obtain ⟨_, decoded, _, _, _, action⟩ := Grpc.client_decoded invoked
  obtain ⟨_, _, _, _, _, _, _, _, _, selected, dest, dir, result, v, w, z, live, _, roots, rows, verified⟩ :=
    Grpc.handle_observe opened decoded action paired accepted
  rw [checked] at selected; cases selected
  exact ⟨dest, dir, result, v, w, z, live, (Handoff.observe_returns live).2, by rw [roots, rootEq], rows, verified⟩

open NamedEvaluationMaterialization.Postgres NamedRealizationConsumer.Postgres.ManagedObservation

/-- A fresh read on a replacement process uses the original trigger
registration and the result at the successful index of the whole group.
The selected scope is independent of the journal being read. -/
public theorem observed_group {link render project jobset token placement id target a}
    (selected : scheduledGroup link render project jobset token placement id target a = .ok scope s)
    (ok : reader (j.lookup scope.directory scope.artifact) call scope.query s = ⟨.observed root, t⟩) :
    ∃ trigger b text registration grant item key c o result,
      Reconcile.groupTrigger link (toJson (project, jobset)).compress token.toUTF8 placement a = .ok trigger b ∧
      String.fromUTF8? trigger.run.binding = some text ∧ Json.parse text = .ok registration ∧
      Successor.Observation.inspectAnyGroup link render (toJson (project, jobset)).compress token.toUTF8
        placement id b = .ok (some (grant, some (item, key))) c ∧
      readPlacementResult (fun h bytes => Agent.NativeResult.read h bytes .named) (link.destination.writer · true)
        link.destination.config link.route.history link.route.scope link.rule item key c = .ok ⟨o, some result⟩ s ∧
      root = result.evidence.result.artifact ∧ scope.query.citation.offers = Array.ofFn (Managed.placementOffer o) ∧
      scope.query.registration = some registration ∧ ∃ state : State scope, ∃ first u reference claim,
        j.load scope s = .ok (some state) u ∧ state.first = some first ∧
        (scope.query.citation == state.event.citation) = true ∧ (some registration == state.event.registration?) = true ∧
        state.event.order.receiver = target.receiver ∧ state.event.order.directory = target.directory ∧
        handle state.winner = dispatch result.grant.row.call result.grant.row.assignment ∧
        state.event.order.checkReport first = .ok reference ∧ state.event.order.check = .ok claim ∧
        claim.root = root ∧ observe state.event.order reference call u = .ok (.observed root) t ∧
        ∃ held, NamedReceipt.decode state.winner.retained state.event.request.source = .ok held ∧
          held.root = root ∧ ∀ path : String, claim.table[path]? = held.table[path]? := by
  obtain ⟨_, _, _, reg, _, _, _, _, _, _, trigger, text, parsed, inspected, result, placed⟩ := scheduledGroup_read selected
  obtain ⟨q, directory, art, offers, winner⟩ := ofPlacement_checked placed
  obtain ⟨_, _, _, registered, receiver, _⟩ := Managed.placementQuery_checked q
  obtain ⟨state, first, _, ref, claim, loaded, saved, issued, pinned, checked, same, rootEq, live⟩ := observed ok
  obtain ⟨_, _, _, _, _, _, _, route, _, _, _, held, _, _, _, _, _, _, _, checked', decoded, _, _, _, heldRoot, rows⟩ := Issue.attributed issued
  rw [checked] at checked'; cases checked'
  obtain ⟨_, _, _, dir, citation, _, binding, _, assigned, _⟩ := state.bound; rw [registered] at binding
  exact ⟨_, _, _, reg, _, _, _, _, _, _, trigger, text, parsed, inspected, result, rootEq.trans art, offers, registered,
    state, first, _, ref, claim, loaded, saved, citation, binding, by rw [route]; exact receiver,
    by rw [route]; exact dir.symm.trans directory, assigned.symm.trans winner, pinned, checked, same, live,
    held, decoded, heldRoot.trans same, rows⟩

open PublicationEvidence Availability

/-- The receiver checked its own link immediately before acquiring shared
use under the registry lock. The source retirement finished before unlock. -/
public def RootedRelease (receiver : Store.Retention.Registry) (held : Store.Retention.Retained) (root : Artifact)
    (authority : Store.Retention.ReleaseAuthority) (source : Store.Retention.Handle) (s t : World) : Prop :=
  let key := held.handle.key
  ∃ lock u v w x, Store.Retention.requireKey key s = .ok () u ∧
    IO.FS.Handle.mk (receiver.directory / (key ++ ".use")) .append u = .ok lock v ∧
    Store.Retention.GuardedBy receiver key held (fun z a =>
      (∃ y, ManagedPublication.RootReport receiver key root.path y z) ∧ lock.tryLock false z = .ok true a) v w ∧
    Store.Retention.RecordedRelease authority source w x ∧ lock.unlock x = .ok () t

/-- A successful journal handoff needs a second root check under the
receiver lock even if a previous read verified an identical closure. -/
public theorem releaseSource_rooted {pin : ReleasePin} {receiver : Store.Retention.Registry} {authority : Store.Retention.ReleaseAuthority}
    (ok : j.releaseSource scope pin receiver authority s = .ok () t) :
    ∃ held : Store.Retention.Retained, ∃ tag c b, held.handle.reference = pin.reference.toUTF8 ∧
      held.observation.roots = #[scope.artifact] ∧ held.observation.scope = ⟨receiver.destination, tag, receiver.storeDir⟩ ∧
      held.observation.selector = receiver.client.store ∧ VerifiedRead receiver tag held c ∧
      RootedRelease receiver held scope.artifact authority pin.source b t := by
  obtain ⟨_, _, claim, result, _, _, _, _, _, _, _, _, _, _, _, rechecked, ref, roots, _, read, use⟩ := releaseSource_checked ok
  obtain ⟨_, _, ⟨_, _, _, _, seen⟩, _⟩ := NamedReceipt.Handoff.recheck_recovery_iff result rechecked
  obtain ⟨_, _, _, capture⟩ := NamedReceipt.Handoff.active_capture seen; obtain ⟨route, selector, _⟩ := PublicationEvidence.capture_result capture; rw [← result.key] at use
  obtain ⟨lock, u, v, w, x, validKey, file, guard, action, unlock⟩ := use
  obtain ⟨dir, start, i, k, l, m, n, z, a, binding, valid, opened, entered, found, bound, active, matched, table, registered, taken, left⟩ := guard
  refine ⟨result.retained, _, _, _, ref, roots, route, selector, read, lock, u, v, w, x, validKey, file,
    ⟨dir, start, i, k, l, m, n, z, a, binding, valid, opened, entered, found, bound, active, matched, table, registered, ⟨⟨n, ?_⟩, taken⟩, left⟩, action, unlock⟩
  rw [roots] at matched; rw [← bound]; exact ManagedPublication.report (ManagedPublication.single matched registered)

local notation "View" => JobPublication.DestinationObservation Artifact String

/-- Interpret cuts from shared acquisition through source retirement.
The deployment identifies the reported registration at the first cut,
ties exclusive probes to actual changes and enforces OS lock exclusion.
Even an interrupted root removal needs its exclusive probe. -/
public theorem RootedRelease.interval {receiver : Store.Retention.Registry} {authority : Store.Retention.ReleaseAuthority}
    {held : Store.Retention.Retained} {root : Artifact} {source : Store.Retention.Handle} {tag : String} {c : World}
    (guard : RootedRelease receiver held root authority source s t) (one : held.observation.roots = #[root])
    (read : VerifiedRead receiver tag held c) (views : String → Nat → View) (last : Nat)
    (registered : Nat → System.FilePath → Option Artifact) (exclusive : Nat → System.FilePath → Prop)
    (meaning : Interprets receiver tag held c (views held.observation.scope.destination 0))
    (physical : ∀ lock u v w x, IO.FS.Handle.mk (receiver.directory / (held.handle.key ++ ".use")) .append u = .ok lock v →
      Store.Retention.GuardedBy receiver held.handle.key held (fun z a =>
        (∃ y, ManagedPublication.RootReport receiver held.handle.key root.path y z) ∧ lock.tryLock false z = .ok true a) v w →
      Store.Retention.RecordedRelease authority source w x → lock.unlock x = .ok () t →
      registered 0 (receiver.directory / (held.handle.key ++ ".root-0")) = some root ∧
      ∀ i < last, ¬ exclusive i (receiver.directory / (held.handle.key ++ ".use")))
    (loss : ∀ i < last, registered i (receiver.directory / (held.handle.key ++ ".root-0")) = some root →
      registered (i+1) (receiver.directory / (held.handle.key ++ ".root-0")) ≠ some root → exclusive i (receiver.directory / (held.handle.key ++ ".use")))
    (collector : let atCut := views held.observation.scope.destination
      ∀ i < last, ∀ link pin, registered i link = some pin → ∀ a, Relation.ReflTransGen (atCut i).resolved.refersTo pin a →
        (atCut i).resolve a.path = some a → (atCut (i+1)).resolve a.path = some a ∧ (atCut i).references a = (atCut (i+1)).references a) :
    let atCut := views held.observation.scope.destination
    (∀ i ≤ last, registered i (receiver.directory / (held.handle.key ++ ".root-0")) = some root ∧ Present held.observation (atCut i)) ∧
    ((promise held.observation last).kept (fun dest i => (views dest i).resolved) ↔
      ∀ i < last, ∀ a ∈ required held.observation, a ∈ (atCut i).accepted → a ∈ (atCut (i+1)).accepted) := by
  intro atCut; obtain ⟨lock, u, v, w, x, _, opened, guarded, action, unlocked⟩ := guard
  obtain ⟨initial, locks⟩ := physical lock u v w x opened guarded action unlocked
  have intact : ∀ i ≤ last, registered i (receiver.directory / (held.handle.key ++ ".root-0")) = some root := by
    intro i hi; induction i with | zero => exact initial | succ i ih => by_contra lost; exact locks i hi (loss i hi (ih (Nat.le_of_succ_le hi)) lost)
  have step : ∀ i < last, Protected {a | a ∈ held.observation.roots} {root} (atCut i) (atCut (i+1)) := by
    intro i hi; constructor
    · intro a ha; rw [one, Set.mem_ofPred_eq, Array.mem_singleton] at ha; exact (mem_referenceClosure ..).mpr ⟨root, rfl, ha ▸ .refl⟩
    · intro a ha; obtain ⟨pin, rfl, path⟩ := (mem_referenceClosure ..).mp ha; exact collector i hi _ _ (intact i (Nat.le_of_lt hi)) a path
  obtain ⟨all, trust⟩ := kept_iff (receipt := held.observation) views last (fun _ => {root}) (read.coherent meaning) step
  exact ⟨fun i hi => ⟨intact i hi, all i hi⟩, trust⟩

end Hydra.Controller.NamedDelivery.Postgres.Journal
