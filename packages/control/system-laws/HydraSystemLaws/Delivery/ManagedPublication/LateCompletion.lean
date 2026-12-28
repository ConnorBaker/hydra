module

public import HydraSystemLaws.Delivery.ManagedPublication.Recovery
public import HydraQueueLaws.Registry.RealizationInventory
import all HydraSystemLaws.Delivery.ManagedPublication.Recovery
import all HydraQueuePostgres.Issuer
import all HydraWorker.ExecutionAuthority.Core
import all HydraWorker.ExecutionAuthority.Completion
import all HydraWorkerLaws.ExecutionAuthority.Observation
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.GrantRecovery

/-! The logical selection belongs to the original evaluator attempt. Its
worker can still be running when that evaluator is permanently disposed.
Do not require a successful worker receipt to identify the selection. -/

namespace Hydra.Controller.ManagedPublication

open Lean Hydra.Agent Hydra.Completion Hydra.Store Hydra.WP
open Hydra.Web.Jobsets NamedEvaluationMaterialization.Postgres Issuer
open NamedRealizationConsumer.Postgres.ManagedObservation
open RealizationHandoff (SelectedIntent)

local notation "Raw" => JobsetRunRegistry.Run ByteArray ByteArray
local notation "Ledger" => GrantRecovery.State UInt64 UInt64 String (Evidenced.Decision ByteArray)
local notation "Answer" => (Σ h, NativeResult.Receipt h NativeResult.DescriptorMode.named)
local notation "ro" => Hydra.Sql.Postgres.readOnlyTx "write during grouped publication observation"
local notation "decodeNamed" => (fun h b => NativeResult.read h b NativeResult.DescriptorMode.named)

/-- Observe a delivered, enrolled child while it still has no terminal
answer. Allow both an unassigned slot and an already-held dispatch; in
the latter case follow the actual worker, not a fresh placement. -/
public def PendingSelection (psql : System.FilePath) (profile : Json) (p : PublishedRecovery)
    (run : DurableReceipt) (raw : Raw) (producer : Successor.Observation.Producer)
    (item : SelectedIntent) (h : Control.DispatchHandle) (rule : NamedEvaluationMaterialization.Rule)
    (assignment : Option Authorized.Assignment) (s t : World) : Prop :=
  let c := p.managedWarmQueue
  let env : HistoryEnv := ⟨psql, c, p.project, p.jobset⟩
  let scope := (toJson (p.project, p.jobset)).compress
  ∃ d u, SelectionRead env profile scope run.triggerId raw producer item h.key rule d s u ∧
    ∃ o : Observation rule d.config.limits item h.key,
      observe (ro d.ledger · true) d.config c.wireHistory c.scope rule item h.key
        (some (c.rule.placements.map (·.claimant))) u = .ok o t ∧ o.entry = .pending assignment ∧
      (assignment.isSome → ∃ i grant, o.winner = some (i, grant) ∧ grant.held = true ∧
        grant.row.call.handle grant.row.assignment = h)

/-- Reach the actual receipt refusal, not a missing trigger or missing
realization. A completed-before-disposal witness cannot pass at this cut. -/
public theorem PendingSelection.no_receipt {psql profile p run raw producer item h rule assignment s t}
    (pending : PendingSelection psql profile p run raw producer item h rule assignment s t) :
    let c := p.managedWarmQueue
    readPublishedFor NamedPlacement.encodeOffer decodeNamed true ⟨psql, c, p.project, p.jobset⟩ c profile
      (toJson (p.project, p.jobset)).compress run.triggerId s =
      .error (IO.userError "missing successful grouped realization receipt") t := by
  obtain ⟨_, _, selected, _, seen, waiting, _⟩ := pending
  obtain ⟨_, _, _, _, _, _, _, ⟨ready, checked, opened⟩, inspected, _, resolved⟩ := selected
  have absent := unsuccessful_child seen (by intro a; simp [waiting])
  unfold readPublishedFor
  simp only [ready, ↓reduceIte, checked, IO.ofExcept_ok_eq,
    EIO.bind_of_ok _ (EIO.pure_eq ..), EIO.bind_of_ok _ opened]
  rw [EIO.bind_of_ok _ inspected]; dsimp only
  erw [EIO.bind_of_ok _ resolved, EIO.bind_of_ok _ absent]
  exact EIO.throw_eq _ _

/-- The pending and completed-before-disposal controls cannot describe
one issuer invocation even if the worker finishes between later reads. -/
public theorem PendingSelection.excludes_success {psql profile p run raw producer item h rule assignment s t}
    (pending : PendingSelection psql profile p run raw producer item h rule assignment s t)
    (answer : Answer) (u : World) :
    ¬ HistoricalResult psql profile p run raw producer item answer s u := by
  intro success
  have missing := pending.no_receipt
  have received := success.1
  dsimp only at missing received
  rw [missing] at received; contradiction

/-- The exact pending dispatch identifies the full winner after a first
successful guarded commit, not just the status of its generation. -/
public theorem pending_to_winner {h : Control.DispatchHandle} (r : NativeResult.Receipt h .named)
    {prior : Ledger} (pending : prior.pendingDispatch h.key = some h.dispatch) :
    let result := prior.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded r.encode)
    result.1 = .committed ∧ Winner result.2 h r := by
  obtain ⟨active, latest, expected, stored⟩ := GrantRecovery.State.pending_iff_record.mp pending
  have commit : (prior.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded r.encode)).1 =
      .committed := by
    simp [GrantRecovery.State.resolve, GrantRecovery.State.currentRecord, active, latest, stored,
      Authorized.State.resolve]
  have fixed : Winner (prior.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded r.encode)).2 h r := by
    refine ⟨GrantRecovery.State.positive_terminal (.inl commit), ?_, expected, ?_⟩
    all_goals simp [GrantRecovery.State.resolve, GrantRecovery.State.currentRecord, active, latest, stored]
  exact ⟨commit, fixed⟩

open PublicationEvidence DurablePublication
open Hydra.Web.Jobsets.DurableService

/-- Open: order the worker's fresh completion, including the exact cache
publication gate, before its guarded decision. The same two cuts bound
`publishedClassifier` and the capture/upload in `SignedRecovery`. The
ledger observer must reflect the guarded commit on the original history. -/
public def SignedCommit (worker : Grpc.NixWorker (Evidenced.Decision ByteArray))
    (read : Key → IO (Completion.Observation (Evidenced.Decision ByteArray)))
    (nix : System.FilePath) (target : Target) (bundle : Store.Realization.Bundle) (answer : Answer)
    (start signing signed committed : World) (ledger : World → Ledger) : Prop :=
  let h := answer.fst
  let r := answer.snd
  let hook : Grpc.Completion.PublicationGate .named := fun _ built _ captured =>
    discard <| DurablePublication.publish nix built.client captured target
  let classify := Grpc.Completion.publishedClassifier .named nix hook h r.result.evidence
  let decision := Evidenced.Decision.succeeded r.encode
  (∃ a phase, read h.key start = .ok .pending a ∧
    worker.observe h a = .ok (some ⟨phase, some (.ok bundle)⟩) signing) ∧
  classify (.ok bundle) signing = .ok (some decision) signed ∧
  worker.Guard h decision .committed signed committed ∧
  (ledger signed).pendingDispatch h.key = some h.dispatch ∧
  ledger committed = ((ledger signed).resolve h.key h.dispatch.claimant h.dispatch.assignment decision).2

/-- The pending read, observed bundle, signed proposal and exact guard
compose to a *fresh* successful completion on the actual worker RPC path. -/
public theorem SignedCommit.completion {worker read nix target bundle answer start signing signed committed ledger}
    (performed : SignedCommit worker read nix target bundle answer start signing signed committed ledger) :
    Grpc.completePublished worker read nix (mode := .named)
      (fun _ built _ captured => discard <| DurablePublication.publish nix built.client captured target)
      answer.fst answer.snd.result.evidence start = .ok (.decided .committed) committed := by
  obtain ⟨⟨a, phase, pending, observed⟩, classified, ⟨authority, installed, guard⟩, _, _⟩ := performed
  unfold ExecutionAuthority.Worker.UsesExecutionAt at installed
  unfold Grpc.completePublished; rw [EIO.bind_of_ok _ pending]; dsimp only
  have done : worker.complete answer.fst
      (Grpc.Completion.publishedClassifier .named nix
        (fun _ built _ captured => discard <| DurablePublication.publish nix built.client captured target)
        answer.fst answer.snd.result.evidence) a =
        .ok (.proposed (.succeeded answer.snd.encode) (.ok .committed)) committed := by
    unfold ExecutionAuthority.Worker.complete
    rw [EIO.bind_of_ok _ observed]; dsimp only
    rw [EIO.bind_of_ok _ classified]; dsimp only
    rw [installed]; apply EIO.bind_ok_iff.mpr
    refine ⟨.ok .committed, committed, ?_, EIO.pure_eq _ _⟩
    rw [EIO.lift_BaseIO_eq, EIO.toBaseIO_eq_ok.mpr guard]
  rw [EIO.bind_of_ok _ done]; simp [Grpc.completionReply, IO.ofExcept_ok_eq, EIO.pure_eq]

/-- Even if another request wins a concurrent grant and further reports
arrive after signing, legal extensions keep both the selected key and the
exact winner. No new launch for that generation is enabled. -/
public theorem SignedCommit.retained {worker read nix target bundle answer start signing signed committed ledger}
    (performed : SignedCommit worker read nix target bundle answer start signing signed committed ledger)
    {item : SelectedIntent} {registered : RealizationInventory.Model}
    (bound : RealizationInventory.Reflects registered #[(item, answer.fst.key)])
    (calls : List (Nat × SelectedIntent)) {next : Ledger}
    (steps : Relation.ReflTransGen GrantRecovery.State.Step (ledger committed) next) :
    Winner next answer.fst answer.snd ∧ next.pendingDispatch answer.fst.key = none ∧
      RealizationInventory.Reflects (ReportMaterialization.Runtime.history registered calls) #[(item, answer.fst.key)] := by
  obtain ⟨_, _, _, pending, commit⟩ := performed
  rw [commit] at steps
  obtain ⟨won, retired⟩ := (pending_to_winner answer.snd pending).2.replay steps
  exact ⟨won, retired, bound.later calls⟩

/-- One positive publication and one cold installation. Neither a previously
retained root nor a historical decision is a witness of a fresh copy.
The published cache receipt is indexed by the original captured closure. -/
public structure ColdCopy (origin : Receipt) where
  publishing : World
  remote : PublishedReceipt origin
  registry : Retention.Registry
  lookup : World
  reading : World
  received : Receipt
  downloaded : World
  pin : Retention.Retained
  installed : World

local notation "View" => JobPublication.DestinationObservation Artifact String

/-- Open positive case, including the fresh cache import and replay after
loss of the install reply. Each supplied cut is a *required* successful
observation, not an implication from a successful read. `work` observes all
Hydra effects of this request (including delayed ones); authority, daemon,
cache, filesystem, retry and trust correspondence remain external. `lost`
marks committed effects whose reply was lost and `later` orders cuts of
that same deployment. Pair with `IndependentReader` on this exact copy to
require access to one backing release; locator strings are client-local. The two force lookups are alternative probes. -/
public def SignedRecovery {Issue : Type} (setup : Setup.Config Issue) (fleet : Setup.FleetHandle)
    (e d : DurableQueue.PostgresAdmission.Identity.Config) (election barrier : Bool)
    (psql nix nixStore : System.FilePath) (profile : Json) (p : PublishedRecovery)
    (budget : GroupEvaluationBudget.Policy) (pub cache token epoch : String) (force : Bool)
    (initial standby : DurableService) (gateway : Hydra.Jobset.Service) (run : DurableReceipt)
    (raw : Raw) (producer : Successor.Observation.Producer) (item : SelectedIntent)
    (answer : Answer) (cut : Ledger) (target : Target) (origin : Receipt)
    (workerNix : System.FilePath) (bundle : Store.Realization.Bundle) (signing signed : World)
    (worker : Grpc.NixWorker (Evidenced.Decision ByteArray))
    (read : Key → IO (Completion.Observation (Evidenced.Decision ByteArray)))
    (complete committed : World) (copy : ColdCopy origin)
    (evaluation : Hydra.Jobset.Status) (submit resubmit history cold retry : World)
    (work : World → World → List ByteArray) (view : World → View) (roots : World → Set Artifact)
    (lost : World → Prop) (later : World → World → Prop) (ledger : World → Ledger) : Prop :=
  let h := answer.fst
  let r := answer.snd
  let c := p.managedWarmQueue
  let key := s!"published-{c.wireHistory}-{h.key.request}-{h.key.generation}-{h.dispatch.assignment}"
  let client : Nix.Client := ⟨nixStore, "local"⟩
  let reg := copy.registry
  let pin := copy.pin
  let t := copy.installed
  let y := copy.reading
  let name := (p.project, p.jobset)
  PooledProfile setup fleet e d election barrier budget profile p token pub cache ∧
  run.scope = name ∧ run.triggerId = token ∧ run.force = force ∧
  (∃ a, initial.register name token force submit = .ok (.accepted run false) a ∧
    initial.Recorded initial.registry name token force false raw submit a ∧ lost a ∧ later a resubmit) ∧
  (∃ b, standby.register name token force resubmit = .ok (.accepted run true) b ∧
    standby.Recorded standby.registry name token force true raw resubmit b ∧ work resubmit b = [] ∧ later b cold) ∧
  (∃ t, gateway.lookupTrigger p.project p.jobset token (some force) resubmit =
    .ok (some (.registered run.attempt.invocation.toNat true (some epoch))) t ∧ work resubmit t = []) ∧
  (∃ t, gateway.lookupTrigger p.project p.jobset token (some (!force)) resubmit =
    .ok (some .triggerConflict) t ∧ work resubmit t = []) ∧
  ChildHistory gateway run epoch item answer evaluation history ∧ ledger cold = cut ∧ Winner cut h r ∧
  (∃ a json b, run.verifyRegistration standby.registry.lookup "missing scheduled trigger" "invalid scheduled binding"
     "changed scheduled registration" true a = .ok (raw, json) b) ∧
  SignedCommit worker read workerNix target bundle answer complete signing signed committed ledger ∧
  [complete, signing, copy.publishing, signed, committed, cold].Pairwise later ∧
  NativeResult.captureWithClosureIn .named workerNix h r.result.evidence bundle signing =
    .ok (some (r, origin)) copy.publishing ∧
  origin.roots = #[r.result.artifact] ∧ r.closureSha256 = closureSha256 origin.table ∧
  DurablePublication.publish workerNix bundle.client origin target copy.publishing = .ok copy.remote signed ∧
  copy.remote.publicKey = pub ∧ target.policy.readSelector = .ok copy.remote.destinationSelector ∧
  ∃ a b release opts,
    (∃ w, IO.FS.realPath p.directory w = .ok ⟨p.directory⟩ cold) ∧
    HistoricalResult psql profile p run raw producer item answer cold a ∧
    verifyTrustOptions (some pub) a = .ok opts b ∧ opts.toList ≠ [] ∧
    Retention.openLocal nix client p.directory p.receiver "/nix/store" b = .ok (reg, release) copy.lookup ∧
    reg.lookupReference key copy.lookup = .ok none y ∧ (view y).resolve r.result.path = none ∧
    DurablePublication.recover nix ⟨nixStore, cache⟩ client ⟨p.receiver, key, "/nix/store"⟩
      r.result.artifact (some r.closureSha256) (some pub) false y = .ok copy.received copy.downloaded ∧
    reg.ensureWithVerifyOptions key copy.received opts none copy.downloaded = .ok pin t ∧
    Received p key answer origin reg pin (view t) (roots t) ∧ lost t ∧ later t retry ∧
    later cold t ∧ work cold t = [] ∧ Winner (ledger t) h r ∧
    (∃ text, String.fromUTF8? pin.handle.reference = some text) ∧
    ∃ a' b' x' y' current t' release',
      (∃ w, IO.FS.realPath p.directory w = .ok ⟨p.directory⟩ retry) ∧
      HistoricalResult psql profile p run raw producer item answer retry a' ∧
      verifyTrustOptions (some pub) a' = .ok opts b' ∧
      Retention.openLocal nix client p.directory p.receiver "/nix/store" b' = .ok (reg, release') x' ∧
      reg.lookupReference key x' = .ok (some pin.handle.reference) y' ∧
      reg.observeReferenceWithVerifyOptions pin.handle.reference "published-recover" opts y' =
        .ok (.retained current) t' ∧ current.handle = pin.handle ∧ sameMetadata current.original pin.original = true ∧
      Received p key answer origin reg current (view t') (roots t') ∧ work retry t' = [] ∧
      later cold t' ∧ work cold retry = [] ∧ work cold t' = [] ∧ Winner (ledger t') h r ∧
      (∀ z, later cold z → work cold z = [] ∧ Winner (ledger z) h r) ∧
      (∀ z, later retry z → work retry z = []) ∧
      Continuous pin t retry t' later view roots

/-- Open intermediate GET: the evaluator is already disposed, but the
single child is still pending. The aggregate may not yet report failure
or success, and no terminal output may be advertised. -/
public def FailedWithPending (gateway : Hydra.Jobset.Service) (run : DurableReceipt) (epoch : String)
    (item : SelectedIntent) (s t : World) : Prop :=
  let n := run.attempt.invocation.toNat
  ∃ detail build, gateway.run run.scope.1 run.scope.2 epoch n s = .ok (some detail) t ∧
    detail.corresponds run.scope.1 run.scope.2 epoch n ∧ detail.run.source = run.binding.source ∧
    detail.selections = run.binding.selections ∧ detail.run.evaluation.status = .failed ∧
    detail.run.evaluation.message = some "Abandoned evaluation disposed (external-termination)" ∧
    detail.run.builds = #[build] ∧ build.selection = ⟨item.origin.name, item.origin.selection⟩ ∧
    build.status = .pending ∧ build.outputPath = none ∧ build.publication = none ∧ detail.run.status = .pending

/-- Open complementary ordering to `AbandonedChild`. Observe the selected
child pending before **and after** disposal, then see its first successful
commit and cold signed recovery. No use of `HistoricalResult` is made before
that commit. The original job, actor, journal, claimant and cache still need
faithful deployment attribution. `later` is the deployment's strict order;
`registry` and `ledger` are independent readings of the child histories.
Exercise both the held (`assigned`) and awaiting-first-grant orderings. -/
public def LateCompletion {Issue : Type} (setup : Setup.Config Issue) (fleet : Setup.FleetHandle)
    (e d : DurableQueue.PostgresAdmission.Identity.Config) (election barrier : Bool)
    (psql nix nixStore : System.FilePath) (profile : Json) (p : PublishedRecovery)
    (budget : GroupEvaluationBudget.Policy) (pub cache token epoch : String) (force : Bool)
    (initial standby : DurableService) (gateway : Hydra.Jobset.Service) (run : DurableReceipt)
    (raw : Raw) (producer : Successor.Observation.Producer) (item : SelectedIntent)
    (answer : Answer) (target : Target) (origin : Receipt)
    (workerNix : System.FilePath) (bundle : Store.Realization.Bundle)
    (worker : Grpc.NixWorker (Evidenced.Decision ByteArray))
    (read : Key → IO (Completion.Observation (Evidenced.Decision ByteArray)))
    (link : ManagedWarm.GroupLink) (rule : NamedEvaluationMaterialization.Rule)
    (service : Sql.Postgres.Service) (id : Evaluator.JournalAuthority.Id) (route : RemoteEvaluator) (limit : Nat)
    (decode : Evaluator.ExecutionDecoder) (quiet : RemoteEvaluationWork.Seal → IO Bool)
    (evidence conflict : TerminationEvidence) (assigned : Bool)
    (submit resubmit before cold retry unavailable returned : World)
    (work : World → World → List ByteArray) (view : World → JobPublication.DestinationObservation Artifact String)
    (roots : World → Set Artifact) (lost : World → Prop) (later : World → World → Prop)
    (ledger : World → Ledger) (registry : World → RealizationInventory.Model) : Prop :=
  let h := answer.fst
  let assignment := if assigned then some h.dispatch.assignment else none
  let pending := PendingSelection psql profile p run raw producer item h rule assignment
  ∃ start disposed ready shown complete signing signed committed copy,
    [submit, resubmit, before, start, disposed, ready, shown, complete, signing, signed, committed, cold,
      unavailable, returned].Pairwise later ∧
    pending before start ∧
    Disposal link p budget service id run producer item h.key decode quiet evidence conflict start disposed ∧
    pending disposed ready ∧ FailedWithPending gateway run epoch item ready shown ∧
    (ledger complete).pendingDispatch h.key = some h.dispatch ∧
    RealizationInventory.Reflects (registry start) #[(item, h.key)] ∧
    (∀ a b, (a = start ∨ later start a) → later a b →
      (∃ calls, registry b = ReportMaterialization.Runtime.history (registry a) calls) ∧
      Relation.ReflTransGen GrantRecovery.State.Step (ledger a) (ledger b)) ∧
    (∀ z, (z = start ∨ later start z) → (z = signed ∨ later z signed) →
      ((assigned = false ∧ (ledger z).authority h.key = .pending none) ∨
       ((assigned = true ∨ later shown z) ∧ (ledger z).pendingDispatch h.key = some h.dispatch))) ∧
    DisposedHistory psql profile p link rule budget run epoch raw producer item answer gateway standby
      id route limit cold unavailable returned later ∧
    SignedRecovery setup fleet e d election barrier psql nix nixStore profile p budget pub cache token epoch force
      initial standby gateway run raw producer item answer (ledger cold) target origin workerNix bundle signing signed
      worker read complete committed copy .failed submit resubmit unavailable cold retry work view roots lost later ledger

end Hydra.Controller.ManagedPublication
