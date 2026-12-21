module

public import HydraWebGatewayLaws.Jobsets.NativeAttribution
public import HydraWebGatewayLaws.Jobsets.NativeAttribution.Browser
public import HydraSystemLaws.Delivery.NativePublication
public import HydraRegistryRealizationApi.RealizationRegistration
public import HydraWeb.Jobsets.Remote
public import HydraWeb.Jobsets.NativeWorker
public import HydraFoundationProof.WP
public import HydraWebGatewayLaws.Jobsets.Remote
public import HydraSystemLaws.Store.PublicationRefinement.Joint
public import HydraEvaluationLaws.Execution.JobPublication
public import HydraWorkerLaws.ExecutionAuthority.CompletionSession
public import HydraWorkerServer.Grpc
public import HydraWorkerServerLaws.Grpc
public import HydraWebGatewayLaws.Http.Endpoint
public import HydraWebGatewayLaws.Http.Historical
public import HydraWebGatewayLaws.Http.StdHttpBridge
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraAuthorityLaws.Execution.RequestResolution
import HydraDeliveryNixLaws.NamedDelivery.Listener
import HydraWebLocalLaws.Jobsets
import all HydraWeb.Jobsets.Remote
import all HydraWeb.Jobsets.NativeWorker
import all HydraWeb.Jobsets.Publication
import all HydraWeb.Jobsets.NativeAdmission
import all HydraAdmission.LiveAdmission
import all HydraWebGatewayLaws.Jobsets.NativeAttribution
import all HydraWebGatewayLaws.Http.Endpoint
import all HydraWebGatewayLaws.Http.AsyncBridge
import all HydraSystemLaws.Delivery.NativePublication
import all HydraSystemLaws.Store.PublicationRefinement.Joint
import all HydraCompletionApi.Completion
import all HydraJobsetLaws.Protocol.JobsetGateway.Handler
import all HydraAuthorityLaws.Execution.RequestResolution
import all HydraWorkerLaws.ExecutionAuthority.CompletionSession
import all HydraWorkerServerLaws.Grpc
import all HydraWorkerServer.Grpc
import all Lean.Data.Json.FromToJson.Basic

/-! Trace an advertised native path through the actual worker, publication,
destination verification, joint family reads, checked historical caller reads,
recovery replay, and historical reuse policy. -/

namespace Hydra.Web.Jobsets.NativeAttribution

open Hydra.Controller Hydra.Completion Hydra.Agent NativeWorker NativePublication Hydra.WP Std.WP
open Hydra.Web.Jobsets (Stores RemoteService RunObservation)
open RealizationHandoff (SelectedIntent)
open Hydra.Jobset (Build)

section Display
open Hydra.Evaluator
variable {pool : Pool} {key : Key} {job : Iets.Job} {output : String} {s t : World}
  {status : Observation} {realized : Option Realized} {info : Jobset.Publication} {path : String}
  {service : RemoteService} {observed : Option RunObservation}
  {intent : SelectedIntent} {build : Build} {scope : DynamicScope}

/-- Either a displayed path or a retained family member identifies the
same completed winner, journal observation and exact live handle. -/
public theorem inspected_member {reply : NativeWorker.Reply} {member : Option NativePublication.Member}
    (h : pool.inspect key job output s = .ok (reply, member) t)
    (positive : member.isSome = true ∨ ∃ info path, reply.2.2 = some (info, some path)) :
    ∃ store publication result u current,
      Pool.store pool = .inr store ∧ Pool.publication pool = some publication ∧
      Pool.completed pool store key job output s = .ok (.terminal .succeeded, some result) u ∧
      NativePublication.observe (Publication.journal publication) (Publication.destination publication)
        result u = .ok (some current) t ∧
      member = some ⟨Publication.destination publication, result, current⟩ ∧
      reply = (.terminal .succeeded, some ⟨result.receipt.result.path, some (Pool.config pool).name⟩,
        some (⟨(Publication.destination publication).name, true, none⟩, some result.receipt.result.path)) := by
  apply Triple.of_ok h; unfold Pool.inspect
  set_option experimental.vcgen true in vcgen <;> first
    | grind [Except.toOption] | (cases observed <;> dsimp only [result] at * <;> grind [Except.toOption])
private theorem pool_completed {store : ReservedEvidenceStore UInt64 UInt64 String ByteArray} {result : Completed}
    (h : Pool.completed pool store key job output s = .ok (status, some result) t) :
    ∃ expected place, Config.expected (Pool.config pool) (Pool.tools pool) job output = .ok expected ∧
      Pool.placement pool expected = .ok place ∧
      readCompleted store (place.firstCall key) s = .ok (status, some result) t := by
  apply Triple.of_ok h; unfold Pool.completed; set_option experimental.vcgen true in vcgen <;> simp_all
private theorem native
    (worker : Stores.worker (RemoteService.stores service) = some pool.observer)
    (read : RemoteService.readUnreserved service observed intent key s = .ok build t)
    (publication : build.publication = some info) (advertised : build.outputPath = some path) :
    ∃ evidence u history realized,
      WorkEvidence.decode intent s = .ok evidence u ∧
      pool.observePublication key ⟨evidence.derivationPath, evidence.outputs⟩
        intent.origin.selection u = .ok (history, realized, some (info, some path)) t ∧
      build.selection = ⟨intent.origin.name, intent.origin.selection⟩ ∧
      build.derivationPath = evidence.derivationPath ∧
      build.worker = realized.bind (·.worker) ∧
      (history = .terminal .succeeded → build.status = .succeeded) := by
  apply Triple.of_ok read; unfold RemoteService.readUnreserved
  set_option experimental.vcgen true in vcgen <;> simp_all; subst_vars
  cases ‹Option (Jobset.Publication × Option String)› with
  | none => simp_all [directBuild]
  | some pair => cases pair; simp_all [directBuild]; exact ⟨history, result, by simpa [Pool.observer] using ‹_›, rfl, rfl, rfl, by rintro rfl; rfl⟩
private theorem selected {expected : LaunchDescriptor.Expected}
    {place : LiveAdmission.Placement UInt64 UInt64 String}
    (dynamic : (Pool.config pool).dynamicScope = some scope)
    (chosen : Config.expected (Pool.config pool) (Pool.tools pool) job output = .ok expected)
    (offered : Pool.placement pool expected = .ok place) :
    expected.derivationPath = job.drvPath ∧ expected.outputName = output ∧
    expected.profile = scope.key ∧ expected.storeDir = some (Pool.tools pool).storeDir.toString ∧
    expected.originStore = some scope.originStore ∧ expected.targetStore = some scope.targetStore ∧
    LaunchDescriptor.encode expected = .ok place.descriptor ∧
    place.claimant = 0 ∧ place.operation = 0 ∧
    ∃ request : DerivationEvidence.Request (Pool.tools pool).storeDir job output,
      expected.outputPath = request.reportedPath := by
  unfold Config.expected at chosen; simp only [dynamic] at chosen
  cases he : DerivationEvidence.request (Pool.tools pool).storeDir job output <;> rw [he] at chosen <;> cases chosen
  rename_i request; unfold Pool.placement at offered; generalize eq : LaunchDescriptor.encode _ = encoded at offered
  cases encoded <;> cases offered; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, request, rfl⟩
/-- Dynamic-scope native read observation linking the decoded evidence, store
grant, destination capture, build metadata and launch descriptor checks. -/
public abbrev PublishedRead (pool : Pool) (scope : DynamicScope)
    (intent : SelectedIntent) (key : Key) (build : Build) (info : Jobset.Publication)
    (path : String) (s t : World) (store : EvidenceStore) (pub : Publication) (result : Completed)
    (current : Current (Publication.destination pub) result) (bytes : ByteArray) : Prop :=
  ∃ evidence assignment expected u v w z,
    WorkEvidence.decode intent s = .ok evidence u ∧
    Pool.store pool = .inr store ∧
    Pool.publication pool = some pub ∧
    store.authority key u = .ok (.terminal assignment .succeeded) v ∧
    store.read key v = .ok (.terminal (.succeeded bytes)) w ∧
    store.lookupGrantReceipt key 0 ⟨0, none, result.handle.dispatch.descriptor⟩ w =
      .ok (some (.recorded (.granted assignment))) z ∧
    NativePublication.observe (Publication.journal pub) (Publication.destination pub) result z =
      .ok (some current) t ∧
    current.captured (Publication.journal pub) z t ∧
    current.retained.observation.roots = #[result.receipt.result.artifact] ∧
    result.handle = ⟨key, ⟨0, 0, assignment, result.handle.dispatch.descriptor⟩⟩ ∧
    NativeResult.read result.handle bytes = some result.receipt ∧
    build.selection = ⟨intent.origin.name, intent.origin.selection⟩ ∧
    build.status = .succeeded ∧ build.worker = some (Pool.config pool).name ∧
    build.derivationPath = evidence.derivationPath ∧
    info = ⟨(Publication.destination pub).name, true, none⟩ ∧ path = result.receipt.result.path ∧
    LaunchDescriptor.encode expected = .ok result.handle.dispatch.descriptor ∧
    expected.derivationPath = evidence.derivationPath ∧ expected.outputName = intent.origin.selection ∧
    expected.profile = scope.key ∧ expected.storeDir = some (Pool.tools pool).storeDir.toString ∧
    expected.originStore = some scope.originStore ∧ expected.targetStore = some scope.targetStore ∧
    Outputs.named evidence.outputs intent.origin.selection = [expected.outputPath] ∧
    (LaunchDescriptor.decode result.handle.dispatch.descriptor = .ok (.exact expected) →
      result.receipt.result.derivationPath = build.derivationPath ∧
      result.receipt.result.outputName = intent.origin.selection ∧
      Outputs.agrees evidence.outputs intent.origin.selection path = true)
/-- Invert the internal native read for the supplied intent and key. The
protected inventory must still associate them. The receipt comparison
uses a round trip only for the descriptor encoded on this call. -/
public theorem published
    (worker : Stores.worker (RemoteService.stores service) = some pool.observer)
    (dynamic : (Pool.config pool).dynamicScope = some scope)
    (read : RemoteService.readUnreserved service observed intent key s = .ok build t)
    (publication : build.publication = some info) (advertised : build.outputPath = some path) :
    ∃ store pub result current bytes,
      PublishedRead pool scope intent key build info path s t store pub result current bytes := by
  obtain ⟨evidence, u, history, realized, decoded, hp, selection, drv, workerEq, statusEq⟩ :=
    native worker read publication advertised
  unfold Pool.observePublication at hp
  obtain ⟨⟨_, member⟩, _, inspected, done⟩ := EIO.bind_ok hp; obtain ⟨rfl, rfl⟩ := EIO.pure_ok done
  obtain ⟨store, pub, result, z, current, hs, hpub, hc, ho, _, display⟩ := inspected_member inspected (.inr ⟨_, _, rfl⟩)
  obtain ⟨hhist, hr, hi, pathEq⟩ : history = _ ∧ realized = _ ∧ info = _ ∧ path = _ :=
    by simpa only [Prod.mk.injEq, Option.some.injEq] using display
  obtain ⟨expected, place, chosen, offered, rc⟩ := pool_completed hc
  obtain ⟨drvEq, nameEq, profile, dir, origin, target, encoded, claimant, operation, request, outputEq⟩ := selected dynamic chosen offered
  obtain ⟨_, assignment, bytes, v, w, authority, readBytes, lookup, handle, receipt⟩ := readCompleted_exact rc
  refine ⟨store, pub, result, current, bytes, evidence, assignment, expected, u, v, w, z, decoded, hs, hpub, authority,
    readBytes, by rw [handle]; simpa only [LiveAdmission.Placement.firstCall, claimant, operation] using lookup, ho,
    observe_exact ho, current.exactRoot, by rw [handle]; simp only [LiveAdmission.Placement.firstCall, claimant, operation],
    receipt, selection, statusEq hhist, by rw [workerEq, hr]; rfl, drv, hi, pathEq, by rw [handle]; exact encoded,
    drvEq, nameEq, profile, dir, origin, target, by rw [outputEq]; exact request.unique, fun decodedDesc => ?_⟩
  obtain ⟨a, b, c⟩ := result.receipt.known_output decodedDesc
  exact ⟨a.trans (drvEq.trans drv.symm), b.trans nameEq,
    (request.agrees_iff path).mpr fun literal mem => (c literal (outputEq.trans mem)).symm.trans pathEq.symm⟩
/-- Fixed-profile gateway display linking a reported path to the historical
grant assignment, launch descriptor and profile agreement. -/
public abbrev FixedDisplay (pool : Pool) (store : ReservedStore) (intent : SelectedIntent)
    (key : Key) (build : Build) (path : String) (s t : World)
    (assignment : Authorized.Assignment) (descriptor : String) (d e : World) : Prop :=
  build.status = .succeeded ∧ build.worker = some (Pool.config pool).name ∧
  ∃ profile ∈ (Pool.config pool).profiles, ∃ evidence,
    WorkEvidence.decode intent s = .ok evidence d ∧
    store.authority key d = .ok (.terminal assignment .succeeded) e ∧
    store.lookupGrantReceipt key 0 ⟨0, none, descriptor⟩ e =
      .ok (some (.recorded (.granted assignment))) t ∧
    LaunchDescriptor.encode (Profile.expected profile (Pool.tools pool)) = .ok descriptor ∧
    build.selection = ⟨intent.origin.name, intent.origin.selection⟩ ∧
    build.derivationPath = evidence.derivationPath ∧ profile.derivationPath = build.derivationPath ∧
    profile.outputName = build.selection.output ∧ profile.outputPath = path ∧
    OutputPath.agrees evidence.outputs build.selection.output path = true
private theorem recheck {store pub result u}
    (evidenced : Pool.store pool = .inr store)
    (installed : Pool.publication pool = some pub)
    (done : Pool.completed pool store key job output s = .ok (.terminal .succeeded, some result) u) :
    let checked := (NativePublication.observe (Publication.journal pub)
      (Publication.destination pub) result).toBaseIO u
    let path := checked.val.toOption.bind fun live =>
      live.map fun _ => result.receipt.result.path
    let message := match checked.val with
      | .ok (some _) => none
      | .ok none => some "Current retention is unconfirmed"
      | .error _ => some "Current retention verification failed"
    pool.observePublication key job output s = .ok (.terminal .succeeded,
      some ⟨result.receipt.result.path, some (Pool.config pool).name⟩,
      some (⟨(Publication.destination pub).name, path.isSome, message⟩, path)) checked.state := by
  unfold Pool.observePublication Pool.inspect
  simp only [evidenced, installed, bind_assoc]; rw [EIO.bind_of_ok _ done]; dsimp only; simp only [bind_assoc]
  cases hx : NativePublication.observe (Publication.journal pub) (Publication.destination pub) result u with
  | error err v =>
    have hCur : (liftM (NativePublication.observe (Publication.journal pub) (Publication.destination pub) result >>=
        fun o => pure (o.map fun c => (⟨Publication.destination pub, result, c⟩ : NativePublication.Member))).toBaseIO :
        IO _) u = .ok (.error err) v := by rw [EIO.lift_BaseIO_eq, EIO.toBaseIO_eq, EIO.bind_of_error _ hx]
    erw [EIO.bind_of_ok _ hCur, EIO.toBaseIO_eq_error.mpr hx]
    exact (EIO.bind_of_ok _ (EIO.pure_eq _ v)).trans (EIO.pure_eq _ v)
  | ok answer v =>
    have hCur : (liftM (NativePublication.observe (Publication.journal pub) (Publication.destination pub) result >>=
        fun o => pure (o.map fun c => (⟨Publication.destination pub, result, c⟩ : NativePublication.Member))).toBaseIO :
        IO _) u = .ok (.ok (answer.map fun c => (⟨Publication.destination pub, result, c⟩ : NativePublication.Member))) v := by
      rw [EIO.lift_BaseIO_eq, EIO.toBaseIO_eq, EIO.bind_of_ok _ hx, EIO.pure_eq]
    erw [EIO.bind_of_ok _ hCur, EIO.toBaseIO_eq_ok.mpr hx]
    cases answer <;> exact (EIO.bind_of_ok _ (EIO.pure_eq _ v)).trans (EIO.pure_eq _ v)
end Display
section Destination
open Hydra.Evaluator Hydra.Store Hydra.Store.PublicationEvidence Hydra.Store.PublicationRefinement
open Hydra.Store.PublicationRefinement.Joint Hydra.JobPublication Hydra.Availability
open Lean (Json fromJson?)
open Hydra.Realization (Interpretation)
open Hydra.JobPublication (DestinationObservation)
variable {target : Destination} {result : Completed} {journal : NativePublication.Journal} {s t : World}

/-- The configured destination indexes the observation by the dispatch
and retention handle. All semantic conclusions use the same final query. -/
public def Receiving (target : Destination) (result : Completed) (root : Artifact)
    (pin : Retention.Retained) (registry : Retention.Registry) (tag : String) (t : World) : Prop :=
  target.targets result registry pin.handle.key ∧
    pin.observation.roots = #[root] ∧
    VerifiedRead registry tag pin t ∧
    ∀ view : DestinationObservation Artifact String, Interprets registry tag pin t view →
      view.resolve root.path = some root ∧
      AddressedClosure.usable view.references view.resolve view.accepted {root} ∧
      referenceClosure view.resolved.refersTo {root} =
        referenceClosure (recordedView pin.original).resolved.refersTo {root} ∧
      referenceClosure view.resolved.refersTo {root} ⊆ view.accepted
private theorem receiving_capture {current : Current target result} {registry : Retention.Registry}
    {tag : String} {a b : World}
    (configured : target.targets result registry current.retained.handle.key)
    (captured : PublicationEvidence.capture registry.nix registry.client
      ⟨registry.destination, tag, registry.storeDir⟩ current.retained.observation.roots
      (some current.retained.original) a = .ok current.retained.observation b) :
    Receiving target result result.receipt.result.artifact current.retained registry tag b := by
  have verified := retained_read captured; refine ⟨configured, current.exactRoot, verified, fun view meaning => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, verify, last, same⟩ := capture_calls captured
  obtain ⟨rows, trusted⟩ := meaning _ _ _ _ verify last
  have coherent := verified_rows (receiver := view) same rows trusted
  have usable := current.retained.observation.usable coherent; obtain ⟨closure, accepted⟩ := verified.closure meaning
  have roots : {x | x ∈ current.retained.observation.roots} = ({result.receipt.result.artifact} : Set Artifact) := by
    ext x; simp [current.exactRoot]
  rw [roots] at usable closure accepted; refine ⟨?_, usable, closure, closure.symm ▸ accepted⟩
  have checked := current.retained.observation.checked; simp only [checkClosure, Bool.and_eq_true] at checked
  obtain ⟨_, found, identity⟩ := Option.map_eq_some_iff.mp <| of_decide_eq_true <|
    Array.all_eq_true_iff_forall_mem.mp checked.1.2 result.receipt.result.artifact (by simp [current.exactRoot])
  exact (coherent found).1.trans (congrArg some identity)
/-- A retained native read identifies the exact root, including NAR hash
and size. The final recursive query must be interpreted together with
verification, including all addresses and direct references. -/
public theorem receiving {current : Current target result}
    (observed : NativePublication.observe journal target result s = .ok (some current) t) :
    ∃ registry tag b, Receiving target result result.receipt.result.artifact current.retained registry tag b := by
  obtain ⟨registry, tag, _, _, configured, _, _, _, a, b, captured⟩ := observe_exact observed
  rw [← current.exactRoot] at captured; exact ⟨registry, tag, b, receiving_capture configured captured⟩
/-- Evidence for this journal, result and exact reference at the commit
callback's input and output states. The default requires a positive reply. -/
public abbrev LinkEvidence := NativePublication.Journal → Completed → ByteArray → World → World → Prop
/-- The final recursive query ends at `b`. Its selector is the configured
receiver's. No exclusion is assumed between that read and journal commit. -/
public def AcceptedCapture (journal : NativePublication.Journal) (target : Destination)
    (result : Completed) (current : Current target result) (registry : Retention.Registry)
    (tag : String) (s b t : World) (evidence : LinkEvidence := Journal.accepted) : Prop :=
  Receiving target result result.receipt.result.artifact current.retained registry tag b ∧
  current.retained.observation.selector = registry.client.store ∧
  result.receipt.result.storeDir = registry.storeDir.toString ∧
  ∃ v x y a, journal.read result s = .ok none v ∧
    registry.observeReference current.retained.handle.reference tag x = .ok (.retained current.retained) y ∧
    PublicationEvidence.capture registry.nix registry.client
      ⟨registry.destination, tag, registry.storeDir⟩ current.retained.observation.roots
      (some current.retained.original) a = .ok current.retained.observation b ∧
    evidence journal result current.retained.handle.reference y t
/-- Only the capture branch supplies verification. A historical replay
compares the root and reference without requiring current retention. -/
public theorem publish_at_capture
    (ok : NativePublication.publish journal target result s = .ok true t) :
    (∃ registry key ref v, target.targets result registry key ∧
      result.receipt.result.storeDir = registry.storeDir.toString ∧
      journal.read result s = .ok (some ref) v ∧
      registry.matchesReferenceWithClosure key ref #[result.receipt.result.artifact] result.receipt.closureSha256? v = .ok true t) ∨
    ∃ current registry tag b, AcceptedCapture journal target result current registry tag s b t := by
  obtain ⟨registry, key, ref, v, configured, scope, prior | fresh⟩ := publish_exact ok
  · exact .inl ⟨registry, key, ref, v, configured, scope, prior⟩
  obtain ⟨read, current, tag, x, y, _, _, observed, ⟨a, b, captured⟩, accepted⟩ := fresh
  subst key ref; rw [← current.exactRoot] at captured
  exact .inr ⟨current, registry, tag, b, receiving_capture configured captured,
    (capture_result captured).2.1, scope, v, x, y, a, read, observed, captured, accepted⟩
/-- A fresh successful observation under the same configuration recovers
the exact handle if the journal returns the accepted link. Only equality
of the two reachable sets also needs the registry to preserve the bound
metadata. Each capture has its own final query and interpretation. -/
public theorem AcceptedCapture.recheck {journal later : NativePublication.Journal}
    {before now : Current target result} {registry : Retention.Registry} {tag : String}
    {b x y : World} {evidence : LinkEvidence}
    (first : AcceptedCapture journal target result before registry tag s b t evidence)
    (again : NativePublication.observe later target result x = .ok (some now) y)
    (link : ∀ ref u read v, evidence journal result ref u t →
      later.read result x = .ok (some read) v → ref = read) :
    before.retained.handle = now.retained.handle ∧
    now.retained.observation.selector = registry.client.store ∧
    ∃ fresh z, Receiving target result result.receipt.result.artifact now.retained registry fresh z ∧
      (∃ u v a, later.read result x = .ok (some now.retained.handle.reference) u ∧
        registry.observeReference now.retained.handle.reference fresh v = .ok (.retained now.retained) y ∧
        PublicationEvidence.capture registry.nix registry.client
          ⟨registry.destination, fresh, registry.storeDir⟩ now.retained.observation.roots
          (some now.retained.original) a = .ok now.retained.observation z) ∧
      ∀ previous view, Interprets registry tag before.retained b previous →
        Interprets registry fresh now.retained z view →
        sameMetadata now.retained.original before.retained.original = true →
        let root := result.receipt.result.artifact
        referenceClosure view.resolved.refersTo {root} =
          referenceClosure previous.resolved.refersTo {root} ∧
        ∀ lost, usable view.resolved.refersTo (view.accepted \ lost) {root} ↔
          Disjoint (referenceClosure previous.resolved.refersTo {root}) lost := by
  obtain ⟨prior, _, _, _, _, _, _, _, observed, _, accepted⟩ := first
  obtain ⟨other, fresh, u, v, configured, _, read, live, a, z, captured⟩ := observe_exact again
  have same : registry = other := prior.1.1.symm.trans configured.1; subst other
  have decoded := (NamedReceipt.Handoff.active_capture observed).1
  rw [link _ _ _ _ accepted read] at decoded; rw [← now.exactRoot] at captured
  have current := receiving_capture configured captured
  refine ⟨Except.ok.inj (decoded.symm.trans (NamedReceipt.Handoff.active_capture live).1),
    (capture_result captured).2.1, fresh, z, current, ⟨u, v, a, read, live, captured⟩, ?_⟩
  intro previous view oldMeaning newMeaning stable root
  have roots : {a | a ∈ before.retained.observation.roots} = ({root} : Set Artifact) := by ext a; simp [before.exactRoot, root]
  have replay := fun lost => prior.2.2.1.replay oldMeaning current.2.2.1 newMeaning (now.exactRoot.trans before.exactRoot.symm) stable lost
  simp only [roots] at replay; exact ⟨(replay ∅).1, fun lost => (replay lost).2⟩
/-- Acknowledgment by the publishing command, including replay. The
capture may precede this invocation. A replay reads the exact original
reference and checks its binding to this dispatch and artifact. -/
public def Acknowledged (journal : NativePublication.Journal) (target : Destination)
    (result : Completed) (current : Current target result) (registry : Retention.Registry)
    (tag : String) (s b t : World) (evidence : LinkEvidence := Journal.accepted) : Prop :=
  NativePublication.publish journal target result s = .ok true t ∧
  ∃ original start stop, AcceptedCapture original target result current registry tag start b stop evidence ∧
    ((original = journal ∧ start = s ∧ stop = t) ∨
      ∃ v, journal.read result s = .ok (some current.retained.handle.reference) v ∧
        registry.matchesReferenceWithClosure current.retained.handle.key current.retained.handle.reference
          #[result.receipt.result.artifact] result.receipt.closureSha256? v = .ok true t)
/-- A positive journal read needs an authentic earlier command on a
missing link. The protected history relates its commit to this read.
No assumption about availability at the later command is used. -/
public theorem acknowledged
    (ok : NativePublication.publish journal target result s = .ok true t)
    (history : ∀ ref v, journal.read result s = .ok (some ref) v →
      ∃ original start u stop,
        original.read result start = .ok none u ∧
        NativePublication.publish original target result start = .ok true stop ∧
        ∀ saved y, original.accepted result saved y stop → saved = ref) :
    ∃ current registry tag b, Acknowledged journal target result current registry tag s b t := by
  rcases publish_at_capture ok with ⟨registry, key, ref, v, configured, _, read, matched⟩ | ⟨current, registry, tag, b, fresh⟩
  · obtain ⟨original, start, _, stop, missing, published, link⟩ := history ref v read
    rcases publish_at_capture published with ⟨_, _, _, _, _, _, previous, _⟩ | ⟨current, other, tag, b, fresh⟩
    · rw [missing] at previous; cases previous
    have same := fresh.1.1; have registryEq := configured.1.symm.trans same.1; have keyEq := configured.2.symm.trans same.2
    obtain ⟨_, _, _, _, _, _, _, accepted⟩ := fresh.2.2.2
    have saved := link _ _ accepted; subst registry key ref
    exact ⟨current, other, tag, b, ok, original, start, stop, fresh, .inr ⟨v, read, matched⟩⟩
  · exact ⟨current, registry, tag, b, ok, journal, s, t, fresh, .inl ⟨rfl, rfl, rfl⟩⟩
/-- A fresh successful command has its own acceptance. For a retry, an
insertion from the protected history can establish the original link
even if that call returned an I/O error instead of a positive reply. -/
public def linked (inserted : LinkEvidence) : LinkEvidence := fun original result ref y stop =>
  original.accepted result ref y stop ∨
    (inserted original result ref y stop ∧
      ∃ cause, original.replied result ref y (.error cause stop))
/-- Relate a replay read to the exact command that inserted this link.
Only a replay needs history. The provider identifies the original write. -/
public def InsertionHistory (inserted : LinkEvidence) (journal : NativePublication.Journal)
    (target : Destination) (result : Completed) (s : World) : Prop :=
  ∀ ref v, journal.read result s = .ok (some ref) v →
  ∃ original start y stop, Issued original target result ref start y ∧
    inserted original result ref y stop ∧
    (NativePublication.publish original target result start = .ok true stop ∨
      ∃ cause, NativePublication.publish original target result start = .error cause stop)
local notation "View" => DestinationObservation Artifact String
/-- Follow the protected steps of the native receipt to the receiving observation. -/
public abbrev ProtectedUntil := Hydra.Store.PublicationRefinement.Joint.ProtectedUntil
/-- The native handoff uses the shared registration preservation law. -/
public theorem ProtectedUntil.present {receipt first last}
    (steps : ProtectedUntil receipt first last) (initial : Present receipt first) :
    Present receipt last := Hydra.Store.PublicationRefinement.Joint.ProtectedUntil.present steps initial
/-- The ordinary gateway and registration codec round trip this particular
positive job. Sharded evidence has a different envelope. -/
public def OrdinaryCodec (job : Iets.Job) : Prop :=
  ∃ text json, String.fromUTF8? (WorkEvidence.encode job.drvPath job.outputs) = some text ∧
    Json.parse text = .ok json ∧ (json.getObjVal? "parent").isOk = false ∧
    fromJson? json = .ok (⟨job.drvPath, job.outputs, none⟩ : WorkEvidence)
/-- An exact worker receipt, the gateway's displayed fields and a single
receiving observation. The terminal bytes and live store evidence are
separate, even on a replay of the same assignment. -/
public def AtDestination (x : Sample) (job : Iets.Job) (route : DynamicScope)
    (pool : Pool) (build : Jobset.Build) (info : Jobset.Publication) (path : String) : Prop :=
  build.selection = ⟨x.name, x.output⟩ ∧ build.status = .succeeded ∧
  build.derivationPath = job.drvPath ∧ x.receipt.result.derivationPath = job.drvPath ∧
  x.receipt.result.outputName = x.output ∧ x.receipt.result.path = path ∧
  Outputs.agrees job.outputs x.output path = true ∧
  ∃ pub result current expected store s t u registry tag b,
    Pool.publication pool = some pub ∧ info = ⟨(Publication.destination pub).name, true, none⟩ ∧
    Pool.store pool = .inr store ∧ store.read x.handle.key s = .ok (.terminal (.succeeded x.bytes)) t ∧
    result.handle = x.handle ∧ result.receipt.result = x.receipt.result ∧
    LaunchDescriptor.decode x.handle.dispatch.descriptor = .ok (.exact expected) ∧
    expected.profile = route.key ∧ expected.originStore = some route.originStore ∧
    expected.targetStore = some route.targetStore ∧
    NativePublication.observe (Publication.journal pub) (Publication.destination pub) result u =
      .ok (some current) b ∧
    ∃ final, Receiving (Publication.destination pub) result x.receipt.result.artifact
      current.retained registry tag final
open ReportMaterialization
open RemoteEvaluationWork (Descriptor)
local notation "Event" => Iets.Report × String
local notation "Checkpoint" => Core.State ByteArray Nat String (Array String) Event Iets.Job Iets.Diagnostic EvaluationOutcome
local notation "Page" => Core.Progress ByteArray Nat String (Array String) Event Iets.Job Iets.Diagnostic EvaluationOutcome String ByteArray
local notation "Register" => RealizationHandoff.Registry Journal.Attempt (List String) String ByteArray
local notation "Note" => Intent → Key → IO Unit
local notation "Reader" => Journal.Reader ByteArray Event EvaluationOutcome
variable {r : DurableReceipt} {x : Sample} {scope : Hydra.Web.Jobsets.Scope} {token authority : String}
  {pool : EvaluationAdmission.Pool} {endpoint : Hydra.Evaluator.Grpc.Endpoint} {reconstructionBytes : Nat}
  {p : EvaluationAdmission.Producer} {s t u v : World} {registry : Register} {note : Note}
  {reader : Reader} {prior : Checkpoint} {limit : Nat} {progress : Page} {a b : World}
end Destination

section Caller
open DurableService Hydra.Web.Http.ReadRecovery Hydra.Agent.ExecutionAuthority.CompletionHistory
open Hydra.Store.PublicationEvidence Hydra.Store.PublicationRefinement
open Hydra.Controller.RealizationInventory (Reflects Registered)
open Hydra.Web.Http.StdHttpBridge (bodyData)
open Hydra.Web.Http.Observation (callerTraces_eq submit_registered_iff historical_ok_iff
  handleRequest dispatched historical_body_iff)
open Hydra.Protocol.JobsetGateway (callerTraces replies endpointLts exchange_trace)
open Hydra.Agent.ExecutionAuthority (Worker)
open Hydra.Agent.Grpc (InterpretedCompletion interpreted_completion interpret completeEvidenced)
open Lean (Json toJson)
open Hydra.JobPublication (DestinationObservation)
open Std.Async (ContextAsync EAsync MaybeTask)
local notation "Raw" => JobsetRunRegistry.Run ByteArray ByteArray
local notation "Port" => JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray
local notation "Log" => Hydra.AuthorityPromotion.State (ByteArray × Raw)
local notation "View" => Hydra.Protocol.JobsetRegistryRead.Snapshot ByteArray ByteArray ByteArray ByteArray
local notation "Issued" => Hydra.Protocol.JobsetRegistration.Service.Command (ByteArray × ByteArray)
  ByteArray ByteArray → Evaluator.Journal.Attempt → Prop
local notation "Native" => Worker UInt64 UInt64 String Store.Realization.Bundle (Evidenced.Decision ByteArray)
local notation "Reader" => Key → IO (Evidenced.Observation ByteArray)
local notation "LedgerRead" => GrantRecovery.State UInt64 UInt64 String
variable {service : RemoteService} {pool : NativeWorker.Pool} {scope : DynamicScope}
  {build : Build} {i : Nat} {info : Jobset.Publication} {path : String} {s : World}
/-- Shared trigger registration and durable history read observation. -/
public abbrev TriggerHistory (initial : DurableService) (old : Port)
    (wake : DurableReceipt → BaseIO Bool) (p n token epoch : String)
    (force replayed : Bool) (id : Nat) (s b c : World)
    (reader : (r : DurableReceipt) → IO (Displayed r))
    (r : Matched (p, n) token force) (detail : Jobset.RunDetail)
    (post : World → Prop) : Prop :=
  ∃ (run : Raw) (u : World) (shown : Displayed r.val),
    initial.Recorded old (p, n) token force replayed run s u ∧
    Decodes (p, n) token run r.val ∧ post (wake r.val u).state ∧
    r.val.attempt.invocation.toNat = id ∧ r.val.binding.producer.historyEpoch = some epoch ∧
    reader r.val b = .ok shown c ∧
    detail = ⟨p, n, epoch, r.val.binding.selections, shown.val, restartParent r.val⟩
/-- Shared gateway store, capture and receipt agreement for a committed native completion. -/
public abbrev CommitDisplay (pool : Pool) (intent : SelectedIntent) (build : Build) (path : String)
    (h : NativeResult.Dispatch) (echo : Control.Evidence) (bytes : ByteArray)
    (receipt : NativeResult.Receipt h) (pub : Publication) (result : Completed)
    (current : Current (Publication.destination pub) result) (s t : World) : Prop :=
  ∃ store evidence q v w z,
    receipt.result.evidence = echo ∧
    WorkEvidence.decode intent s = .ok evidence q ∧
    Pool.store pool = .inr store ∧
    store.authority h.key q = .ok (.terminal h.dispatch.assignment .succeeded) v ∧
    store.read h.key v = .ok (.terminal (.succeeded bytes)) w ∧
    store.lookupGrantReceipt h.key h.dispatch.operation
      ⟨h.dispatch.claimant, none, h.dispatch.descriptor⟩ w =
        .ok (some (.recorded (.granted h.dispatch.assignment))) z ∧
    NativeResult.read result.handle bytes = some result.receipt ∧
    Pool.publication pool = some pub ∧
    NativePublication.observe (Publication.journal pub) (Publication.destination pub) result z =
      .ok (some current) t ∧
    current.captured (Publication.journal pub) z t ∧
    result.handle = h ∧ result.receipt.result = receipt.result ∧
    current.retained.observation.roots = #[receipt.result.artifact] ∧
    path = receipt.result.path ∧ path = echo.outputPath ∧ build.status = .succeeded
/-- Indexed inventory row matching the invocation attempt and faithful to committed registrations. -/
public abbrev AttributedRow (service : RemoteService) (observed : Option RunObservation)
    (all : Array (SelectedIntent × Key)) (r : DurableReceipt) (i : Nat) (build : Build)
    (row : SelectedIntent × Key) : Prop :=
  (all.filter (·.1.origin.attempt == r.attempt))[i]? = some row ∧
  ReadRow service observed all r row build ∧
  ∀ base calls prior, Registered base calls prior →
    Reflects (ReportMaterialization.Runtime.history base calls) all →
    prior.1.origin = ⟨r.attempt, build.selection.name, build.selection.output⟩ → row = prior
private theorem TriggerHistory.weaken {initial : DurableService} {old : Port}
    {wake : DurableReceipt → BaseIO Bool} {p n token epoch : String}
    {force replayed : Bool} {id : Nat} {s b c : World}
    {reader : (r : DurableReceipt) → IO (Displayed r)}
    {r : Matched (p, n) token force} {detail : Jobset.RunDetail} {P Q : World → Prop}
    (h : TriggerHistory initial old wake p n token epoch force replayed id s b c reader r detail P)
    (imp : ∀ w, P w → Q w) :
    TriggerHistory initial old wake p n token epoch force replayed id s b c reader r detail Q := by
  obtain ⟨run, u, shown, rec, dec, post, num, era, rd, det⟩ := h
  exact ⟨run, u, shown, rec, dec, imp _ post, num, era, rd, det⟩
private theorem prior_eq {observed : Option RunObservation} {all : Array (SelectedIntent × Key)}
    {receipt : DurableReceipt} {row prior : SelectedIntent × Key} {start calls}
    (queried : ReadRow service observed all receipt row build)
    (committed : Registered start calls prior)
    (sound : Reflects (ReportMaterialization.Runtime.history start calls) all)
    (origin : prior.1.origin = ⟨receipt.attempt, build.selection.name, build.selection.output⟩) :
    row = prior := by
  have equal : prior.1.origin = row.1.origin := by rw [origin, queried.selection, ← queried.attempt]
  have historical := committed.retained; rw [equal, sound _ queried.member] at historical
  rcases row with ⟨⟨_, _, _⟩, _⟩; rcases prior with ⟨⟨_, _, _⟩, _⟩; cases historical; cases equal; rfl
private theorem attributed_at {observed : Option RunObservation}
    {all : Array (SelectedIntent × Key)} {r : DurableReceipt} {builds : Array Build}
    (pairs : List.Forall₂ (ReadRow service observed all r) (all.filter (·.1.origin.attempt == r.attempt)).toList builds.toList)
    (atIndex : builds[i]? = some build) :
    ∃ row, AttributedRow service observed all r i build row ∧ ReadRow service observed all r row build := by
  obtain ⟨right, rfl⟩ := Array.getElem?_eq_some_iff.mp atIndex
  have left := lt_of_lt_of_eq right (by simpa only [Array.length_toList] using pairs.length_eq.symm)
  have queried : ReadRow service observed all r (all.filter (·.1.origin.attempt == r.attempt))[i] builds[i] := by
    simpa only [List.get_eq_getElem, Array.getElem_toList] using
      pairs.get (i := i) (by simpa only [Array.length_toList] using left) (by simpa using right)
  exact ⟨_, ⟨Array.getElem?_eq_some_iff.mpr ⟨left, rfl⟩, queried, fun _ _ _ => prior_eq queried⟩, queried⟩
/-- Locate the worker's guard in a history that issued the entire dispatch,
including its operation and descriptor. The common cut may follow more
ledger transitions. No gateway read enters this premise. -/
public def WriterProjection (cut : Ledger) (writer : Native) (reader : Reader)
    (nix : System.FilePath) (h : NativeResult.Dispatch) (echo : Control.Evidence)
    (a b : World) : Prop :=
  ∀ receipt history u phase bundle v w,
    reader h.key a = .ok history u →
    (history = .unknown ∨ history = .pending ∨ history = .terminal .cancelled) →
    writer.observe h u = .ok (some ⟨phase, some (.ok bundle)⟩) v →
    NativeResult.capture nix h echo bundle v = .ok (some receipt) w →
    writer.Guard h (.succeeded receipt.encode) .committed w b →
    ∃ first prior : Ledger,
      let step := prior.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded receipt.encode)
      first.authority.pendingDispatch h.key = some h.dispatch ∧
      Relation.ReflTransGen Step first prior ∧ step.1 = .committed ∧
      Relation.ReflTransGen Step step.2 cut
/-- Locate the terminal read on the gateway's own store at or after the
cut. This premise receives only the key, without a worker receipt. -/
public def GatewayProjection (cut : Ledger) (pool : Pool) (intent : SelectedIntent)
    (key : Key) (s : World) : Prop :=
  ∀ store bytes evidence q assignment v w,
    WorkEvidence.decode intent s = .ok evidence q →
    Pool.store pool = .inr store →
    store.authority key q = .ok (.terminal assignment .succeeded) v →
    store.read key v = .ok (.terminal (.succeeded bytes)) w →
    ∃ after : Ledger, Relation.ReflTransGen Step cut after ∧
      after.read key = .terminal (.succeeded bytes)
/-- Worker completion and gateway projections determine the committed receipt and capture. -/
public abbrev CommitClaim (pool : Pool) (prior : SelectedIntent) (build : Build) (path : String)
    (h : NativeResult.Dispatch) (x y : World)
    (extra : ∀ {pub result}, NativeResult.Receipt h →
      Current (Publication.destination pub) result → Prop := fun {_ _} _ _ => True) : Prop :=
  ∀ (writer : Native) (reader : Reader) (cut : Ledger) (nix : System.FilePath)
    (echo : Control.Evidence) (j k : World),
    InterpretedCompletion writer reader nix h echo .committed j k →
    (∀ receipt history m, reader h.key j = .ok history m →
      Agent.Grpc.Completion.Fresh writer nix h echo receipt .committed m k →
      NativeResult.read h receipt.encode = some receipt) →
    WriterProjection cut writer reader nix h echo j k → GatewayProjection cut pool prior h.key x →
    ∃ (receipt : NativeResult.Receipt h), ∃ history m pub result current,
      reader h.key j = .ok history m ∧
      Agent.Grpc.Completion.Fresh writer nix h echo receipt .committed m k ∧
      completed cut h.key = some (.completed h (.succeeded receipt.encode)) ∧
      CommitDisplay pool prior build path h echo receipt.encode receipt pub result current x y ∧ extra receipt current
private theorem commit_display_of_published
    {observed : Option RunObservation} {intent : SelectedIntent}
    {cut : Ledger} {h : NativeResult.Dispatch} {echo : Control.Evidence} {t : World}
    (worker : Stores.worker (RemoteService.stores service) = some pool.observer)
    (dynamic : (Pool.config pool).dynamicScope = some scope)
    (read : RemoteService.readUnreserved service observed intent h.key s = .ok build t)
    (publication : build.publication = some info) (advertised : build.outputPath = some path)
    (reads : GatewayProjection cut pool intent h.key s)
    {receipt : NativeResult.Receipt h} {bytes : ByteArray} (same : receipt.result.evidence = echo)
    (atCut : cut.read h.key = .terminal (.succeeded bytes))
    (decoded : NativeResult.read h bytes = some receipt) :
    ∃ pub result current,
      CommitDisplay pool intent build path h echo bytes receipt pub result current s t := by
  obtain ⟨store, pub, result, current, _, evidence, assignment, _, q, v, w, z, checked, stores,
    pubs, authority, seen, lookup, now, captured, root, dispatch, decodedRec, _, status, _, _, _, shown, _⟩ :=
    published worker dynamic read publication advertised
  obtain ⟨_, steps, later⟩ := reads store _ evidence q assignment v w checked stores authority seen
  cases (retained steps atCut).symm.trans later
  obtain ⟨handle, contents⟩ := Agent.Grpc.Completion.read_unique decodedRec decoded
  refine ⟨pub, result, current, store, evidence, q, v, w, z, same, checked, stores,
    (by rw [← handle, dispatch]; exact authority), seen, (by rw [← handle, dispatch]; exact lookup),
    decodedRec, pubs, now, captured, handle, contents, by rw [root, contents], by rw [shown, contents],
    by rw [shown, contents, ← same]; rfl, status⟩
/-- A committed interpreter call and a path advertised for the same key
agree on the full dispatch and native result. The round trip concerns
only the receipt made by this call. The adapter still has to justify the
projections and the origin of the supplied intent and key. -/
public theorem advertised_commit
    {observed : Option RunObservation} {intent : SelectedIntent}
    {writer : Native} {reader : Reader} {cut : Ledger}
    {nix : System.FilePath} {h : NativeResult.Dispatch} {echo : Control.Evidence} {a b t : World}
    (called : InterpretedCompletion writer reader nix h echo .committed a b)
    (worker : Stores.worker (RemoteService.stores service) = some pool.observer)
    (dynamic : (Pool.config pool).dynamicScope = some scope)
    (read : RemoteService.readUnreserved service observed intent h.key s = .ok build t)
    (publication : build.publication = some info) (advertised : build.outputPath = some path)
    (roundtrip : ∀ receipt history u, reader h.key a = .ok history u →
      Agent.Grpc.Completion.Fresh writer nix h echo receipt .committed u b →
      NativeResult.read h receipt.encode = some receipt)
    (writes : WriterProjection cut writer reader nix h echo a b)
    (reads : GatewayProjection cut pool intent h.key s) :
    ∃ (receipt : NativeResult.Receipt h), ∃ history u pub result current,
      reader h.key a = .ok history u ∧
      Agent.Grpc.Completion.Fresh writer nix h echo receipt .committed u b ∧
      completed cut h.key = some (.completed h (.succeeded receipt.encode)) ∧
      CommitDisplay pool intent build path h echo receipt.encode receipt pub result current s t := by
  obtain ⟨receipt, same, branch⟩ := interpreted_completion called (.inl rfl)
  rcases branch with ⟨bad, _⟩ | ⟨history, u, first, eligible, fresh⟩; · cases bad
  have checkedWrite := fresh; obtain ⟨phase, bundle, o, p, obs, _, _, capture, guard⟩ := checkedWrite
  obtain ⟨_, _, pending, prefixSteps, accepted, future⟩ := writes receipt history u phase bundle o p first eligible obs capture guard
  obtain ⟨confirmedAt, atCut, _⟩ := confirmed pending prefixSteps (.inl accepted) future
  obtain ⟨pub, result, current, cd⟩ := commit_display_of_published worker dynamic read publication
    advertised reads same atCut (roundtrip receipt history u first fresh)
  exact ⟨receipt, history, u, pub, result, current, first, fresh, confirmedAt, cd⟩
/-- Project just the handler's initial read. A concurrent positive guard
with an earlier pending read need not satisfy this premise. -/
public def RetryProjection (cut : Ledger) (reader : Reader) (key : Key) (a : World) : Prop :=
  ∀ answer u, reader key a = .ok answer u →
    ∃ after : Ledger, Relation.ReflTransGen Step cut after ∧ after.read key = answer
private theorem session_read {h : NativeResult.Dispatch} {cut : Ledger} {bytes : ByteArray}
    (session : completed cut h.key = some (.completed h (.succeeded bytes))) :
    cut.read h.key = .terminal (.succeeded bytes) := by
  unfold ExecutionAuthority.CompletionHistory.completed at session; split at session
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at session; obtain ⟨_, _, _, _, session⟩ := session
    split at session
    · simp only [Option.bind_eq_some_iff] at session; obtain ⟨_, _, eq⟩ := session
      injection Option.some.inj eq with _ same; rwa [← same]
    · cases session
  · cases session
/-- A positive handler answer obtained after the completed session can
only replay the stored receipt. Its final world is the read's final world.
The handler itself supplies the successful decoding. -/
public theorem recovered_completion
    {writer : Native} {reader : Reader} {cut : Ledger} {bytes : ByteArray}
    {nix : System.FilePath} {h : NativeResult.Dispatch} {echo : Control.Evidence} {a b : World}
    {status : Authorized.ResolveResult}
    (session : completed cut h.key = some (.completed h (.succeeded bytes)))
    (called : InterpretedCompletion writer reader nix h echo status a b)
    (positive : status = .committed ∨ status = .alreadyCommitted)
    (retry : RetryProjection cut reader h.key a) :
    status = .alreadyCommitted ∧ ∃ receipt : NativeResult.Receipt h,
      bytes = receipt.encode ∧ receipt.result.evidence = echo ∧
      reader h.key a = .ok (.terminal (.succeeded bytes)) b ∧
      NativeResult.read h bytes = some receipt := by
  obtain ⟨receipt, same, branch⟩ := interpreted_completion called positive
  have terminal : ∀ answer u, reader h.key a = .ok answer u → answer = .terminal (.succeeded bytes) := fun answer u read =>
    let ⟨_, steps, seen⟩ := retry answer u read; seen.symm.trans (retained steps (session_read session))
  rcases branch with ⟨already, read, decoded⟩ | ⟨_, _, read, eligible, _⟩
  · cases terminal _ _ read; exact ⟨already, receipt, rfl, same, read, decoded⟩
  · rw [terminal _ _ read] at eligible; rcases eligible with bad | bad | bad <;> cases bad
/-- Both views of one success. The gateway's own grant lookup, destination
capture and retained root remain explicit. -/
public def ReplayDisplay (pool : Pool) (intent : SelectedIntent) (build : Build) (path : String)
    (h : NativeResult.Dispatch) (echo : Control.Evidence) (bytes : ByteArray)
    (reader : Reader) (a b s t : World) : Prop :=
  ∃ (receipt : NativeResult.Receipt h), ∃ pub result current,
    bytes = receipt.encode ∧
    reader h.key a = .ok (.terminal (.succeeded bytes)) b ∧
    NativeResult.read h bytes = some receipt ∧
    CommitDisplay pool intent build path h echo bytes receipt pub result current s t
/-- The retry and gateway may read different suffixes of the protected
decision. Neither view supplies the other's receipt as a premise. -/
public theorem advertised_replay
    {observed : Option RunObservation} {intent : SelectedIntent}
    {writer : Native} {reader : Reader} {cut : Ledger} {bytes : ByteArray}
    {nix : System.FilePath} {h : NativeResult.Dispatch} {echo : Control.Evidence} {a b t : World}
    {status : Authorized.ResolveResult}
    (session : completed cut h.key = some (.completed h (.succeeded bytes)))
    (called : InterpretedCompletion writer reader nix h echo status a b)
    (positive : status = .committed ∨ status = .alreadyCommitted)
    (retry : RetryProjection cut reader h.key a)
    (worker : Stores.worker (RemoteService.stores service) = some pool.observer)
    (dynamic : (Pool.config pool).dynamicScope = some scope)
    (read : RemoteService.readUnreserved service observed intent h.key s = .ok build t)
    (publication : build.publication = some info) (advertised : build.outputPath = some path)
    (reads : GatewayProjection cut pool intent h.key s) :
    status = .alreadyCommitted ∧ ReplayDisplay pool intent build path h echo bytes reader a b s t := by
  obtain ⟨already, receipt, rfl, same, terminal, checkedReceipt⟩ := recovered_completion session called positive retry
  obtain ⟨pub, result, current, cd⟩ :=
    commit_display_of_published worker dynamic read publication advertised reads same (session_read session) checkedReceipt
  exact ⟨already, receipt, pub, result, current, rfl, terminal, checkedReceipt, cd⟩

section CallerSection
variable {first front : Jobset.Service} {old current : Port} {initial : DurableService}
  {wake : DurableReceipt → BaseIO Bool} {p n token epoch : String} {force replayed : Bool}
  {id : Nat} {issued : Issued} {before : Log} {view : View}
private theorem history_inventory {t a b c : World} {answer logs}
    (start : @Jobset.Service.trigger first = initial.trigger wake) (uses : initial.Uses old)
    (accepted : Http.dispatch first (.trigger p n force (some token)) s =
      .ok (.observed (.registered id replayed)) t)
    (covered : Protects before initial old p n token force replayed s) (serving : Serves issued before (scopeBytes (p, n)) view)
    (opened : (RemoteService.durable service).Uses current)
    (page : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
      .ok (Protocol.JobsetRegistryRead.observe view (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b)
    (route : front.run = (RemoteService.durable service).readHistory (RemoteService.targets service) (RemoteService.readRun service))
    (direct : RemoteService.scheduled service = none)
    (unreserved : Stores.reservedPublication (RemoteService.stores service) = none)
    (worker : Stores.worker (RemoteService.stores service) = some pool.observer)
    (reply : Http.dispatch front (.run p n epoch id) a = .ok (.observed (some (answer, logs))) c) :
    ∃ (r : Matched (p, n) token force), ∃ all observed v w,
      TriggerHistory initial old wake p n token epoch force replayed id s b c
        (RemoteService.readRun service) r answer.val (· = t) ∧
      (Stores.intents (RemoteService.stores service)).observe v = .ok all w ∧
      List.Forall₂ (ReadRow service observed all r.val)
        (all.filter (·.1.origin.attempt == r.val.attempt)).toList answer.val.run.builds.toList := by
  obtain ⟨r, run, u, shown, _, saved, matched, wakeState, invocation, _, singleton, era, frontRun, reading, detail⟩ :=
    trigger_history start uses accepted covered serving opened page route reply
  obtain ⟨_, _, _, _, all, observed, v, w, raw, found, _, _, _, _, inventory, pairs⟩ :=
    history direct unreserved worker frontRun
  rw [singleton] at raw; cases raw; cases found
  exact ⟨r, all, observed, v, w, ⟨run, u, shown, saved, matched, wakeState, invocation, era, reading, detail⟩, inventory, pairs⟩
/-- Starting from a checked trigger, follow the returned invocation on a
direct worker gateway. An advertised path at a given position requires
a receiving capture for that position's terminal receipt. The
registration page must reflect a protected history in the same scope. -/
public theorem trigger_retained {a b c t : World} {answer logs}
    (start : @Jobset.Service.trigger first = initial.trigger wake) (uses : initial.Uses old)
    (triggered : Http.dispatch first (.trigger p n force (some token)) s =
      .ok (.observed (.registered id replayed)) t)
    (covered : Protects before initial old p n token force replayed s) (serving : Serves issued before (scopeBytes (p, n)) view)
    (opened : (RemoteService.durable service).Uses current)
    (page : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
      .ok (Protocol.JobsetRegistryRead.observe view (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b)
    (route : front.run = (RemoteService.durable service).readHistory (RemoteService.targets service) (RemoteService.readRun service))
    (direct : RemoteService.scheduled service = none) (unreserved : Stores.reservedPublication (RemoteService.stores service) = none)
    (worker : Stores.worker (RemoteService.stores service) = some pool.observer) (dynamic : (Pool.config pool).dynamicScope = some scope)
    (returned : Http.dispatch front (.run p n epoch id) a = .ok (.observed (some (answer, logs))) c)
    (atIndex : answer.val.run.builds[i]? = some build)
    (publication : build.publication = some info) (advertised : build.outputPath = some path) :
    ∃ (r : Matched (p, n) token force),
      TriggerHistory initial old wake p n token epoch force replayed id s b c
        (RemoteService.readRun service) r answer.val (· = t) ∧
      ∃ all observed row v w x y,
        (Stores.intents (RemoteService.stores service)).observe v = .ok all w ∧
        AttributedRow service observed all r.val i build row ∧
        RemoteService.readUnreserved service observed row.1 row.2 x = .ok build y ∧
        ∃ store pub result live bytes,
          PublishedRead pool scope row.1 row.2 build info path x y store pub result live bytes := by
  obtain ⟨r, all, observed, v, w, th, inventory, pairs⟩ :=
    history_inventory start uses triggered covered serving opened page route direct unreserved worker returned
  obtain ⟨row, attr, queried⟩ := attributed_at pairs atIndex
  obtain ⟨x, y, called⟩ := queried.called advertised
  exact ⟨r, th, all, observed, row, v, w, x, y, inventory, attr, called,
    published worker dynamic called publication advertised⟩
/-- Follow the registered invocation into the caller's indexed build.
If the inventory reflects a registration of that origin, the worker
completion for its key determines the receipt and the receiving root.
Only the completion projections order ledger transitions. The two
caller observations can use different services and initial IO states. -/
public theorem caller_commit {a b : World} {answer logs} {firstReport nextReport : IO.Error → IO Unit}
    (start : @Jobset.Service.trigger first = initial.trigger wake) (uses : initial.Uses old)
    (triggered : [.request, .response (.observed (.registered id replayed))] ∈
      callerTraces (replies first firstReport s) (.trigger p n force (some token)))
    (covered : Protects before initial old p n token force replayed s) (serving : Serves issued before (scopeBytes (p, n)) view)
    (opened : (RemoteService.durable service).Uses current)
    (page : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
      .ok (Protocol.JobsetRegistryRead.observe view (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b)
    (route : front.run = (RemoteService.durable service).readHistory (RemoteService.targets service) (RemoteService.readRun service))
    (direct : RemoteService.scheduled service = none) (unreserved : Stores.reservedPublication (RemoteService.stores service) = none)
    (worker : Stores.worker (RemoteService.stores service) = some pool.observer) (dynamic : (Pool.config pool).dynamicScope = some scope)
    (returned : [.request, .response (.observed (some (answer, logs)))] ∈
      callerTraces (replies front nextReport a) (.run p n epoch id))
    (atIndex : answer.val.run.builds[i]? = some build)
    (publication : build.publication = some info) (advertised : build.outputPath = some path) :
    ∃ (r : Matched (p, n) token force) (c : World),
      TriggerHistory initial old wake p n token epoch force replayed id s b c
        (RemoteService.readRun service) r answer.val (fun _ => True) ∧
      ∃ all observed row v w x y,
        (Stores.intents (RemoteService.stores service)).observe v = .ok all w ∧
        AttributedRow service observed all r.val i build row ∧
        RemoteService.readUnreserved service observed row.1 row.2 x = .ok build y ∧
        ∀ base calls (prior : SelectedIntent) (h : NativeResult.Dispatch),
          Registered base calls (prior, h.key) →
          Reflects (ReportMaterialization.Runtime.history base calls) all →
          prior.origin = ⟨r.val.attempt, build.selection.name, build.selection.output⟩ →
          row = (prior, h.key) ∧ CommitClaim pool prior build path h x y := by
  rw [callerTraces_eq] at triggered returned
  obtain ⟨t, accepted⟩ := triggered.2 (.observed (.registered id replayed)) (by simp)
  obtain ⟨c, reply⟩ := returned.2 (.observed (some (answer, logs))) (by simp)
  obtain ⟨r, th, all, observed, row, v, w, x, y, inventory, attr, read, _⟩ :=
    trigger_retained start uses accepted covered serving opened page route direct unreserved worker
      dynamic reply atIndex publication advertised
  refine ⟨r, c, th.weaken (fun _ _ => trivial), all, observed, row, v, w, x, y, inventory, attr, read,
    fun base calls prior h registered reflected origin => ?_⟩
  have exactRow := attr.2.2 base calls _ registered reflected origin; rw [exactRow] at read
  exact ⟨exactRow, fun writer reader cut nix echo j k called roundtrip writes reads =>
    let ⟨receipt, history, m, pub, result, current, rd, fresh, comp, cd⟩ :=
      advertised_commit called worker dynamic read publication advertised roundtrip writes reads
    ⟨receipt, history, m, pub, result, current, rd, fresh, comp, cd, trivial⟩⟩
private theorem http_historical_ok {front : Jobset.Service} {p n token epoch segment : String}
    {force replayed : Bool} {id : Nat} {t a c : World} {body : ByteArray} {payload : Json}
    (decoded : Http.Trigger.decode body = .ok (force, some token))
    (submitted : Http.Trigger.submit first p n body s =
      .ok (.accepted, Json.mkObj [("accepted", toJson true), ("runId", toJson id),
        ("durable", toJson true), ("replayed", toJson replayed)]) t)
    (sameId : segment.toNat? = some id)
    (returned : Http.Historical.read front p n epoch segment a = .ok (.ok, payload) c) :
    Http.dispatch first (.trigger p n force (some token)) s = .ok (.observed (.registered id replayed)) t ∧
    toString id = segment ∧ ∃ answer : { d : Jobset.RunDetail // d.project = p ∧ d.name = n ∧
        d.epoch = epoch ∧ d.run.id = id ∧ ¬epoch.trimAscii.isEmpty = true ∧ d.validParent = true },
      Http.dispatch front (.run p n epoch id) a = .ok (.observed (some (answer, front.logsEnabled))) c ∧
      payload = (if front.logsEnabled then (toJson answer.val).setObjVal! "logsEnabled" true else toJson answer.val) := by
  obtain ⟨_, _, parsed, accepted⟩ := submit_registered_iff.mp submitted; rw [decoded] at parsed; cases parsed
  obtain ⟨canonical, _, answer, logs, reply, rendered⟩ := (historical_ok_iff sameId).mp returned
  have flag := ((Http.Observation.run_iff _).mp reply).2; simp only [Option.all_some, beq_iff_eq] at flag; subst logs
  exact ⟨accepted, canonical, answer, reply, rendered⟩
/-- Correlate the two HTTP handler results by jobset and invocation.
The POST need only have produced its durable reply, even if delivery
failed. Every published path in the historical payload has a receiving
observation for the selected row of that original attempt. Interpret
the final query at one receiver with faithful registrations and acceptance
of the verified paths there. Decoding the exact dispatch separately
links the receipt to the displayed output name. This gives usability for that artifact at
that observation. It gives neither a lease nor a joint cut for other rows. -/
public theorem historical_publication {segment : String} {t a b c : World} {body : ByteArray} {payload : Json}
    (start : @Jobset.Service.trigger first = initial.trigger wake) (uses : initial.Uses old)
    (decoded : Http.Trigger.decode body = .ok (force, some token))
    (submitted : Http.Trigger.submit first p n body s =
      .ok (.accepted, Json.mkObj [("accepted", toJson true), ("runId", toJson id),
        ("durable", toJson true), ("replayed", toJson replayed)]) t)
    (covered : Protects before initial old p n token force replayed s) (serving : Serves issued before (scopeBytes (p, n)) view)
    (opened : (RemoteService.durable service).Uses current)
    (page : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
      .ok (Protocol.JobsetRegistryRead.observe view (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b)
    (route : front.run = (RemoteService.durable service).readHistory (RemoteService.targets service) (RemoteService.readRun service))
    (direct : RemoteService.scheduled service = none) (unreserved : Stores.reservedPublication (RemoteService.stores service) = none)
    (worker : Stores.worker (RemoteService.stores service) = some pool.observer) (dynamic : (Pool.config pool).dynamicScope = some scope)
    (sameId : segment.toNat? = some id)
    (returned : Http.Historical.read front p n epoch segment a = .ok (.ok, payload) c) :
    toString id = segment ∧ ∃ detail : Jobset.RunDetail,
      detail.project = p ∧ detail.name = n ∧ detail.epoch = epoch ∧ detail.run.id = id ∧
      payload = (if front.logsEnabled then (toJson detail).setObjVal! "logsEnabled" true else toJson detail) ∧
      ∃ (r : Matched (p, n) token force),
        TriggerHistory initial old wake p n token epoch force replayed id s b c
          (RemoteService.readRun service) r detail (· = t) ∧
        ∃ all observed v w,
          (Stores.intents (RemoteService.stores service)).observe v = .ok all w ∧
          (all.filter (·.1.origin.attempt == r.val.attempt)).size = detail.run.builds.size ∧
          ∀ (i : Nat) (build : Build), detail.run.builds[i]? = some build →
            ∃ row, AttributedRow service observed all r.val i build row ∧
              ∀ info path, build.publication = some info → build.outputPath = some path →
                ∃ x y store pub result live bytes,
                  RemoteService.readUnreserved service observed row.1 row.2 x = .ok build y ∧
                  PublishedRead pool scope row.1 row.2 build info path x y store pub result live bytes ∧
                  ∃ registry tag u v z stdout after,
                    (Publication.destination pub).targets result registry live.retained.handle.key ∧
                    result.receipt.result.storeDir = registry.storeDir.toString ∧
                    Store.PublicationEvidence.Command registry.nix registry.client #["store", "verify", "--stdin"]
                      (some (String.intercalate "\n"
                        (live.retained.observation.table.toList.map Prod.fst) ++ "\n")) stdout u v ∧
                    Store.PublicationEvidence.Query registry.nix registry.client ⟨registry.destination, tag, registry.storeDir⟩
                      #[result.receipt.result.artifact] after v z ∧
                    sameObservation live.retained.observation.table after = true ∧
                    ∀ receiver : DestinationObservation Artifact String,
                      (∀ address entry, after[address]? = some entry →
                        receiver.resolve address = some (entry.artifact address) ∧
                        receiver.references (entry.artifact address) = {a | a ∈ entry.references}) →
                      (∀ address ∈ live.retained.observation.table.toList.map Prod.fst, ∀ artifact,
                        receiver.resolve address = some artifact → artifact ∈ receiver.accepted) →
                      AddressedClosure.usable receiver.references receiver.resolve receiver.accepted
                        {result.receipt.result.artifact} := by
  obtain ⟨accepted, canonical, answer, reply, rendered⟩ := http_historical_ok decoded submitted sameId returned
  obtain ⟨project, name, era, number, _⟩ := answer.property
  obtain ⟨r, all, observed, v, w, th, inventory, pairs⟩ :=
    history_inventory start uses accepted covered serving opened page route direct unreserved worker reply
  refine ⟨canonical, answer.val, project, name, era, number, rendered, r, th, all, observed, v, w,
    inventory, (by simpa only [Array.length_toList] using pairs.length_eq), fun i build index => ?_⟩
  obtain ⟨row, attr, queried⟩ := attributed_at pairs index; refine ⟨row, attr, fun info path publication advertised => ?_⟩
  obtain ⟨x, y, called⟩ := queried.called advertised
  obtain ⟨store, pub, result, live, bytes, hp⟩ := published worker dynamic called publication advertised
  have hp' := hp; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, obs, _, roots, _⟩ := hp'
  obtain ⟨registry, tag, _, _, targets, dir, _, _, _, _, captured⟩ := observe_exact obs
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, verified, final, same⟩ := capture_calls captured
  refine ⟨x, y, store, pub, result, live, bytes, called, hp, registry, tag, _, _, _, _, _,
    targets, dir, verified, final, same, fun receiver registered trusted => ?_⟩
  simpa only [roots, Array.mem_singleton, Set.ofPred_eq_eq_singleton] using
    live.retained.usable (Store.PublicationRefinement.Joint.verified_rows (receiver := receiver) same registered trusted)
/-- Locate a protected success at the indexed position of the caller's
historical response. The worker may have been replaced since the commit.
The trigger's replay flag and the worker's completion status are independent. -/
public theorem caller_replay {a b : World} {answer logs} {firstReport nextReport : IO.Error → IO Unit}
    (start : @Jobset.Service.trigger first = initial.trigger wake) (uses : initial.Uses old)
    (triggered : [.request, .response (.observed (.registered id replayed))] ∈
      callerTraces (replies first firstReport s) (.trigger p n force (some token)))
    (covered : Protects before initial old p n token force replayed s) (serving : Serves issued before (scopeBytes (p, n)) view)
    (opened : (RemoteService.durable service).Uses current)
    (page : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
      .ok (Protocol.JobsetRegistryRead.observe view (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b)
    (route : front.run = (RemoteService.durable service).readHistory (RemoteService.targets service) (RemoteService.readRun service))
    (direct : RemoteService.scheduled service = none) (unreserved : Stores.reservedPublication (RemoteService.stores service) = none)
    (worker : Stores.worker (RemoteService.stores service) = some pool.observer) (dynamic : (Pool.config pool).dynamicScope = some scope)
    (returned : [.request, .response (.observed (some (answer, logs)))] ∈
      callerTraces (replies front nextReport a) (.run p n epoch id))
    (atIndex : answer.val.run.builds[i]? = some build)
    (publication : build.publication = some info) (advertised : build.outputPath = some path) :
    ∃ (r : Matched (p, n) token force) (c : World),
      TriggerHistory initial old wake p n token epoch force replayed id s b c
        (RemoteService.readRun service) r answer.val (fun _ => True) ∧
      ∃ all observed row v w x y,
        (Stores.intents (RemoteService.stores service)).observe v = .ok all w ∧
        AttributedRow service observed all r.val i build row ∧
        RemoteService.readUnreserved service observed row.1 row.2 x = .ok build y ∧
        ∀ base calls (prior : SelectedIntent) (h : NativeResult.Dispatch),
          Registered base calls (prior, h.key) →
          Reflects (ReportMaterialization.Runtime.history base calls) all →
          prior.origin = ⟨r.val.attempt, build.selection.name, build.selection.output⟩ →
          row = (prior, h.key) ∧
          ∀ (writer : Native) (reader : Reader) (cut : Ledger) (nix : System.FilePath)
            (echo : Control.Evidence) (j k : World) (status : Authorized.ResolveResult) (bytes : ByteArray),
            completed cut h.key = some (.completed h (.succeeded bytes)) →
            InterpretedCompletion writer reader nix h echo status j k →
            (status = .committed ∨ status = .alreadyCommitted) →
            RetryProjection cut reader h.key j →
            GatewayProjection cut pool prior h.key x →
            status = .alreadyCommitted ∧
              ReplayDisplay pool prior build path h echo bytes reader j k x y := by
  obtain ⟨r, c, th, all, observed, row, v, w, x, y, inventory, attr, read, agreed⟩ :=
    caller_commit start uses triggered covered serving opened page route direct unreserved worker
      dynamic returned atIndex publication advertised
  refine ⟨r, c, th, all, observed, row, v, w, x, y, inventory, attr, read, fun base calls prior h registered reflected origin => ?_⟩
  have exactRow := (agreed base calls prior h registered reflected origin).1; rw [exactRow] at read
  exact ⟨exactRow, fun writer reader cut nix echo j k status bytes session called positive retry reads =>
    advertised_replay session called positive retry worker dynamic read publication advertised reads⟩
end CallerSection
end Caller
end Hydra.Web.Jobsets.NativeAttribution
/-! Invert the native family check on historical reads. -/
namespace Hydra.Web.Jobsets.NativeFamily
open Hydra.Controller Hydra.Jobset NativePublication Hydra.WP Std.WP
open Hydra.Store Hydra.Store.PublicationEvidence Hydra.Store.PublicationRefinement
open Hydra.Store.PublicationRefinement.Joint Hydra.JobPublication Hydra.Availability
open Hydra.Web.Jobsets (Stores RemoteService)
open Hydra.Realization (Interpretation)
open Hydra.JobPublication (DestinationObservation)
variable {target : Destination} {result : Completed} {s t : World}
local notation "Names" => Std.HashSet (List String)
private theorem grouped (name : α → List String) (xs : Array α) (job : List String) :
    (groups name xs).getD job #[] = xs.filter (fun x => name x == job) := by
  have inv : ∀ i m, m = groups name xs → i = xs.size →
      m.getD job #[] = (xs.extract 0 i).filter (fun x => name x == job) := by
    rintro _ _ rfl rfl; unfold groups
    apply Array.foldl_induction (fun i (m : Std.HashMap (List String) (Array α)) => m.getD job #[] = (xs.extract 0 i).filter (fun x => name x == job))
    · simp
    intro i m ih; rw [Std.HashMap.getD_insert, Array.extract_succ_right (by omega) i.isLt, Array.filter_push]
    split <;> rename_i h
    · erw [ite_eq_left h]; rw [beq_iff_eq.mp h, ih]; rfl
    · erw [ite_eq_right h]; exact ih
  simpa using inv _ _ rfl rfl
private theorem checked {target : Destination} {inventory : Std.HashMap (List String) (Array Row)}
    {job : List String} {selections : Array Selection} {s t : World} {initial withheld : Names}
    {requests : List (List String × Array Selection)}
    (many : 1 < selections.size)
    (h : (requests.foldlM (fun blocked (name, chosen) => do
      if chosen.size ≤ 1 then return blocked
      if ← observe target chosen (inventory.getD name #[]) then return blocked
      return blocked.insert name) initial : IO Names) s = .ok withheld t)
    (shown : job ∉ withheld) :
    job ∉ initial ∧ ((job, selections) ∈ requests →
      ∃ a b, observe target selections (inventory.getD job #[]) a = .ok true b) := by
  induction requests generalizing initial s with
  | nil => obtain ⟨rfl, rfl⟩ := EIO.pure_ok h; exact ⟨shown, by simp⟩
  | cons pair tail ih =>
    rcases pair with ⟨name, chosen⟩; rw [List.foldlM_cons] at h
    obtain ⟨next, _, step, rest⟩ := EIO.bind_ok h; obtain ⟨clear, later⟩ := ih rest
    have hstep : (next = initial ∧ (chosen.size ≤ 1 ∨
        ∃ a b, observe target chosen (inventory.getD name #[]) a = .ok true b)) ∨ next = initial.insert name := by
      apply Triple.of_ok step; set_option experimental.vcgen true in vcgen <;> grind
    rcases hstep with ⟨rfl, h1⟩ | rfl
    · exact ⟨clear, fun mem => (List.mem_cons.mp mem).elim (fun eq => by cases eq; exact h1.resolve_left (by omega)) later⟩
    · simp only [Std.HashSet.mem_insert, beq_iff_eq, not_or] at clear
      exact ⟨clear.2, fun mem => (List.mem_cons.mp mem).elim (fun eq => by cases eq; exact (clear.1 rfl).elim) later⟩
variable {target : Destination} {s t : World} {rows : Array Row} {requested : Array Selection}
/-- A retained path for a job with several requested outputs requires
one successful check of exactly that job's rows, in inventory order. -/
public theorem displayed {withheld : Names} {build : Build} {info : Jobset.Publication} {path : String}
    (h : unavailable (some target) requested rows s = .ok withheld t)
    (many : 1 < (requested.filter (·.name == build.selection.name)).size)
    (retained : (display withheld build).publication = some info) (live : info.retained = true)
    (shown : (display withheld build).outputPath = some path) :
    ∃ a b, observe target (requested.filter (·.name == build.selection.name))
      (rows.filter (·.build.selection.name == build.selection.name)) a = .ok true b := by
  have clear : build.selection.name ∉ withheld := by
    intro blocked; unfold display at retained shown; split at retained
    · rename_i prior was; rw [was] at shown; cases present : prior.retained <;> simp [present, blocked] at retained shown
      cases Option.some.inj (was.symm.trans retained); exact Bool.false_ne_true (present.symm.trans live)
    · rename_i was; change build.publication = some info at retained; rw [was] at retained; cases retained
  unfold unavailable at h; dsimp only at h
  rw [← grouped (·.name) requested] at many
  rw [← grouped (·.name) requested, ← grouped (·.build.selection.name) rows]
  apply (checked many h clear).2; rw [Std.HashMap.mem_toList_iff_getElem?_eq_some, Std.HashMap.getD_eq_getD_getElem?] at *
  cases eq : (groups Selection.name requested)[build.selection.name]? <;> simp_all
/-- Each row keeps its original dispatch key, output name and path. The
selected family permits a permutation of the caller's output order. -/
public theorem observe_exact (h : observe target requested rows s = .ok true t) :
    (rows.toList.map (fun row => row.build.selection)).Perm requested.toList ∧
    (∀ row ∈ rows, ∃ member, row.member = some member ∧ row.key = member.result.handle.key ∧
      row.build.selection.output = member.result.receipt.result.outputName ∧
      row.build.outputPath = some member.result.receipt.result.path) ∧
    ∃ receipt, target.observeFamily (rows.filterMap (·.member)) s = .ok (some receipt) t := by
  apply Triple.of_ok h; unfold observe; set_option experimental.vcgen true in vcgen <;> simp_all [Except.toOption]
  · rename_i hvalid _ _ _; simpa [Function.comp_def] using (exactSelections_iff ..).mp hvalid.1.1.1
  · rename_i hvalid _ _ _ _
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp ‹_ ∈ rows›; have ok := hvalid.2 i hi; unfold aligned at ok
    cases eq : rows[i].member <;> simp [eq] at ok
    exact ⟨_, rfl, ok.1.1.1.1.1.1.2, ok.1.1.1.2, ok.1.2⟩
  · cases ‹Option Receipt› <;> simp_all
end Hydra.Web.Jobsets.NativeFamily
/-! Interpret a published historical row under a policy allowing reuse.
The accepted request comes from the realization registry. The recipient's
current observation and the worker's terminal reference remain separate. -/
namespace Hydra.Web.Jobsets.NativeAttribution.Reuse
open Hydra.Controller Hydra.Completion Hydra.Agent Hydra.RequestResolution NativeWorker NativePublication
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Hydra.Controller.RealizationInventory (Reflects Registered)
open Hydra.Jobset (Build)
open Hydra.Web.Jobsets (Stores RemoteService)
/-- One original decision together with a receiving observation for it. -/
public structure Evidence where
  selected : SelectedIntent
  result : Completed
  destination : Destination
  current : Current destination result
/-- The read supplies no start time. The input time parameter is irrelevant
because this interpretation refuses all input cutoffs. -/
public def Evidence.attempt (seen : Evidence) (input : Nat) : Attempt UInt64 Evidence Nat :=
  let h := seen.result.handle
  ⟨h.key, h.dispatch.claimant, h.dispatch.assignment, seen, input, none⟩
/-- Require the original selected output, configured dynamic route, canonical
worker receipt and receiving root. This positive policy authorizes no failure
and interprets no ownership or withdrawal rights. -/
public def policy (scope : DynamicScope) (storeDir : String) (destination : Destination) :
    Policy Unit SelectedIntent UInt64 Evidence Nat ByteArray Empty where
  acceptsOutput request attempt bytes :=
    let seen := attempt.provenance
    let h := seen.result.handle
    let result := seen.result.receipt.result
    request.inputNotBefore = none ∧ request.intent = seen.selected ∧
    h.key = attempt.key ∧ h.dispatch.claimant = attempt.claimant ∧
    h.dispatch.assignment = attempt.assignment ∧
    NativeResult.read h bytes = some seen.result.receipt ∧
    seen.destination = destination ∧
    seen.current.retained.observation.roots = #[result.artifact] ∧
    ∃ evidence expected a b,
      WorkEvidence.decode request.intent a = .ok evidence b ∧
      LaunchDescriptor.decode h.dispatch.descriptor = .ok (.exact expected) ∧
      expected.profile = scope.key ∧ expected.storeDir = some storeDir ∧
      expected.originStore = some scope.originStore ∧ expected.targetStore = some scope.targetStore ∧
      result.derivationPath = evidence.derivationPath ∧
      result.outputName = request.intent.origin.selection ∧
      Evaluator.Outputs.agrees evidence.outputs request.intent.origin.selection result.path = true
  establishesFailure _ _ _ := False
end Hydra.Web.Jobsets.NativeAttribution.Reuse
