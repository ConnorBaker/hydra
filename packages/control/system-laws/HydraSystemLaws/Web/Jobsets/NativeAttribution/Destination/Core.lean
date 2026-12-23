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
import all HydraWeb.Jobsets.Remote.Destination
import all HydraWeb.Jobsets.Remote.Journal
import all HydraWeb.Jobsets.Remote.Scheduled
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
import Lean.Data.Json.FromToJson.Basic

/-! Core display and destination verification laws for advertised native paths.
Re-exported by `HydraSystemLaws.Web.Jobsets.NativeAttribution.Destination`. -/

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
private theorem inspected_member {reply : NativeWorker.Reply} {member : Option NativePublication.Member}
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
    (LaunchDescriptor.decode result.handle.dispatch.descriptor = .ok expected →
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
private theorem publish_at_capture
    (ok : NativePublication.publish journal target result s = .ok true t) :
    (∃ registry key ref v, target.targets result registry key ∧
      result.receipt.result.storeDir = registry.storeDir.toString ∧
      journal.read result s = .ok (some ref) v ∧
      registry.matchesReferenceWithClosure key ref #[result.receipt.result.artifact] (some result.receipt.closureSha256) v = .ok true t) ∨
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
          #[result.receipt.result.artifact] (some result.receipt.closureSha256) v = .ok true t)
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
/-- Follow the protected steps of the native receipt to the receiving observation. -/
public abbrev ProtectedUntil := Hydra.Store.PublicationRefinement.Joint.ProtectedUntil
/-- The native handoff uses the shared registration preservation law. -/
public theorem ProtectedUntil.present {receipt first last}
    (steps : ProtectedUntil receipt first last) (initial : Present receipt first) :
    Present receipt last := Hydra.Store.PublicationRefinement.Joint.ProtectedUntil.present steps initial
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

end Hydra.Web.Jobsets.NativeAttribution
