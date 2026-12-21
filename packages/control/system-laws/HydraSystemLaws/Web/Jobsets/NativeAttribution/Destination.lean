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
import all HydraWeb.Jobsets.SelectedPublication
import all HydraWeb.Jobsets.NativeAdmission
import all HydraWeb.Jobsets.NativeFamily
import all HydraWeb.Jobsets.Remote.Gateway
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
/-- Link the current root to an attributed sample when this terminal read
is reflected in its protected history. Equality of keys or paths alone
does not identify the terminal bytes. -/
public theorem Seen.matches_read {a : JobsetRunRegistry.Allocation} {cut : Cut} {x : Sample}
    {store : ReservedEvidenceStore UInt64 UInt64 String ByteArray} {bytes : ByteArray}
    {result : Completed} {destination : Destination} (current : Current destination result)
    (seen : Seen a cut x)
    (read : store.read x.handle.key s = .ok (.terminal (.succeeded bytes)) t)
    (reflected : ∀ decision, store.read x.handle.key s = .ok decision t →
      cut.worker.read x.handle.key = decision)
    (decoded : NativeResult.read result.handle bytes = some result.receipt) :
    x.handle = result.handle ∧ x.receipt.result = result.receipt.result ∧
    current.retained.observation.roots = #[x.receipt.result.artifact] := by
  cases seen.terminal.symm.trans (reflected _ read)
  obtain ⟨handle, receipt⟩ := Agent.Grpc.Completion.read_unique seen.decoded decoded
  exact ⟨handle, receipt, by rw [receipt, current.exactRoot]⟩
private theorem matched_profile {expected : LaunchDescriptor.Expected}
    (fixed : (Pool.config pool).dynamicScope = none)
    (chosen : Config.expected (Pool.config pool) (Pool.tools pool) job output = .ok expected) :
    ∃ profile ∈ (Pool.config pool).profiles, Profile.expected profile (Pool.tools pool) = expected ∧
      profile.derivationPath = job.drvPath ∧ profile.outputName = output ∧
      OutputPath.agrees job.outputs output profile.outputPath = true := by
  unfold Config.expected Config.profileFor at chosen; simp only [fixed] at chosen
  cases found : (Pool.config pool).profiles.find? (fun p => p.derivationPath == job.drvPath && p.outputName == output) with
  | none => rw [found] at chosen; cases chosen
  | some profile =>
    have equal := Array.find?_some found; simp only [Bool.and_eq_true, beq_iff_eq] at equal
    cases agrees : OutputPath.agrees job.outputs output profile.outputPath <;>
      rw [found] at chosen <;> simp only [agrees] at chosen <;> cases chosen
    exact ⟨profile, Array.mem_of_find?_eq_some found, rfl, equal.1, equal.2, agrees⟩
private theorem winner {store : ReservedStore} {call : Hydra.GrantProposal.Call UInt64 UInt64 String}
    {assignment : Authorized.Assignment} {grant : WorkerDispatch.Grant}
    (read : winningGrant store call assignment s = .ok (some grant) t) :
    store.lookupGrantReceipt call.key call.operation call.request s =
      .ok (some (.recorded (.granted assignment))) t := by
  unfold winningGrant at read; obtain ⟨r, _, lookup, read⟩ := EIO.bind_ok read
  cases r with
  | granted g =>
    obtain ⟨_, receipt, h⟩ := (WorkerDispatch.recover_iff _ _ _).mp lookup; dsimp only at read; split at read
    · rename_i eq; rw [h] at eq; obtain ⟨hEq, rfl⟩ := EIO.pure_ok read; cases hEq; exact eq ▸ receipt
    · cases (EIO.pure_ok read).1
  | _ => cases (EIO.pure_ok read).1
private theorem observed_fixed {store : ReservedStore} {label : Option String}
    (statusOnly : Pool.store pool = .inl store) (fixed : (Pool.config pool).dynamicScope = none)
    (answer : pool.observe key job output s = .ok (status, some ⟨path, label⟩) t) :
    status = .terminal .succeeded ∧ label = some (Pool.config pool).name ∧
    ∃ profile ∈ (Pool.config pool).profiles, ∃ assignment descriptor u,
      store.authority key s = .ok (.terminal assignment .succeeded) u ∧
      store.lookupGrantReceipt key 0 ⟨0, none, descriptor⟩ u = .ok (some (.recorded (.granted assignment))) t ∧
      LaunchDescriptor.encode (Profile.expected profile (Pool.tools pool)) = .ok descriptor ∧
      profile.derivationPath = job.drvPath ∧ profile.outputName = output ∧
      profile.outputPath = path ∧ OutputPath.agrees job.outputs output path = true := by
  cases hchosen : Config.expected (Pool.config pool) (Pool.tools pool) job output with
  | error => exfalso; apply Triple.of_ok answer; unfold Pool.observe; set_option experimental.vcgen true in vcgen <;> simp_all
  | ok expected =>
    cases hplace : Pool.placement pool expected with
    | error => exfalso; apply Triple.of_ok answer; unfold Pool.observe; set_option experimental.vcgen true in vcgen <;> simp_all
    | ok place =>
      obtain ⟨profile, member, rfl, drv, named, agrees⟩ := matched_profile fixed hchosen
      unfold Pool.placement at hplace; generalize encoded : LaunchDescriptor.encode _ = code at hplace
      cases code <;> cases hplace
      let Goal := status = .terminal .succeeded ∧ label = some (Pool.config pool).name ∧
        ∃ profile ∈ (Pool.config pool).profiles, ∃ assignment descriptor u,
          store.authority key s = .ok (.terminal assignment .succeeded) u ∧
          store.lookupGrantReceipt key 0 ⟨0, none, descriptor⟩ u = .ok (some (.recorded (.granted assignment))) t ∧
          LaunchDescriptor.encode (Profile.expected profile (Pool.tools pool)) = .ok descriptor ∧
          profile.derivationPath = job.drvPath ∧ profile.outputName = output ∧
          profile.outputPath = path ∧ OutputPath.agrees job.outputs output path = true
      change Goal; apply Triple.of_ok answer; unfold Pool.observe; set_option experimental.vcgen true in vcgen <;> simp_all
      rename_i _ _ _ _ _ hplace_eq _ _ hOut _; unfold Pool.placement at hplace_eq; rw [encoded] at hplace_eq
      obtain ⟨rfl⟩ := Except.ok.inj hplace_eq; obtain ⟨hStatus, hout, rfl⟩ := hOut
      obtain ⟨rfl⟩ := Option.some.inj (by simpa [Profile.expected] using hout)
      refine ⟨(by cases ‹_ = Authorized.Entry.terminal _ _›; exact hStatus.symm), rfl, profile,
        member, _, _, _, ‹_›, winner ‹_›, encoded, drv, named, rfl, agrees⟩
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
/-- Fixed profiles report the path selected by a historical assignment.
The exact grant comparison is a store answer. This branch makes no
publication observation and does not need a local result. -/
public theorem fixed_path {store : ReservedStore}
    (worker : Stores.worker (RemoteService.stores service) = some pool.observer)
    (statusOnly : Pool.store pool = .inl store)
    (fixed : (Pool.config pool).dynamicScope = none)
    (read : RemoteService.readUnreserved service observed intent key s = .ok build t) :
    build.publication = none ∧ (build.outputPath = none → build.worker = none) ∧
    ∀ path, build.outputPath = some path →
      ∃ assignment descriptor u v, FixedDisplay pool store intent key build path s t assignment descriptor u v := by
  unfold RemoteService.readUnreserved at read
  obtain ⟨evidence, u, decoded, h⟩ := EIO.bind_ok read; simp only [worker] at h
  obtain ⟨⟨status, realized, pub⟩, v, hp, hb⟩ := EIO.bind_ok h
  obtain ⟨_, _, h1, h2⟩ := EIO.bind_ok hb; obtain ⟨rfl, rfl⟩ := EIO.pure_ok h1; obtain ⟨rfl, rfl⟩ := EIO.pure_ok h2
  change pool.observePublication _ _ _ _ = _ at hp; unfold Pool.observePublication at hp
  obtain ⟨⟨reply, member⟩, _, hp, done⟩ := EIO.bind_ok hp; obtain ⟨hEq1, rfl⟩ := EIO.pure_ok done; cases hEq1
  unfold Pool.inspect at hp; simp only [statusOnly] at hp
  obtain ⟨⟨history, result⟩, w, observedAt, done⟩ := EIO.bind_ok hp; obtain ⟨hEq2, rfl⟩ := EIO.pure_ok done; cases hEq2
  rcases result with _ | ⟨_, _⟩
  · exact ⟨rfl, fun _ => rfl, fun _ impossible => by cases impossible⟩
  · refine ⟨rfl, fun impossible => (by cases impossible), fun path eq => ?_⟩; cases eq
    obtain ⟨statusEq, labelEq, profile, mem, assignment, descriptor, w', auth, receipt, encoded, drv, named, out, agrees⟩ :=
      observed_fixed statusOnly fixed observedAt
    exact ⟨assignment, descriptor, u, w', by rw [statusEq]; rfl, labelEq, profile, mem, evidence,
      decoded, auth, receipt, encoded, rfl, rfl, drv, named, out, agrees⟩
/-- Historical reads are independent of the worker client. This comparison
keeps the opened stores, publication observer, policy and tools fixed. -/
public theorem observer_independent_of_client {other : Pool}
    (store : Pool.store pool = Pool.store other)
    (policy : Pool.config pool = Pool.config other)
    (tools : Pool.tools pool = Pool.tools other)
    (destination : Pool.publication pool = Pool.publication other) :
    pool.observer = other.observer := by
  cases pool; cases other; subst store policy tools destination; rfl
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
/-- After a checked terminal receipt, the direct gateway preserves historical
success and the worker name even if the receiving check fails. Only a live
capture exposes the path. Neither the local cache nor the worker receipt
supplies a fallback path. -/
public theorem receiving_display {store pub result evidence u v}
    (worker : Stores.worker (RemoteService.stores service) = some pool.observer)
    (evidenced : Pool.store pool = .inr store)
    (installed : Pool.publication pool = some pub)
    (decoded : WorkEvidence.decode intent s = .ok evidence u)
    (done : Pool.completed pool store key ⟨evidence.derivationPath, evidence.outputs⟩
      intent.origin.selection u = .ok (.terminal .succeeded, some result) v)
    (observed : Option RunObservation) :
    let journal := Publication.journal pub
    let destination := Publication.destination pub
    let checked := (NativePublication.observe journal destination result).toBaseIO v
    ∃ build, RemoteService.readUnreserved service observed intent key s = .ok build checked.state ∧
      build.status = .succeeded ∧ build.worker = some (Pool.config pool).name ∧
      match checked.val with
      | .ok (some live) =>
        build.outputPath = some result.receipt.result.path ∧
        build.publication = some ⟨destination.name, true, none⟩ ∧
        live.captured journal v checked.state ∧
        live.retained.observation.roots = #[result.receipt.result.artifact] ∧
        ∃ lineage, store.lineage = some lineage ∧ journal.names lineage.domain lineage.identity
      | .ok none => build.outputPath = none ∧
        build.publication = some ⟨destination.name, false, some "Current retention is unconfirmed"⟩
      | .error _ => build.outputPath = none ∧
        build.publication = some ⟨destination.name, false, some "Current retention verification failed"⟩ := by
  intro journal destination checked; dsimp only [RemoteService.readUnreserved]
  rw [EIO.bind_of_ok _ decoded]; simp only [worker]
  erw [EIO.bind_of_ok _ (recheck evidenced installed done)]; dsimp only; rw [EIO.bind_of_ok _ (EIO.pure_eq _ _)]
  refine ⟨_, EIO.pure_eq _ _, rfl, rfl, ?_⟩; dsimp only [checked, journal, destination]
  cases h : NativePublication.observe (Publication.journal pub) (Publication.destination pub) result v with
  | error => rw [EIO.toBaseIO_eq_error.mpr h]; exact ⟨rfl, rfl⟩
  | ok answer =>
    rw [EIO.toBaseIO_eq_ok.mpr h]; rcases answer with _ | live; · exact ⟨rfl, rfl⟩
    obtain ⟨_, _, _, _, rc⟩ := pool_completed done; exact ⟨rfl, rfl, observe_exact h, live.exactRoot, read_observe_lineage rc h⟩
/-- The same successful terminal receipt, checked against a journal for
a different ledger in this domain, yields a verification failure. Even
a matching cached path cannot make the gateway advertise the artifact. -/
public theorem changed_identity_hides_path {store pub result evidence u v lineage other}
    (worker : Stores.worker (RemoteService.stores service) = some pool.observer)
    (evidenced : Pool.store pool = .inr store)
    (installed : Pool.publication pool = some pub)
    (decoded : WorkEvidence.decode intent s = .ok evidence u)
    (done : Pool.completed pool store key ⟨evidence.derivationPath, evidence.outputs⟩
      intent.origin.selection u = .ok (.terminal .succeeded, some result) v)
    (pinned : store.lineage = some lineage)
    (named : (Publication.journal pub).names lineage.domain other)
    (changed : lineage.identity ≠ other)
    (observed : Option RunObservation) :
    ∃ build error w,
      NativePublication.observe (Publication.journal pub) (Publication.destination pub) result v =
        .error error w ∧
      RemoteService.readUnreserved service observed intent key s = .ok build w ∧
      build.status = .succeeded ∧ build.worker = some (Pool.config pool).name ∧
      build.outputPath = none ∧ build.publication = some ⟨(Publication.destination pub).name,
        false, some "Current retention verification failed"⟩ := by
  obtain ⟨_, _, _, _, rc⟩ := pool_completed done
  obtain ⟨error, w, failed⟩ := changed_identity (destination := Publication.destination pub) rc pinned named changed
  have display := receiving_display worker evidenced installed decoded done observed
  dsimp +zetaHave only at display; rw [EIO.toBaseIO_eq_error.mpr failed] at display
  obtain ⟨build, read, status, label, absent, message⟩ := display
  exact ⟨build, error, w, failed, read, status, label, absent, message⟩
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
/-- The history identifies the exact insertion and the issuing command,
separately from its return value. Neither a byte-identical copied row
nor an operation returning an error establishes that storage premise. -/
public theorem acknowledged_inserted (inserted : LinkEvidence)
    (ok : NativePublication.publish journal target result s = .ok true t)
    (history : InsertionHistory inserted journal target result s) :
    ∃ current registry tag b, Acknowledged journal target result current registry tag s b t
      (linked inserted) := by
  rcases publish_at_capture ok with ⟨registry, key, ref, v, configured, _, read, matched⟩ | ⟨current, registry, tag, b, fresh⟩
  · obtain ⟨original, start, y, stop, issued, stored, answer⟩ := history ref v read
    obtain ⟨other, current, tag, u, x, targetEq, scope, saved, missing, live, a, b, captured⟩ := issued.capture
    have registryEq := configured.1.symm.trans targetEq.1; have keyEq := configured.2.symm.trans targetEq.2
    subst registry key ref; rw [← current.exactRoot] at captured
    refine ⟨current, other, tag, b, ok, original, start, stop,
      ⟨receiving_capture targetEq captured, (capture_result captured).2.1, scope, u, x, y, a, missing, live, captured, ?_⟩, .inr ⟨v, read, matched⟩⟩
    have reply := issued.reply
    rcases answer with accepted | ⟨cause, lost⟩ <;> [rw [accepted] at reply; rw [lost] at reply]
    · exact .inl reply
    · exact .inr ⟨stored, cause, reply⟩
  · obtain ⟨receiving, selector, scope, v, x, y, a, read, live, captured, accepted⟩ := fresh
    exact ⟨current, registry, tag, b, ok, journal, s, t,
      ⟨receiving, selector, scope, v, x, y, a, read, live, captured, .inl accepted⟩, .inl ⟨rfl, rfl, rfl⟩⟩
local notation "View" => DestinationObservation Artifact String
/-- The verification command and final recursive read jointly certify the
recorded closure at capture. No journal timestamp serves as that read. -/
public theorem Acknowledged.at_capture {journal target result current registry tag s b t evidence}
    (ack : Acknowledged journal target result current registry tag s b t evidence)
    {view : View} (meaning : Interprets registry tag current.retained b view) :
    Present current.retained.observation view ∧
    required current.retained.observation ⊆ view.accepted := by
  obtain ⟨_, _, _, _, accepted, _⟩ := ack; exact present_of_coherent (accepted.1.2.2.1.coherent meaning)
/-- Follow the protected steps of the native receipt to the receiving observation. -/
public abbrev ProtectedUntil := Hydra.Store.PublicationRefinement.Joint.ProtectedUntil
/-- The native handoff uses the shared registration preservation law. -/
public theorem ProtectedUntil.present {receipt first last}
    (steps : ProtectedUntil receipt first last) (initial : Present receipt first) :
    Present receipt last := Hydra.Store.PublicationRefinement.Joint.ProtectedUntil.present steps initial
/-- A prior acknowledgement cannot supply protection to a later observation
missing even one dependency. Another root can still be live there. -/
public theorem Acknowledged.dropped {journal target result current registry tag s b t evidence}
    (ack : Acknowledged journal target result current registry tag s b t evidence)
    {first last : View} (meaning : Interprets registry tag current.retained b first)
    {object : Artifact} (needed : object ∈ required current.retained.observation)
    (gone : last.resolve object.path = none) :
    ¬ ProtectedUntil current.retained.observation first last := by
  intro steps; have found := (steps.present (ack.at_capture meaning).1 object needed).1; rw [gone] at found; cases found
/-- Equal endpoint observations admit the empty path. Removing one required
registration at an intervening cut rules out a protected path through that
cut even when policy accepts every object there. -/
public theorem Acknowledged.temporary_loss {journal target result current registry tag s b t evidence}
    (ack : Acknowledged journal target result current registry tag s b t evidence)
    {first : View} (meaning : Interprets registry tag current.retained b first)
    {object : Artifact} (needed : object ∈ required current.retained.observation) :
    let gap := {first with
      resolve := fun p => if p = object.path then none else first.resolve p
      accepted := Set.univ }
    let receipt := current.retained.observation
    ProtectedUntil receipt first first ∧
      ¬ (ProtectedUntil receipt first gap ∧ ProtectedUntil receipt gap first) := by
  intro gap receipt; exact ⟨.refl, fun path => ack.dropped meaning needed (last := gap) (by simp [gap]) path.1⟩
/-- Interpret each acknowledged capture at its own final query. Each
output can reach the common receiving view in a different number of
steps, with different active GC roots at each step. Joint publication
at that view requires one allowed interpretation for all results and
acceptance there of every object in their captured closures. -/
public theorem acknowledged_shared_cut_iff {Fact : Type*} {evidence : LinkEvidence}
    (allowed : Demand Fact (Interpretation String String Artifact))
    (facts : Set Fact) (drv : String) (names : Set String)
    (result : names → Completed) (target : Destination)
    (current : ∀ i, Current target (result i)) (view : View)
    (selection : ∀ i, (result i).receipt.result.derivationPath = drv ∧
      (result i).receipt.result.outputName = i.val)
    (reads : ∀ i, ∃ journal registry tag s b t first,
      Acknowledged journal target (result i) (current i) registry tag s b t evidence ∧
      Interprets registry tag (current i).retained b first ∧
      ProtectedUntil (current i).retained.observation first view) :
    (fun i => (result i).receipt.result.artifact) ∈
      directResults allowed (fun _ => none) drv [] names view facts ↔
    (∃ interpretation ∈ allowed facts, ∀ i,
      interpretation.output (result i).receipt.result.derivationPath
        (result i).receipt.result.outputName = some (result i).receipt.result.artifact) ∧
    ∀ i, required (current i).retained.observation ⊆ view.accepted := by
  have family := protected_direct_iff allowed facts drv names
    (fun i => (result i).receipt.result.artifact) (fun i => (current i).retained.observation)
    view (fun i => let ⟨_, _, _, _, _, _, _, ack, interpreted, steps⟩ := reads i
      ⟨(current i).exactRoot, _, (ack.at_capture interpreted).1, steps⟩)
  simpa only [Set.iUnion_subset_iff, fun i => (selection i).1, fun i => (selection i).2] using family
/-- Each capture already describes the common receiving view or reaches it
in one protected step. -/
public theorem acknowledged_publication_iff {Fact : Type*} {evidence : LinkEvidence}
    (allowed : Demand Fact (Interpretation String String Artifact))
    (facts : Set Fact) (drv : String) (names : Set String)
    (result : names → Completed) (target : Destination)
    (current : ∀ i, Current target (result i)) (view : View)
    (selection : ∀ i, (result i).receipt.result.derivationPath = drv ∧ (result i).receipt.result.outputName = i.val)
    (reads : ∀ i, ∃ journal registry tag s b t first,
      Acknowledged journal target (result i) (current i) registry tag s b t evidence ∧
      Interprets registry tag (current i).retained b first ∧
      (first = view ∨ ∃ active, Protected {a | a ∈ (current i).retained.observation.roots} active first view)) :
    (fun i => (result i).receipt.result.artifact) ∈
      directResults allowed (fun _ => none) drv [] names view facts ↔
    (∃ interpretation ∈ allowed facts, ∀ i,
      interpretation.output (result i).receipt.result.derivationPath
        (result i).receipt.result.outputName = some (result i).receipt.result.artifact) ∧
    ∀ i, required (current i).retained.observation ⊆ view.accepted := by
  apply acknowledged_shared_cut_iff (evidence := evidence) allowed facts drv names result target current view selection
  intro i; obtain ⟨_, _, _, _, _, _, _, ack, meaning, carry⟩ := reads i
  exact ⟨_, _, _, _, _, _, _, ack, meaning, carry.elim (fun h => h ▸ .refl) (fun ⟨_, h⟩ => .single ⟨_, h⟩)⟩
/-- A completed native step with publication installed need not be a
publication. Split at the actual terminal observation. On success the
selected call and publication are for the same recovered worker result. -/
public theorem advanceWorker_publication {remote : RemoteConfig} {pool : Pool} {store pub scope}
    {key job output} {s t : World} (mode : Pool.store pool = .inr store)
    (installed : Pool.publication pool = some pub)
    (dynamic : (Pool.config pool).dynamicScope = some scope)
    (ok : remote.advanceWorker pool key job output s = .ok () t) :
    (∃ u status, Pool.completed pool store key job output u = .ok (status, none) t ∧
      status ≠ .terminal .succeeded) ∨
    ∃ result expected offer u v,
      NativePublication.readCompleted store (LiveAdmission.Placement.firstCall offer key) u =
        .ok (.terminal .succeeded, some result) v ∧
      NativePublication.publish (Publication.journal pub) (Publication.destination pub) result v =
        .ok true t ∧
      result.handle.key = key ∧ offer.claimant = 0 ∧ offer.operation = 0 ∧
      expected.profile = scope.key ∧
      LaunchDescriptor.encode expected = .ok result.handle.dispatch.descriptor ∧
      expected.derivationPath = job.drvPath ∧ expected.outputName = output ∧
      (LaunchDescriptor.decode result.handle.dispatch.descriptor = .ok (.exact expected) →
        result.receipt.result.derivationPath = job.drvPath ∧ result.receipt.result.outputName = output) := by
  have done : ∃ result u, publishCompleted pool store key job output result u = .ok true t := by
    apply Triple.of_ok ok; unfold RemoteConfig.advanceWorker Pool.advanceGranted Pool.advance
    cases remote.plannedRealization <;> (simp only [Bool.false_eq_true, ↓reduceIte]; set_option experimental.vcgen true in vcgen <;> grind)
  obtain ⟨prior, u, done⟩ := done; apply Triple.of_ok done; unfold publishCompleted; simp only [installed]
  set_option experimental.vcgen true in vcgen <;> simp_all
  · obtain ⟨result, hcomp, hpub⟩ : ∃ result, pool.completed store key job output u = .ok (.terminal .succeeded, some result) _ ∧
        NativePublication.publish (Publication.journal pub) (Publication.destination pub) result _ = .ok true t := ⟨_, ‹_›, ‹_›⟩
    obtain ⟨expected, offer, chosen, offered, read⟩ := pool_completed hcomp
    obtain ⟨drvEq, nameEq, profile, _, _, _, encoded, claimant, operation, _⟩ := selected dynamic chosen offered
    obtain ⟨_, _, _, _, _, _, _, _, handle, _⟩ := readCompleted_exact read
    refine .inr ⟨result, expected, offer, u, _, read, hpub, by rw [handle]; rfl, claimant, operation,
      profile, by rw [handle]; exact encoded, drvEq, nameEq, fun decoded => ?_⟩
    obtain ⟨derivation, selectedOutput, _⟩ := result.receipt.known_output decoded
    exact ⟨derivation.trans drvEq, selectedOutput.trans nameEq⟩
  · obtain ⟨s', b', hcomp, hne⟩ : ∃ s' b', pool.completed store key job output u = .ok (s', b') t ∧ s' ≠ .terminal .succeeded := ⟨_, _, ‹_›, ‹_›⟩
    rcases b' with _ | _; · exact .inl ⟨_, _, hcomp, hne⟩
    obtain ⟨_, _, _, _, read⟩ := pool_completed hcomp; exact (hne (readCompleted_exact read).1).elim
/-- A single direct output is published at the verified receiving capture
exactly when one allowed realization supplies that artifact. The command
can be a replay of an earlier insertion whose reply was lost. -/
public theorem publish_singleton_iff {Fact : Type*} {drv output : String} (inserted : LinkEvidence)
    (ok : NativePublication.publish journal target result s = .ok true t)
    (history : InsertionHistory inserted journal target result s)
    (selection : result.receipt.result.derivationPath = drv ∧ result.receipt.result.outputName = output) :
    ∃ current registry tag b, Acknowledged journal target result current registry tag s b t
        (linked inserted) ∧
      ∀ view, Interprets registry tag current.retained b view →
        ∀ (allowed : Demand Fact (Interpretation String String Artifact)) facts,
          (fun _ => result.receipt.result.artifact) ∈
            directResults allowed (fun _ => none) drv [] {output} view facts ↔
          ∃ interpretation ∈ allowed facts,
            interpretation.output drv output = some result.receipt.result.artifact := by
  obtain ⟨current, registry, tag, b, ack⟩ := acknowledged_inserted inserted ok history
  refine ⟨current, registry, tag, b, ack, fun view meaning allowed facts => ?_⟩
  rw [acknowledged_publication_iff (evidence := linked inserted) allowed facts drv {output}
    (fun _ => result) target (fun _ => current) view
    (fun i => ⟨selection.1, selection.2.trans (Set.mem_singleton_iff.mp i.property).symm⟩)
    (fun _ => ⟨journal, registry, tag, s, b, t, view, ack, meaning, .inl rfl⟩)]
  have : Nonempty ({output} : Set String) := ⟨⟨output, rfl⟩⟩
  simp only [selection.1, selection.2, forall_const, (ack.at_capture meaning).2, and_true]
/-- The ordinary gateway and registration codec round trip this particular
positive job. Sharded evidence has a different envelope. -/
public def OrdinaryCodec (job : Iets.Job) : Prop :=
  ∃ text json, String.fromUTF8? (WorkEvidence.encode job.drvPath job.outputs) = some text ∧
    Json.parse text = .ok json ∧ (json.getObjVal? "parent").isOk = false ∧
    fromJson? json = .ok (⟨job.drvPath, job.outputs, none⟩ : WorkEvidence)
private theorem decode_job {item : Intent} {job : Iets.Job} {decoded : WorkEvidence}
    (codec : OrdinaryCodec job) (encoded : item.evidence = WorkEvidence.encode job.drvPath job.outputs)
    (read : WorkEvidence.decode item s = .ok decoded t) :
    decoded = ⟨job.drvPath, job.outputs, none⟩ := by
  obtain ⟨text, json, valid, parsed, ordinary, accepted⟩ := codec
  cases json with
  | obj fields =>
    have hAux (t : Std.DTreeMap.Internal.Impl String (fun _ => Json)) :
        Std.DTreeMap.Internal.Impl.contains "parent" t = (Std.DTreeMap.Internal.Impl.Const.get? t "parent").isSome := by
      induction t with | leaf => rfl | inner _ k _ l r ihl ihr =>
        simp only [Std.DTreeMap.Internal.Impl.contains, Std.DTreeMap.Internal.Impl.Const.get?]; cases compare "parent" k <;> simp [ihl, ihr]
    have notMem : "parent" ∉ fields := fun h => by
      have hEq : fields.contains "parent" = (fields.get? "parent").isSome := hAux fields.inner.inner
      rw [Std.TreeMap.Raw.mem_iff_contains, hEq] at h
      unfold Json.getObjVal? at ordinary; dsimp only at ordinary
      cases hVal : fields.get? "parent" with | none => rw [hVal] at h; cases h | some _ => rw [hVal] at ordinary; cases ordinary
    apply Triple.of_ok read; simp only [WorkEvidence.decode, encoded, valid]
    set_option experimental.vcgen true in vcgen <;> simp_all [Json.getObj?, pure, Except.pure]
  | _ =>
    dsimp only [fromJson?] at accepted; unfold instFromJsonWorkEvidence.fromJson at accepted
    simp [Json.getObjValAs?, Json.getObjValD, Option.getD, Except.toOption, Json.getObjVal?, fromJson?,
      Json.getStr?, Bind.bind, Except.bind, Except.mapError, throw] at accepted
/-- Matching the path is insufficient when the receiving store resolves
it to a different NAR in the same interpreted view. -/
public theorem Receiving.reject_stale {target result root pin registry tag t}
    (read : Receiving target result root pin registry tag t)
    {view : DestinationObservation Artifact String} {other : Artifact}
    (meaning : Interprets registry tag pin t view)
    (resolved : view.resolve other.path = some other)
    (same : other.path = root.path) (changed : other ≠ root) : False := by
  rw [same] at resolved; exact changed (Option.some.inj (resolved.symm.trans (read.2.2.2 view meaning).1))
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
/-- Follow a single registration returned by the materializer into the
gateway read of that same intent and key. The original input, registry
and worker histories must be anchored independently of the displayed
path. The launch descriptor and ordinary job use local codec premises. -/
public theorem Seen.at_destination {allocation : JobsetRunRegistry.Allocation} {cut : Cut} {item : Intent}
    {service : RemoteService} {observed : Option RunObservation}
    {native : Pool} {route : DynamicScope} {build : Jobset.Build}
    {info : Jobset.Publication} {path : String} {start stop : World}
    (seen : Seen allocation cut x) (valid : cut.intents.Valid)
    (address : x.address = (DurableService.scopeBytes scope, token.toUTF8))
    (decoded : DurableService.Decodes scope token x.run r)
    (issued : pool.forRun authority endpoint r reconstructionBytes s = .ok p t)
    (checked : p.checkOpen u = .ok () v)
    (reflected : Reflected cut p u v registry item x.handle.key)
    (anchored : prior.table.source = ⟨r.attempt.invocation.toNat, r.binding.source, r.binding.arguments⟩)
    (applied : Applied r prior reader limit registry note progress a b)
    (selected : (item, x.handle.key) ∈ progress.registrations)
    (worker : Stores.worker (RemoteService.stores service) = some native.observer)
    (dynamic : (Pool.config native).dynamicScope = some route)
    (read : RemoteService.readUnreserved service observed item x.handle.key start = .ok build stop)
    (publication : build.publication = some info) (advertised : build.outputPath = some path)
    (terminal : ∀ store, Pool.store native = .inr store → ∀ raw h assignment i j bytes,
      WorkEvidence.decode item start = .ok raw h →
      store.authority x.handle.key h = .ok (.terminal assignment .succeeded) i →
      store.read x.handle.key i = .ok (.terminal (.succeeded bytes)) j →
      cut.worker.read x.handle.key = .terminal (.succeeded bytes))
    (jobCodec : ∀ job : Iets.Job, item.evidence = WorkEvidence.encode job.drvPath job.outputs →
      OrdinaryCodec job)
    (descriptorCodec : ∀ (expected : LaunchDescriptor.Expected) descriptor,
      expected.profile = route.key → expected.storeDir = some (Pool.tools native).storeDir.toString →
      expected.originStore = some route.originStore → expected.targetStore = some route.targetStore →
      LaunchDescriptor.encode expected = .ok descriptor →
      LaunchDescriptor.decode descriptor = .ok (.exact expected)) :
    ∃ work : Descriptor, ∃ page z row job,
      work.attempt = x.run.attempt ∧ work.authority = authority ∧
      r.binding.producer.authority = some authority ∧
      work.profileBinding.toUTF8 = r.binding.producer.journalSource ∧
      some work.operation = r.binding.producer.operation ∧
      x.evaluation = ⟨0, none, work.encode⟩ ∧
      reader.readPage work.attempt prior.cursor.next limit a = .ok (.page page) z ∧
      page.attempt = work.attempt ∧ page.source = work.source ∧
      row ∈ page.reports ∧ row.ordinal = x.ordinal ∧ row.report.1.name = x.name ∧
      row.report.1.result = .ok job ∧ (∃ declared, (x.output, declared) ∈ job.outputs) ∧
      progress.state.table.interpret.result.membership x.name =
        some (⟨r.attempt.invocation.toNat, r.binding.source, r.binding.arguments⟩, job) ∧
      item = ⟨x.origin, x.ordinal, x.evidence⟩ ∧
      AtDestination x job route native build info path := by
  obtain ⟨work, page, z, row, job, declared, _, evaluation, _, _, attempt, owner, auth, _, profile, operation,
    reported, pageAttempt, pageSource, member, ordinal, name, answer, offer, membership, _, evidence, output, exactItem, _⟩ :=
    seen.from_open valid address decoded issued checked reflected applied selected
  rw [anchored] at membership
  refine ⟨work, page, z, row, job, attempt, owner, auth, profile, operation, evaluation,
    reported, pageAttempt, pageSource, member, ordinal, name, answer, ⟨declared, offer⟩, membership, exactItem, ?_⟩
  obtain ⟨store, pub, result, live, bytes, raw, assignment, expected, h, i, j, k, parsed, stores, configured, won,
    recorded, _, captured, _, _, _, accepted, selection, success, _, drv, destination, displayed, encoded, _, _,
    routeKey, dir, origin, target, _, agrees⟩ := published worker dynamic read publication advertised
  have encodedJob : item.evidence = WorkEvidence.encode job.drvPath job.outputs := by rw [exactItem]; exact evidence
  have jobEq := decode_job (jobCodec job encodedJob) encodedJob parsed
  have descriptor := descriptorCodec expected _ routeKey dir origin target encoded
  obtain ⟨receiptDrv, _, pathEq⟩ := agrees descriptor
  have shared := terminal store stores raw h assignment i j bytes parsed won recorded
  obtain ⟨handle, receipt, _⟩ := seen.matches_read live recorded (fun _ r => by rw [recorded] at r; cases r; exact shared) accepted
  have bytesEq : x.bytes = bytes := by cases seen.terminal.symm.trans shared; rfl
  rw [jobEq] at drv pathEq; rw [exactItem] at selection pathEq; obtain ⟨receiver, tag, final, proof⟩ := receiving captured
  exact ⟨selection, success, drv, by rw [receipt, receiptDrv, drv], output, by rw [receipt, displayed], pathEq, pub,
    result, live, expected, store, i, j, k, receiver, tag, stop, configured, destination, stores, by rwa [bytesEq],
    handle.symm, receipt.symm, by rw [handle]; exact descriptor, routeKey, origin, target, captured, final, by rwa [receipt]⟩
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
/-- Fixed-profile counterpart to a receiving observation. The historical
GET can report a configured path using the terminal assignment and its
exact grant receipt. Interpreting those reads at one cut excludes a
pending dispatch there and preserves replay across every extension. -/
public theorem historical_fixed {store : ReservedStore} {segment : String} {t a b c : World}
    {body : ByteArray} {payload : Json}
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
    (direct : RemoteService.scheduled service = none)
    (unreserved : Stores.reservedPublication (RemoteService.stores service) = none)
    (worker : Stores.worker (RemoteService.stores service) = some pool.observer)
    (statusOnly : Pool.store pool = .inl store) (fixed : (Pool.config pool).dynamicScope = none)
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
              build.publication = none ∧
              (build.status ≠ .succeeded → build.outputPath = none ∧ build.worker = none) ∧
              ∀ path, build.outputPath = some path →
                ∃ assignment descriptor x d e y,
                  RemoteService.readUnreserved service observed row.1 row.2 x = .ok build y ∧
                  FixedDisplay pool store row.1 row.2 build path x y assignment descriptor d e ∧
                  ∀ cut later : LedgerRead,
                    (∀ entry, store.authority row.2 d = .ok entry e → cut.authority row.2 = entry) →
                    (∀ reply, store.lookupGrantReceipt row.2 0 ⟨0, none, descriptor⟩ e = .ok reply y →
                      cut.lookupGrantReceipt row.2 0 ⟨0, none, descriptor⟩ = reply) →
                    Relation.ReflTransGen GrantRecovery.State.Step cut later →
                    cut.pendingDispatch row.2 = none ∧
                    later.grant row.2 0 ⟨0, none, descriptor⟩ = (.recorded (.granted assignment), later) := by
  obtain ⟨accepted, canonical, answer, reply, rendered⟩ := http_historical_ok decoded submitted sameId returned
  obtain ⟨project, name, era, number, _⟩ := answer.property
  obtain ⟨r, all, observed, v, w, th, inventory, pairs⟩ :=
    history_inventory start uses accepted covered serving opened page route direct unreserved worker reply
  refine ⟨canonical, answer.val, project, name, era, number, rendered, r, th, all, observed, v, w,
    inventory, (by simpa only [Array.length_toList] using pairs.length_eq), fun i build index => ?_⟩
  obtain ⟨row, attr, queried⟩ := attributed_at pairs index; obtain ⟨x, y, raw, withheld, called, same⟩ := queried.inspected
  obtain ⟨absent, unlabelled, pathResult⟩ := fixed_path worker statusOnly fixed called
  simp only [NativeFamily.display, absent] at same; subst raw; refine ⟨row, attr, absent, fun other => ?_, fun path shownPath => ?_⟩
  · cases found : build.outputPath
    · exact ⟨rfl, unlabelled found⟩
    · obtain ⟨_, _, _, _, status, _⟩ := pathResult _ found; exact (other status).elim
  · obtain ⟨assignment, descriptor, d, e, fd⟩ := pathResult path shownPath
    refine ⟨assignment, descriptor, x, d, e, y, called, fd, fun cut later authority receipt steps => ?_⟩
    obtain ⟨_, _, _, _, _, _, terminal, comparison, _⟩ := fd; have closed := authority _ terminal
    have kept := GrantRecovery.State.lookupGrantReceipt_survives_steps steps _ _ _ (receipt _ comparison)
    refine ⟨?_, later.lookupGrantReceipt_agrees_with_replay _ _ _ kept⟩
    cases current : cut.pendingDispatch row.2
    · rfl
    · have pending := cut.pending_dispatch_authority _ ‹_›; rw [closed] at pending; contradiction
/-- Both handlers come from the same configured service. A separate
listener suppresses reconciliation, but uses the same registration path. -/
public theorem opened_routes {config : Config} {remote : RemoteConfig} {o : World}
    (opened : openRemoteService config remote o = .ok front s) :
    ∃ service z wake, Hydra.Web.Jobsets.openDirect config remote o = .ok service z ∧
      @Jobset.Service.trigger front = (RemoteService.durable service).trigger wake ∧
      front.run = (RemoteService.durable service).readHistory
        (RemoteService.targets service) (RemoteService.readRun service) := by
  apply Triple.of_ok opened; unfold openRemoteService RemoteService.withGateway RemoteConfig.withGateway
  set_option experimental.vcgen true in vcgen <;> simp_all [EIO.pure_ok_iff] <;>
    first
    | (subst_vars; exact ⟨⟨fun _ => pure false, rfl⟩, rfl⟩)
    | (obtain ⟨rfl, rfl⟩ := ‹_ = _ ∧ _ = _›; exact ⟨⟨fun run => RemoteService.reconcile service run, rfl⟩, rfl⟩)
/-- On one open gateway, sequence a decoded trigger, any successful intervening
work and the historical GET callback. A successful response encodes the checked
session reply. At each advertised position, a protected page and the dynamic
worker route identify a capture for that row of the original attempt.
The session trace describes the protocol. Physical delivery remains separate. -/
public theorem opened_publication {config : Config} {remote : RemoteConfig}
    {o a : World} {between : IO Unit} {segment : String} {body bytes : ByteArray}
    {req : Std.Http.Request Std.Http.Body.Stream} {uri : Std.Http.URI.Path}
    {query : Option Std.Http.URI.Query} {ctx : Std.CancellationContext}
    (opened : openRemoteService config remote o = .ok front s)
    (decoded : Http.Trigger.decode body = .ok (force, some token))
    (submitted : (do let reply ← Http.Trigger.submit front p n body; between; pure reply : IO _) s =
      .ok (.accepted, Json.mkObj [("accepted", toJson true), ("runId", toJson id),
        ("durable", toJson true), ("replayed", toJson replayed)]) a)
    (target : req.line.uri = .originForm uri query) (method : req.line.method = .get)
    (parts : uri.segments.mapM Std.Http.URI.EncodedSegment.decode =
      some #["api", "v1", "jobsets", p, n, "runs", epoch, segment])
    (parsed : segment.toNat? = some id)
    (response : ∃ response u, handleRequest front req ctx a = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = .ok ∧ bodyData response.body = bytes) :
    toString id = segment ∧ ∃ service z answer c,
      Hydra.Web.Jobsets.openDirect config remote o = .ok service z ∧
      Http.dispatch front (.run p n epoch id) a =
        .ok (.observed (some (answer, front.logsEnabled))) c ∧
      bytes = (if front.logsEnabled then (toJson answer.val).setObjVal! "logsEnabled" true
        else toJson answer.val).compress.toUTF8 ∧
      (∀ old, ∃ final,
        let cmd := Jobset.Command.run p n epoch id
        (endpointLts (dispatched front a)).MTr (Hydra.Protocol.JobsetGateway.initial cmd old)
          [.com .caller .gateway (Hydra.Protocol.JobsetGateway.Value.command cmd),
           .com .gateway .caller (Hydra.Protocol.JobsetGateway.Value.result cmd (.observed (some (answer, front.logsEnabled))))] final) ∧
      ∀ (reg : Port) (issued : Issued) (before : Log) (view : View) (b : World)
        (pool : NativeWorker.Pool) (scope : DynamicScope),
        (RemoteService.durable service).Uses reg →
        Protects before (RemoteService.durable service) reg p n token force replayed s →
        Serves issued before (scopeBytes (p, n)) view →
        reg.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
          .ok (Protocol.JobsetRegistryRead.observe view (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b →
        RemoteService.scheduled service = none →
        Stores.reservedPublication (RemoteService.stores service) = none →
        Stores.worker (RemoteService.stores service) = some pool.observer →
        (Pool.config pool).dynamicScope = some scope →
        ∀ (i : Nat) (build : Build) (info : Jobset.Publication) (path : String),
          answer.val.run.builds[i]? = some build →
          build.publication = some info → build.outputPath = some path →
          ∃ (r : Matched (p, n) token force),
            TriggerHistory (RemoteService.durable service) reg (fun _ => pure false) p n token
              epoch force replayed id s b c (RemoteService.readRun service) r answer.val (fun _ => True) ∧
            ∃ all observed v w row x y,
              (Stores.intents (RemoteService.stores service)).observe v = .ok all w ∧
              AttributedRow service observed all r.val i build row ∧
              RemoteService.readUnreserved service observed row.1 row.2 x = .ok build y ∧
              ∃ store pub result live bytes,
                PublishedRead pool scope row.1 row.2 build info path x y store pub result live bytes := by
  obtain ⟨service, z, wake, configured, start, route⟩ := opened_routes opened
  obtain ⟨_, _, posted, rest⟩ := EIO.bind_ok submitted; obtain ⟨_, _, _, done⟩ := EIO.bind_ok rest
  obtain ⟨hEq, _⟩ := EIO.pure_ok done; cases hEq
  obtain ⟨_, _, parsedBody, accepted⟩ := submit_registered_iff.mp posted; rw [decoded] at parsedBody; cases parsedBody
  obtain ⟨canonical, _, answer, c, returned, _, rendered⟩ := (historical_body_iff front ctx a target method parts parsed bytes).mp response
  refine ⟨canonical, service, z, answer, c, configured, returned, rendered,
    fun old => (exchange_trace (dispatched front a) (.run p n epoch id) old _ ⟨c, returned⟩).imp fun _ h => h.1,
    fun reg issued before view b pool scope uses covered serving page direct unreserved worker dynamic i build info path index publication advertised => ?_⟩
  obtain ⟨r, th, all, observed, row, v, w, x, y, inventory, attr, read, pubRead⟩ :=
    trigger_retained start uses accepted covered serving uses page route direct unreserved worker dynamic returned index publication advertised
  exact ⟨r, th.weaken (fun _ _ => trivial), all, observed, v, w, row, x, y, inventory, attr, read, pubRead⟩
private theorem easync_submitted {first : Jobset.Service} {p n : String} {body : ByteArray}
    {id : Nat} {replayed : Bool} {post : Std.CancellationContext} {s a : World} {between : IO Unit}
    (taken : ((liftM (EAsync.lift (Http.Trigger.submit first p n body)) : ContextAsync _) post s).val.get =
      .ok (Http.Trigger.reply (.registered id replayed)))
    (continued : between ((liftM (EAsync.lift (Http.Trigger.submit first p n body)) : ContextAsync _) post s).state =
      .ok () a) :
    ∃ aSub, Http.Trigger.submit first p n body s = .ok (Http.Trigger.reply (.registered id replayed)) aSub ∧
      between aSub = .ok () a := by
  have h : (liftM (EAsync.lift (Http.Trigger.submit first p n body)) : ContextAsync _) post s =
      EAsync.lift (Http.Trigger.submit first p n body) s := rfl
  rw [h, Hydra.Web.Http.AsyncBridge.lift_easync_eq] at taken continued
  rw [Hydra.Web.Http.AsyncBridge.maybeTask_pure_get] at taken; dsimp only at continued
  cases hs : Http.Trigger.submit first p n body s with
  | error => rw [EIO.toBaseIO_eq_error.mpr hs] at taken; cases taken
  | ok val aSub => rw [EIO.toBaseIO_eq_ok.mpr hs] at taken continued; cases taken; exact ⟨aSub, rfl, continued⟩
/-- Follow the ordinary POST continuation across intervening work to a
historical GET, possibly served by a replacement. A protected page fixes
the original registration. For each advertised row, inventory reflection
and the worker and gateway projections identify the committed artifact
in the receiving capture. The response bytes are those of the handler.
Stream scheduling, delivery and later retention remain separate. -/
public theorem browser_commit {segment : String} {a b : World} {body bytes : ByteArray}
    {between : IO Unit} {req : Std.Http.Request Std.Http.Body.Stream} {uri : Std.Http.URI.Path}
    {query : Option Std.Http.URI.Query} {post get : Std.CancellationContext}
    (start : @Jobset.Service.trigger first = initial.trigger wake) (uses : initial.Uses old)
    (decoded : Http.Trigger.decode body = .ok (false, some token))
    (taken : ((liftM (EAsync.lift (Http.Trigger.submit first p n body)) : ContextAsync _) post s).val.get =
      .ok (Http.Trigger.reply (.registered id replayed)))
    (continued : between ((liftM (EAsync.lift (Http.Trigger.submit first p n body)) : ContextAsync _) post s).state =
      .ok () a)
    (covered : Protects before initial old p n token false replayed s)
    (serving : Serves issued before (scopeBytes (p, n)) view)
    (opened : (RemoteService.durable service).Uses current)
    (page : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
      .ok (Protocol.JobsetRegistryRead.observe view (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b)
    (route : front.run = (RemoteService.durable service).readHistory (RemoteService.targets service) (RemoteService.readRun service))
    (direct : RemoteService.scheduled service = none) (unreserved : Stores.reservedPublication (RemoteService.stores service) = none)
    (worker : Stores.worker (RemoteService.stores service) = some pool.observer) (dynamic : (Pool.config pool).dynamicScope = some scope)
    (target : req.line.uri = .originForm uri query) (method : req.line.method = .get)
    (parts : uri.segments.mapM Std.Http.URI.EncodedSegment.decode =
      some #["api", "v1", "jobsets", p, n, "runs", epoch, segment])
    (parsed : segment.toNat? = some id)
    (response : ∃ response u, handleRequest front req get a = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = .ok ∧ bodyData response.body = bytes) :
    toString id = segment ∧ ∃ (r : Matched (p, n) token false) (detail : Jobset.RunDetail), ∃ c all observed v w,
      TriggerHistory initial old wake p n token epoch false replayed id s b c
        (RemoteService.readRun service) r detail (fun state => between state = .ok () a) ∧
      front.run p n epoch id a = .ok (some detail) c ∧
      bytes = (if front.logsEnabled then (toJson detail).setObjVal! "logsEnabled" true
        else toJson detail).compress.toUTF8 ∧
      (Stores.intents (RemoteService.stores service)).observe v = .ok all w ∧
      ∀ (i : Nat) (build : Build) (info : Jobset.Publication) (path : String),
        detail.run.builds[i]? = some build → build.publication = some info →
        build.outputPath = some path →
        ∃ row x y, AttributedRow service observed all r.val i build row ∧
          RemoteService.readUnreserved service observed row.1 row.2 x = .ok build y ∧
          ∀ base calls (prior : SelectedIntent) (h : NativeResult.Dispatch),
            Registered base calls (prior, h.key) →
            Reflects (ReportMaterialization.Runtime.history base calls) all →
            prior.origin = ⟨r.val.attempt, build.selection.name, build.selection.output⟩ →
            row = (prior, h.key) ∧
            CommitClaim pool prior build path h x y (fun {_ _} receipt live =>
              ∀ receiver : DestinationObservation Artifact String,
                Coherent live.retained.observation.table receiver.references receiver.resolve receiver.accepted →
                AddressedClosure.usable receiver.references receiver.resolve receiver.accepted
                  {receipt.result.artifact}) := by
  obtain ⟨_, submitted, continued⟩ := easync_submitted taken continued
  obtain ⟨_, _, parsedPost, accepted⟩ := submit_registered_iff.mp submitted; rw [decoded] at parsedPost; cases parsedPost
  obtain ⟨canonical, _, answer, c, reply, served, rendered⟩ := (historical_body_iff front get a target method parts parsed bytes).mp response
  obtain ⟨r, all, observed, v, w, th, inventory, pairs⟩ :=
    history_inventory start uses accepted covered serving opened page route direct unreserved worker reply
  refine ⟨canonical, r, answer.val, c, all, observed, v, w, th.weaken (fun _ h => h ▸ continued), served, rendered,
    inventory, fun i build info path index publication advertised => ?_⟩
  obtain ⟨row, attr, queried⟩ := attributed_at pairs index; obtain ⟨x, y, called⟩ := queried.called advertised
  refine ⟨row, x, y, attr, called, fun base calls prior h registered reflected origin => ?_⟩
  have exactRow := prior_eq queried registered reflected origin; rw [exactRow] at called
  refine ⟨exactRow, fun writer reader cut nix echo j k committed roundtrip writes reads => ?_⟩
  obtain ⟨receipt, history, m, pub, result, live, rd, fresh, closed, cd⟩ :=
    advertised_commit committed worker dynamic called publication advertised roundtrip writes reads
  refine ⟨receipt, history, m, pub, result, live, rd, fresh, closed, cd, fun receiver coherent => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, roots, _⟩ := cd
  simpa only [roots, Array.mem_singleton, Set.ofPred_eq_eq_singleton] using live.retained.usable coherent
/-- From a protected registration (including a replay) to the UTF-8 body
prepared for an HTTP/1 history head. A replacement can use another provider.
The serving cut and observed registry call are required independently of the
successful HTTP status and the run number in the trigger result. -/
public theorem protected_history_body {replacement : DurableService} {jobs reader}
    {t a b : World} {body bytes : ByteArray} {chunks : List ByteArray}
    {req : Std.Http.Request Std.Http.Body.Stream} {ctx : Std.CancellationContext}
    (start : @Jobset.Service.trigger first = initial.trigger wake) (uses : initial.Uses old)
    (decoded : Http.Trigger.decode body = .ok (force, some token))
    (submitted : Http.Trigger.submit first p n body s =
      .ok (.accepted, Json.mkObj [("accepted", toJson true), ("runId", toJson id),
        ("durable", toJson true), ("replayed", toJson replayed)]) t)
    (covered : Protects before initial old p n token force replayed s) (serving : Serves issued before (scopeBytes (p, n)) view)
    (opened : replacement.Uses current)
    (page : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
      .ok (Protocol.JobsetRegistryRead.observe view (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b)
    (route : front.run = replacement.readHistory jobs reader)
    (checked : Http.Observation.Ingress.historyHead chunks p n epoch id = some req.line)
    (returned : ∃ response u, handleRequest front req ctx a =
      ⟨.pure (.ok response), u⟩ ∧ response.line.status = .ok ∧ bodyData response.body = bytes) :
    ∃ (detail : Jobset.RunDetail) (r : Matched (p, n) token force) (c : World),
      TriggerHistory initial old wake p n token epoch force replayed id s b c reader r detail (· = t) ∧
      replacement.inventoryPage (p, n) (id - 1).toUInt64 1 a = .ok #[r.val] b ∧
      front.run p n epoch id a = .ok (some detail) c ∧ detail.run.id = id ∧
      bytes = (if front.logsEnabled then (toJson detail).setObjVal! "logsEnabled" true
        else toJson detail).compress.toUTF8 := by
  obtain ⟨_, _, parsed, accepted⟩ := submit_registered_iff.mp submitted; rw [decoded] at parsed; cases parsed
  obtain ⟨answer, c, reply, read, rendered, _⟩ := (Http.Observation.Ingress.history_body checked front ctx a bytes).2.mp returned
  obtain ⟨r, run, u, shown, _, saved, matched, wakeState, invocation, _, singleton, era, _, reading, detail⟩ :=
    trigger_history start uses accepted covered serving opened page route reply
  exact ⟨answer.val, r, c, ⟨run, u, shown, saved, matched, wakeState, invocation, era, reading, detail⟩,
    singleton, read, answer.property.2.2.2.1, rendered⟩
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
private theorem terminal_replay {ledger : Ledger} {h : NativeResult.Dispatch}
    {receipt : NativeResult.Receipt h} (writer : Native) (nix : System.FilePath) (a : World)
    (stored : ledger.read h.key = .terminal (.succeeded receipt.encode))
    (decoded : NativeResult.read h receipt.encode = some receipt) :
    InterpretedCompletion writer (fun k => pure (ledger.read k)) nix h receipt.result.evidence
      .alreadyCommitted a a := by
  unfold InterpretedCompletion Hydra.Agent.Grpc.interpret; dsimp only; rw [map_eq_pure_bind]; refine Triple.ok_of ?_
  unfold completeEvidenced; dsimp only; rw [stored]; set_option experimental.vcgen true in vcgen <;> simp_all
/-- With unconstrained decision bytes, the successor can record the
original handle's very receipt. The terminal reader replays it even
though the original guard is now stale. The two authority assignments
differ, so this does not give a successful gateway check. -/
public theorem stale_replay (writer : Native) (nix : System.FilePath) (a : World) (descriptor : String) :
    let key : Key := ⟨5, 1⟩
    let h : NativeResult.Dispatch := ⟨key, ⟨13, 2, 0, descriptor⟩⟩
    ∀ receipt : NativeResult.Receipt h, NativeResult.read h receipt.encode = some receipt →
    let request : GrantRecovery.Request UInt64 String := ⟨2, none, descriptor⟩
    let initial := (((Evidenced.State.empty : Ledger).reserve key).grant key 13 request).2
    let decision := Evidenced.Decision.succeeded receipt.encode
    let original := (initial.resolve key 2 0 decision).2
    let successor := (initial.grant key 14 ⟨2, some 0, descriptor⟩).2
    let later := (successor.resolve key 2 1 decision).2
    let replays := fun state : Ledger =>
      InterpretedCompletion writer (fun k => pure (state.read k)) nix h receipt.result.evidence
        .alreadyCommitted a a
    replays original ∧ replays later ∧
      original.authority.lookupGrantReceipt key 13 request =
        later.authority.lookupGrantReceipt key 13 request ∧
      (original.resolve key 2 0 decision).1 = .alreadyCommitted ∧
      (later.resolve key 2 0 decision).1 = .stale ∧
      completed original key = some (.completed h decision) ∧
      completed later key = some (.completed ⟨key, ⟨14, 2, 1, descriptor⟩⟩ decision) := by
  intro key h receipt decoded request initial decision original successor later replays
  refine ⟨terminal_replay writer nix a rfl decoded, terminal_replay writer nix a rfl decoded, rfl, ?_, rfl, rfl, rfl⟩
  rw [original.resolve_replay key 2 0 decision rfl rfl]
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
/-- If any selected sibling lacks a checked handle, even an individually
retained result loses its path. Its worker, outcome and selection survive. -/
public theorem missing_member {withheld : Names} {build : Build} {info : Jobset.Publication}
    {path : String} {sibling : Row}
    (h : unavailable (some target) requested rows s = .ok withheld t)
    (many : 1 < (requested.filter (·.name == build.selection.name)).size)
    (retained : build.publication = some info) (live : info.retained = true)
    (single : build.outputPath = some path)
    (present : sibling ∈ rows) (same : sibling.build.selection.name = build.selection.name)
    (missing : sibling.member = none) :
    let result := display withheld build
    result.outputPath = none ∧ result.status = build.status ∧ result.worker = build.worker ∧
      result.selection = build.selection ∧ result.publication.any (·.retained) = false := by
  have blocked : build.selection.name ∈ withheld := by
    by_contra clear
    have unchanged : display withheld build = build := by simp [display, retained, clear]
    obtain ⟨_, _, call⟩ := displayed h many (info := info) (by rw [unchanged, retained]) live (by rw [unchanged, single])
    obtain ⟨_, found, _⟩ := observe_exact call
    obtain ⟨_, checked, _⟩ := found sibling (Array.mem_filter.mpr ⟨present, by simp [same]⟩)
    rw [missing] at checked; cases checked
  simp [display, retained, live, blocked]
/-- Read back the actual member passed to the joint registry call. A
winner sharing the same path cannot replace this journal observation. -/
public theorem member_read {pool : NativeWorker.Pool} {observed : Option RunObservation}
    {registration : RealizationHandoff.SelectedIntent × Completion.Key}
    {row : Row} {member : NativePublication.Member}
    (call : Hydra.Web.Jobsets.readNative pool.observer observed registration s = .ok row t)
    (live : row.member = some member) :
    ∃ evidence store publication result u v current,
      WorkEvidence.decode registration.1 s = .ok evidence u ∧
      NativeWorker.Pool.store pool = .inr store ∧ NativeWorker.Pool.publication pool = some publication ∧
      NativeWorker.Pool.completed pool store registration.2
        ⟨evidence.derivationPath, evidence.outputs⟩ registration.1.origin.selection u =
          .ok (.terminal .succeeded, some result) v ∧
      NativePublication.observe (NativeWorker.Publication.journal publication)
        (NativeWorker.Publication.destination publication) result v = .ok (some current) t ∧
      member = ⟨NativeWorker.Publication.destination publication, result, current⟩ := by
  unfold Hydra.Web.Jobsets.readNative at call
  obtain ⟨evidence, _, decoded, call⟩ := EIO.bind_ok call
  obtain ⟨⟨⟨_, _, _⟩, kept⟩, _, checked, done⟩ := EIO.bind_ok call
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok done; change kept = some member at live; subst kept
  obtain ⟨store, pub, result, v, current, installed, policy, completed, read, same, _⟩ :=
    NativeAttribution.inspected_member (pool := pool) checked (.inl rfl)
  exact ⟨evidence, store, pub, result, _, v, current, decoded, installed, policy, completed, read, Option.some.inj same⟩
/-- In one receiving view that faithfully interprets the final recursive
query and accepts the verified objects, the reachable union for every
paired output is usable. This grants no lifetime beyond that observation. -/
public theorem family_at_destination (positive : observe target requested rows s = .ok true t) :
    let members := rows.filterMap (·.member)
    let artifact := fun i : Fin members.size => members[i].result.receipt.result.artifact
    ∃ registry tag attachments a c d e stdout live receipt,
      (∀ m ∈ members, target.targets m.result registry m.current.retained.handle.key) ∧
      registry.observeSelectedWithAttachments (members.map (·.current.retained.handle)) tag a =
        .ok (some (receipt, attachments)) t ∧
      receipt.roots = members.map (·.result.receipt.result.artifact) ∧
      Command registry.nix registry.client #["store", "verify", "--stdin"]
        (some (String.intercalate "\n" (receipt.table.toList.map Prod.fst) ++ "\n")) stdout c d ∧
      PublicationEvidence.Query registry.nix registry.client
        ⟨registry.destination, tag, registry.storeDir⟩ receipt.roots live d e ∧
      (∀ view : DestinationObservation Artifact String,
        let recorded := recordedView receipt.table
        (∀ x ∈ referenceClosure recorded.resolved.refersTo (Set.range artifact),
          recorded.references x = view.references x ∧
          ∀ p ∈ recorded.references x, recorded.resolve p = view.resolve p) →
        (AddressedClosure.usable view.references view.resolve view.accepted (Set.range artifact) ↔
          (⋃ i, referenceClosure recorded.resolved.refersTo {artifact i}) ⊆ view.accepted)) ∧
      ∀ view : DestinationObservation Artifact String,
        (∀ path row, live[path]? = some row →
          view.resolve path = some (row.artifact path) ∧
          view.references (row.artifact path) = {x | x ∈ row.references}) →
        (∀ path ∈ receipt.table.toList.map Prod.fst, ∀ value,
          view.resolve path = some value → value ∈ view.accepted) →
        AddressedClosure.usable view.references view.resolve view.accepted (Set.range artifact) ∧
        (⋃ i, referenceClosure view.resolved.refersTo {artifact i}) ⊆ view.accepted := by
  intro members artifact; obtain ⟨_, _, receipt, call⟩ := observe_exact positive
  obtain ⟨roots, registry, tag, attachments, a, configured, read⟩ := Destination.family_read call
  obtain ⟨_, expected, _, e, captured⟩ := selected_capture read
  obtain ⟨_, _, _, _, c, d, stdout, _, live, _, _, verify, last, same⟩ := capture_calls captured
  have range : {x | x ∈ receipt.roots} = Set.range artifact := by
    rw [roots]; ext x; change x ∈ members.map (·.result.receipt.result.artifact) ↔ _
    simp only [Array.mem_iff_getElem, Array.size_map, Array.getElem_map, Set.mem_range]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨i, h⟩ => ⟨_, i.isLt, h⟩⟩
  refine ⟨registry, tag, attachments, a, c, d, e, stdout, live, receipt, configured, read, roots, verify, last, ?_, ?_⟩
  · intro view recorded agree
    have usable := receipt.usable (recorded_coherent _); rw [range] at usable; rw [← family_closure]
    exact usable_at_cut_iff (recorded := recorded) (receiver := view) usable agree
  · intro view registered accepted
    have usable := receipt.usable (verified_rows (receiver := view) same registered accepted)
    rw [range] at usable; refine ⟨usable, ?_⟩; rw [← family_closure]
    exact (usable_iff ..).mp ((AddressedClosure.usable_iff_resolved_usable_and_total
      _ _ _ _ view.resolved.refersTo (fun _ _ => Iff.rfl)).mp usable).1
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
/-- For the same evidence, a proposal fixes the whole key and reference.
Neither an identical output nor the input timestamp supplies a start. -/
public theorem necessary {scope dir target} {req : Request Unit SelectedIntent Nat}
    {seen : Evidence} {input : Nat} {bytes : ByteArray} {decision}
    (accepted : req.propose (policy scope dir target) (seen.attempt input) (.success bytes) =
      some decision) :
    req.key = seen.result.handle.key ∧ bytes = seen.result.receipt.encode ∧
    req.intent = seen.selected ∧ req.inputNotBefore = none ∧ req.startNotBefore = none := by
  obtain ⟨⟨key, fresh, checks⟩, _⟩ := (Request.propose_eq_some_iff _ _ _ _ _).mp accepted
  obtain ⟨noInput, selected, _, _, _, decoded, _⟩ := checks
  refine ⟨key.symm, (Grpc.Completion.read_encode decoded).symm, selected, noInput, ?_⟩
  cases h : req.startNotBefore with | none => rfl | some cutoff => obtain ⟨_, impossible, _⟩ := fresh.2 cutoff h; cases impossible
/-- Apply the policy at a position supplied by `historical_publication`.
Inventory reflection identifies the registered request. Assume only that
exact descriptors used on this route round trip. The policy can propose
precisely the observed terminal reference for that key, without either
freshness bound. It does not establish when a worker started. -/
public theorem historical_proposal {service : RemoteService} {pool : Pool} {scope : DynamicScope}
    {observed : Option RunObservation} {all : Array (SelectedIntent × Key)}
    {receipt : DurableReceipt} {row prior : SelectedIntent × Key} {base calls}
    {build : Build} {info : Jobset.Publication} {path : String}
    (worker : Stores.worker (RemoteService.stores service) = some pool.observer)
    (dynamic : (Pool.config pool).dynamicScope = some scope)
    (queried : ReadRow service observed all receipt row build)
    (registered : Registered base calls prior)
    (reflected : Reflects (ReportMaterialization.Runtime.history base calls) all)
    (origin : prior.1.origin = ⟨receipt.attempt, build.selection.name, build.selection.output⟩)
    (publication : build.publication = some info) (advertised : build.outputPath = some path)
    (codec : ∀ (expected : LaunchDescriptor.Expected) descriptor,
      expected.profile = scope.key → expected.storeDir = some (Pool.tools pool).storeDir.toString →
      expected.originStore = some scope.originStore → expected.targetStore = some scope.targetStore →
      LaunchDescriptor.encode expected = .ok descriptor →
      LaunchDescriptor.decode descriptor = .ok (.exact expected)) :
    row = prior ∧ ∃ store pub result live bytes s t u v,
      Pool.store pool = .inr store ∧ Pool.publication pool = some pub ∧
      store.read prior.2 s = .ok (.terminal (.succeeded bytes)) t ∧
      NativePublication.observe (Publication.journal pub) (Publication.destination pub) result u =
        .ok (some live) v ∧
      live.captured (Publication.journal pub) u v ∧
      result.handle.key = prior.2 ∧ result.receipt.encode = bytes ∧
      result.receipt.result.path = path ∧
      live.retained.observation.roots = #[result.receipt.result.artifact] ∧
      ∀ input key selected reference inputCut startCut,
        let request : Request Unit SelectedIntent Nat := ⟨key, (), selected, inputCut, startCut⟩
        let seen : Evidence := ⟨prior.1, result, Publication.destination pub, live⟩
        request.propose (policy scope (Pool.tools pool).storeDir.toString (Publication.destination pub))
            (seen.attempt input) (.success reference) = some (.succeeded reference) ↔
          key = prior.2 ∧ selected = prior.1 ∧ reference = bytes ∧ inputCut = none ∧ startCut = none := by
  have same := prior_eq queried registered reflected origin; subst row
  obtain ⟨a, b, read⟩ := queried.called advertised
  obtain ⟨store, pub, result, live, bytes, evidence, _, expected, _, s, t, u, decoded, owner, configured, _,
    terminal, _, captured, _, roots, handle, valid, _, _, _, drv, _, pathEq, encoded, _, _, profile, dir, source,
    target, _, agrees⟩ := published worker dynamic read publication advertised
  have descriptor := codec _ _ profile dir source target encoded; obtain ⟨sameDrv, output, agreesPath⟩ := agrees descriptor
  have keyEq : result.handle.key = prior.2 := congrArg (·.key) handle; have canonical := Grpc.Completion.read_encode valid
  refine ⟨rfl, store, pub, result, live, bytes, s, t, u, b, owner, configured, terminal,
    captured, observe_exact captured, keyEq, canonical, pathEq.symm, roots, ?_⟩
  intro input key selected reference inputCut startCut request seen; constructor
  · intro ok; obtain ⟨key', ref, intent, cut, start⟩ := necessary ok; exact ⟨key'.trans keyEq, intent, ref.trans canonical, cut, start⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; apply (Request.propose_eq_some_iff _ _ _ _ _).mpr
    refine ⟨⟨keyEq, ⟨by simp [request], by simp [request]⟩, rfl, rfl, rfl, rfl, rfl, valid, rfl, roots,
      evidence, expected, a, _, decoded, descriptor, profile, dir, source, target, sameDrv.trans drv,
      output, by rw [pathEq] at agreesPath; exact agreesPath⟩, rfl⟩
end Hydra.Web.Jobsets.NativeAttribution.Reuse
