module

public import HydraWebGatewayLaws.Jobsets.NativeAttribution
public import HydraWebGatewayLaws.Jobsets.NativeAttribution.Open
public import HydraWebGatewayLaws.Jobsets.NativeAttribution.Inventory
public import HydraSystemLaws.Delivery.NativePublication
public import HydraRegistryRealizationApi.RealizationRegistration
public import HydraWeb.Jobsets.Remote
public import HydraWeb.Jobsets.NativeWorker
public import HydraFoundationProof.WP
public import HydraWebGatewayLaws.Jobsets.Remote
public import HydraSystemLaws.Store.PublicationRefinement.Joint.Retention
public import HydraSystemLaws.Store.PublicationRefinement.Joint.Interval
public import HydraEvaluationLaws.Execution.JobPublication.Capabilities
import HydraDeliveryNixLaws.NativePublication
import HydraWebLocalLaws.Jobsets.Inventory
import all HydraWeb.Jobsets.Remote
import all HydraWeb.Jobsets.NativeWorker
import all HydraWeb.Jobsets.SelectedPublication
import all HydraWeb.Jobsets.NativeAdmission
import all HydraWeb.Jobsets.NativeFamily
import all HydraAdmission.LiveAdmission
import all HydraWebGatewayLaws.Jobsets.NativeAttribution
import all HydraSystemLaws.Delivery.NativePublication
import all HydraSystemLaws.Store.PublicationRefinement.Joint.Retention
import all HydraCompletionApi.Completion
import all HydraSystemLaws.Store.PublicationTransfer
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic

/-! Trace an advertised native path through the actual worker, publication,
destination verification, and joint family reads. Provider observations remain
distinct and require an assignment history. -/


namespace Hydra.Web.Jobsets.NativeAttribution

section Display

open Hydra.Agent Hydra.Completion Hydra.Controller NativeWorker Hydra.Evaluator
open NativePublication
open Hydra.WP
open Hydra.Web.Jobsets (Stores RemoteService RunObservation)
open RealizationHandoff (SelectedIntent)
open Hydra.Jobset (Build)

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
    | grind [Except.toOption]
    | (cases observed with
       | none => grind [Except.toOption]
       | some checked => dsimp only [result] at *; grind [Except.toOption])

private theorem pool_completed {store : ReservedEvidenceStore UInt64 UInt64 String ByteArray} {result : Completed}
    (h : Pool.completed pool store key job output s = .ok (status, some result) t) :
    ∃ expected place, Config.expected (Pool.config pool) (Pool.tools pool) job output = .ok expected ∧
      Pool.placement pool expected = .ok place ∧
      readCompleted store (place.firstCall key) s = .ok (status, some result) t := by
  apply Triple.of_ok h; unfold Pool.completed
  set_option experimental.vcgen true in vcgen <;> simp_all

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
  | some pair =>
    cases pair; simp_all [directBuild]
    refine ⟨history, result, ?_, rfl, rfl, rfl, by rintro rfl; rfl⟩
    simpa [Pool.observer] using ‹_›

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
  cases he : DerivationEvidence.request (Pool.tools pool).storeDir job output <;>
    rw [he] at chosen <;> cases chosen
  rename_i request; unfold Pool.placement at offered
  generalize eq : LaunchDescriptor.encode _ = encoded at offered
  cases encoded <;> cases offered
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, request, rfl⟩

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
  obtain ⟨⟨_, member⟩, _, inspected, done⟩ := EIO.bind_ok hp
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok done
  obtain ⟨store, pub, result, z, current, hs, hpub, hc, ho, _, display⟩ :=
    inspected_member inspected (.inr ⟨_, _, rfl⟩)
  obtain ⟨hhist, hr, hi, pathEq⟩ : history = _ ∧ realized = _ ∧ info = _ ∧ path = _ :=
    by simpa only [Prod.mk.injEq, Option.some.injEq] using display
  obtain ⟨expected, place, chosen, offered, rc⟩ := pool_completed hc
  obtain ⟨drvEq, nameEq, profile, dir, origin, target, encoded, claimant, operation, request, outputEq⟩ :=
    selected dynamic chosen offered
  obtain ⟨_, assignment, bytes, v, w, authority, readBytes, lookup, handle, receipt⟩ := readCompleted_exact rc
  refine ⟨store, pub, result, current, bytes, evidence, assignment, expected, u, v, w, z, decoded,
    hs, hpub, authority, readBytes, ?_, ho, observe_exact ho, current.exactRoot, ?_, receipt,
    selection, statusEq hhist, ?_, drv, hi, pathEq, ?_, drvEq, nameEq, profile, dir, origin, target, ?_, ?_⟩
  · rw [handle]; simpa only [LiveAdmission.Placement.firstCall, claimant, operation] using lookup
  · rw [handle]; simp only [LiveAdmission.Placement.firstCall, claimant, operation]
  · rw [workerEq, hr]; rfl
  · rw [handle]; exact encoded
  · rw [outputEq]; exact request.unique
  · intro decodedDesc
    obtain ⟨a, b, c⟩ := result.receipt.known_output decodedDesc
    refine ⟨a.trans (drvEq.trans drv.symm), b.trans nameEq, (request.agrees_iff path).mpr ?_⟩
    exact fun literal mem => (c literal (outputEq.trans mem)).symm.trans pathEq.symm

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
  have eq := seen.terminal.symm.trans (reflected _ read)
  cases eq
  obtain ⟨handle, receipt⟩ := Agent.Grpc.Completion.read_unique seen.decoded decoded
  exact ⟨handle, receipt, by rw [receipt, current.exactRoot]⟩

private theorem matched_profile {expected : LaunchDescriptor.Expected}
    (fixed : (Pool.config pool).dynamicScope = none)
    (chosen : Config.expected (Pool.config pool) (Pool.tools pool) job output = .ok expected) :
    ∃ profile ∈ (Pool.config pool).profiles, Profile.expected profile (Pool.tools pool) = expected ∧
      profile.derivationPath = job.drvPath ∧ profile.outputName = output ∧
      OutputPath.agrees job.outputs output profile.outputPath = true := by
  unfold Config.expected at chosen; simp only [fixed] at chosen; unfold Config.profileFor at chosen
  cases found : (Pool.config pool).profiles.find? (fun profile =>
    profile.derivationPath == job.drvPath && profile.outputName == output) with
  | none => rw [found] at chosen; cases chosen
  | some profile =>
    have equal := Array.find?_some found
    simp only [Bool.and_eq_true, beq_iff_eq] at equal
    cases agrees : OutputPath.agrees job.outputs output profile.outputPath <;>
      rw [found] at chosen <;> simp only [agrees] at chosen <;> cases chosen
    exact ⟨profile, Array.mem_of_find?_eq_some found, rfl, equal.1, equal.2, agrees⟩

private theorem winner {store : ReservedStore} {call : Hydra.GrantProposal.Call UInt64 UInt64 String}
    {assignment : Authorized.Assignment} {grant : WorkerDispatch.Grant}
    (read : winningGrant store call assignment s = .ok (some grant) t) :
    store.lookupGrantReceipt call.key call.operation call.request s =
      .ok (some (.recorded (.granted assignment))) t := by
  unfold winningGrant at read
  obtain ⟨r, _, lookup, read⟩ := EIO.bind_ok read
  cases r with
  | granted g =>
    obtain ⟨_, receipt, h⟩ := (WorkerDispatch.recover_iff _ _ _).mp lookup
    dsimp only at read; split at read
    · rename_i eq; rw [h] at eq
      obtain ⟨hEq, rfl⟩ := EIO.pure_ok read; cases hEq; exact eq ▸ receipt
    · cases (EIO.pure_ok read).1
  | _ => cases (EIO.pure_ok read).1

private theorem observed_fixed {store : ReservedStore} {label : Option String}
    (statusOnly : Pool.store pool = .inl store)
    (fixed : (Pool.config pool).dynamicScope = none)
    (answer : pool.observe key job output s = .ok (status, some ⟨path, label⟩) t) :
    status = .terminal .succeeded ∧ label = some (Pool.config pool).name ∧
    ∃ profile ∈ (Pool.config pool).profiles, ∃ assignment descriptor u,
      store.authority key s = .ok (.terminal assignment .succeeded) u ∧
      store.lookupGrantReceipt key 0 ⟨0, none, descriptor⟩ u =
        .ok (some (.recorded (.granted assignment))) t ∧
      LaunchDescriptor.encode (Profile.expected profile (Pool.tools pool)) = .ok descriptor ∧
      profile.derivationPath = job.drvPath ∧ profile.outputName = output ∧
      profile.outputPath = path ∧ OutputPath.agrees job.outputs output path = true := by
  cases hchosen : Config.expected (Pool.config pool) (Pool.tools pool) job output with
  | error =>
    exfalso; apply Triple.of_ok answer; unfold Pool.observe
    set_option experimental.vcgen true in vcgen <;> simp_all
  | ok expected =>
    cases hplace : Pool.placement pool expected with
    | error =>
      exfalso; apply Triple.of_ok answer; unfold Pool.observe
      set_option experimental.vcgen true in vcgen <;> simp_all
    | ok place =>
      obtain ⟨profile, member, rfl, drv, named, agrees⟩ := matched_profile fixed hchosen
      unfold Pool.placement at hplace
      generalize encoded : LaunchDescriptor.encode _ = code at hplace
      cases code <;> cases hplace
      let Goal := status = .terminal .succeeded ∧ label = some (Pool.config pool).name ∧
        ∃ profile ∈ (Pool.config pool).profiles, ∃ assignment descriptor u,
          store.authority key s = .ok (.terminal assignment .succeeded) u ∧
          store.lookupGrantReceipt key 0 ⟨0, none, descriptor⟩ u =
            .ok (some (.recorded (.granted assignment))) t ∧
          LaunchDescriptor.encode (Profile.expected profile (Pool.tools pool)) = .ok descriptor ∧
          profile.derivationPath = job.drvPath ∧ profile.outputName = output ∧
          profile.outputPath = path ∧ OutputPath.agrees job.outputs output path = true
      change Goal
      apply Triple.of_ok answer
      unfold Pool.observe
      set_option experimental.vcgen true in vcgen <;> simp_all
      rename_i _ _ _ _ _ hplace_eq _ _ hOut _
      unfold Pool.placement at hplace_eq
      rw [encoded] at hplace_eq
      obtain ⟨rfl⟩ := Except.ok.inj hplace_eq
      obtain ⟨hStatus, hout, rfl⟩ := hOut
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
  obtain ⟨_, _, h1, h2⟩ := EIO.bind_ok hb
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok h1; dsimp only at h2; obtain ⟨rfl, rfl⟩ := EIO.pure_ok h2
  change pool.observePublication _ _ _ _ = _ at hp
  unfold Pool.observePublication at hp
  obtain ⟨⟨reply, member⟩, _, hp, done⟩ := EIO.bind_ok hp
  obtain ⟨hEq1, rfl⟩ := EIO.pure_ok done; cases hEq1
  unfold Pool.inspect at hp; simp only [statusOnly] at hp
  obtain ⟨⟨history, result⟩, w, observedAt, done⟩ := EIO.bind_ok hp
  obtain ⟨hEq2, rfl⟩ := EIO.pure_ok done; cases hEq2
  cases result with
  | none => exact ⟨rfl, fun _ => rfl, fun _ impossible => by cases impossible⟩
  | some r =>
    cases r; refine ⟨rfl, fun impossible => (by cases impossible), ?_⟩; rintro path ⟨⟩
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
  cases pool; cases other; cases store; cases policy; cases tools; cases destination; rfl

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
  let action := NativePublication.observe (Publication.journal pub) (Publication.destination pub) result
  let root := fun observed : Option (Current (Publication.destination pub) result) =>
    observed.map fun checked => (⟨Publication.destination pub, result, checked⟩ : NativePublication.Member)
  cases hx : action u with
  | error err v =>
    have hCur : (liftM (action >>= fun observed => pure (root observed)).toBaseIO :
        IO (Except IO.Error (Option NativePublication.Member))) u = .ok (.error err) v := by
      rw [EIO.lift_BaseIO_eq, EIO.toBaseIO_eq, EIO.bind_of_error _ hx]
    erw [EIO.bind_of_ok _ hCur, EIO.toBaseIO_eq_error.mpr hx]
    exact (EIO.bind_of_ok _ (EIO.pure_eq _ v)).trans (EIO.pure_eq _ v)
  | ok answer v =>
    have hCur : (liftM (action >>= fun observed => pure (root observed)).toBaseIO :
        IO (Except IO.Error (Option NativePublication.Member))) u = .ok (.ok (root answer)) v := by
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
  intro journal destination checked
  have check := recheck evidenced installed done
  dsimp only [RemoteService.readUnreserved]; rw [EIO.bind_of_ok _ decoded]; simp only [worker]
  erw [EIO.bind_of_ok _ check]; dsimp only; rw [EIO.bind_of_ok _ (EIO.pure_eq _ _)]
  refine ⟨_, EIO.pure_eq _ _, rfl, rfl, ?_⟩
  dsimp only [checked, journal, destination]
  cases h : NativePublication.observe (Publication.journal pub) (Publication.destination pub) result v with
  | error => rw [EIO.toBaseIO_eq_error.mpr h]; exact ⟨rfl, rfl⟩
  | ok answer =>
    rw [EIO.toBaseIO_eq_ok.mpr h]
    cases answer with
    | none => exact ⟨rfl, rfl⟩
    | some live =>
      obtain ⟨_, _, _, _, rc⟩ := pool_completed done
      exact ⟨rfl, rfl, observe_exact h, live.exactRoot, read_observe_lineage rc h⟩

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

open Hydra.Controller Hydra.Agent Hydra.Completion Hydra.Evaluator
open NativePublication NativeWorker
open Hydra.Store Hydra.Store.PublicationEvidence
open Hydra.Store.PublicationRefinement Hydra.Store.PublicationRefinement.Joint
open Hydra.JobPublication Hydra.Availability
open Hydra.WP Std.WP
open Hydra.Web.Jobsets (Stores RemoteService)
open Lean (Json fromJson?)
open Hydra.Realization (Interpretation)
open Hydra.JobPublication (DestinationObservation)

variable {target : Destination} {result : Completed} {journal : NativePublication.Journal}
  {s t : World}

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
  have verified := retained_read captured
  refine ⟨configured, current.exactRoot, verified, ?_⟩
  intro view meaning
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, verify, last, same⟩ := capture_calls captured
  obtain ⟨rows, trusted⟩ := meaning _ _ _ _ verify last
  have coherent := verified_rows (receiver := view) same rows trusted
  have usable := current.retained.observation.usable coherent
  obtain ⟨closure, accepted⟩ := verified.closure meaning
  have roots : {x | x ∈ current.retained.observation.roots} =
      ({result.receipt.result.artifact} : Set Artifact) := by
    ext x
    simp [current.exactRoot]
  rw [roots] at usable closure accepted
  refine ⟨?_, usable, closure, closure.symm ▸ accepted⟩
  have checked := current.retained.observation.checked
  simp only [checkClosure, Bool.and_eq_true] at checked
  have resolved := of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp checked.1.2
    result.receipt.result.artifact (by simp [current.exactRoot]))
  obtain ⟨_, found, identity⟩ := Option.map_eq_some_iff.mp resolved
  exact (coherent found).1.trans (congrArg some identity)

/-- A retained native read identifies the exact root, including NAR hash
and size. The final recursive query must be interpreted together with
verification, including all addresses and direct references. -/
public theorem receiving {current : Current target result}
    (observed : NativePublication.observe journal target result s = .ok (some current) t) :
    ∃ registry tag b, Receiving target result result.receipt.result.artifact current.retained registry tag b := by
  obtain ⟨registry, tag, _, _, configured, _, _, _, a, b, captured⟩ := observe_exact observed
  rw [← current.exactRoot] at captured
  exact ⟨registry, tag, b, receiving_capture configured captured⟩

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
  obtain ⟨read, current, tag, x, y, reference, operation, observed, ⟨a, b, captured⟩, accepted⟩ := fresh
  subst key ref
  rw [← current.exactRoot] at captured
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
  have same : registry = other := prior.1.1.symm.trans configured.1
  subst other
  have decoded := (NamedReceipt.Handoff.active_capture observed).1
  rw [link _ _ _ _ accepted read] at decoded
  rw [← now.exactRoot] at captured
  have current := receiving_capture configured captured
  refine ⟨Except.ok.inj (decoded.symm.trans (NamedReceipt.Handoff.active_capture live).1),
    (capture_result captured).2.1, fresh, z, current, ⟨u, v, a, read, live, captured⟩, ?_⟩
  intro previous view oldMeaning newMeaning stable root
  have roots : {a | a ∈ before.retained.observation.roots} = ({root} : Set Artifact) := by
    ext a; simp [before.exactRoot, root]
  have replay := fun lost => prior.2.2.1.replay oldMeaning current.2.2.1 newMeaning
    (now.exactRoot.trans before.exactRoot.symm) stable lost
  simp only [roots] at replay
  exact ⟨(replay ∅).1, fun lost => (replay lost).2⟩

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
  rcases publish_at_capture ok with ⟨registry, key, ref, v, configured, _, read, matched⟩ |
    ⟨current, registry, tag, b, fresh⟩
  · obtain ⟨original, start, _, stop, missing, published, link⟩ := history ref v read
    rcases publish_at_capture published with ⟨_, _, _, _, _, _, previous, _⟩ |
      ⟨current, other, tag, b, fresh⟩
    · rw [missing] at previous; cases previous
    have same := fresh.1.1
    have registryEq := configured.1.symm.trans same.1
    have keyEq := configured.2.symm.trans same.2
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
  rcases publish_at_capture ok with ⟨registry, key, ref, v, configured, _, read, matched⟩ |
    ⟨current, registry, tag, b, fresh⟩
  · obtain ⟨original, start, y, stop, issued, stored, answer⟩ := history ref v read
    obtain ⟨other, current, tag, u, x, targetEq, scope, saved, missing, live, a, b, captured⟩ :=
      issued.capture
    have registryEq := configured.1.symm.trans targetEq.1
    have keyEq := configured.2.symm.trans targetEq.2
    subst registry key ref
    rw [← current.exactRoot] at captured
    refine ⟨current, other, tag, b, ok, original, start, stop,
      ⟨receiving_capture targetEq captured, (capture_result captured).2.1, scope,
        u, x, y, a, missing, live, captured, ?_⟩, .inr ⟨v, read, matched⟩⟩
    have reply := issued.reply
    rcases answer with accepted | ⟨cause, lost⟩
    · rw [accepted] at reply; exact .inl reply
    · rw [lost] at reply; exact .inr ⟨stored, cause, reply⟩
  · obtain ⟨receiving, selector, scope, v, x, y, a, read, live, captured, accepted⟩ := fresh
    exact ⟨current, registry, tag, b, ok, journal, s, t,
      ⟨receiving, selector, scope, v, x, y, a, read, live, captured, .inl accepted⟩,
      .inl ⟨rfl, rfl, rfl⟩⟩

local notation "View" => DestinationObservation Artifact String

/-- The verification command and final recursive read jointly certify the
recorded closure at capture. No journal timestamp serves as that read. -/
public theorem Acknowledged.at_capture {journal target result current registry tag s b t evidence}
    (ack : Acknowledged journal target result current registry tag s b t evidence)
    {view : View} (meaning : Interprets registry tag current.retained b view) :
    Present current.retained.observation view ∧
    required current.retained.observation ⊆ view.accepted := by
  obtain ⟨_, _, _, _, accepted, _⟩ := ack
  exact present_of_coherent (accepted.1.2.2.1.coherent meaning)

/-- Follow the protected steps of the native receipt to the receiving observation. -/
public abbrev ProtectedUntil := Hydra.Store.PublicationRefinement.Joint.ProtectedUntil

/-- The native handoff uses the shared registration preservation law. -/
public theorem ProtectedUntil.present {receipt first last}
    (steps : ProtectedUntil receipt first last) (initial : Present receipt first) :
    Present receipt last :=
  Hydra.Store.PublicationRefinement.Joint.ProtectedUntil.present steps initial

/-- A prior acknowledgement cannot supply protection to a later observation
missing even one dependency. Another root can still be live there. -/
public theorem Acknowledged.dropped {journal target result current registry tag s b t evidence}
    (ack : Acknowledged journal target result current registry tag s b t evidence)
    {first last : View} (meaning : Interprets registry tag current.retained b first)
    {object : Artifact} (needed : object ∈ required current.retained.observation)
    (gone : last.resolve object.path = none) :
    ¬ ProtectedUntil current.retained.observation first last := by
  intro steps
  have found := (steps.present (ack.at_capture meaning).1 object needed).1
  rw [gone] at found
  cases found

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
  intro gap receipt
  exact ⟨Relation.ReflTransGen.refl, fun path =>
    ack.dropped meaning needed (last := gap) (by simp [gap]) path.1⟩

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
  apply acknowledged_shared_cut_iff (evidence := evidence) allowed facts drv names result target
    current view selection
  intro i
  obtain ⟨_, _, _, _, _, _, _, ack, meaning, carry⟩ := reads i
  exact ⟨_, _, _, _, _, _, _, ack, meaning, carry.elim (fun h => h ▸ .refl) (fun ⟨_, h⟩ => .single ⟨_, h⟩)⟩

private theorem checked_publication {remote : RemoteConfig} {pool : Pool} {store key job output}
    {s t : World} (mode : Pool.store pool = .inr store)
    (ok : remote.advanceWorker pool key job output s = .ok () t) :
    ∃ result u, publishCompleted pool store key job output result u = .ok true t := by
  apply Triple.of_ok ok
  unfold RemoteConfig.advanceWorker Pool.advanceGranted Pool.advance
  cases remote.plannedRealization <;>
    (simp only [Bool.false_eq_true, ↓reduceIte]
     set_option experimental.vcgen true in vcgen <;> grind)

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
  obtain ⟨prior, u, done⟩ := checked_publication mode ok
  apply Triple.of_ok done; unfold publishCompleted; simp only [installed]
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
  · obtain ⟨s', b', hcomp, hne⟩ : ∃ s' b', pool.completed store key job output u = .ok (s', b') t ∧ s' ≠ .terminal .succeeded :=
      ⟨_, _, ‹_›, ‹_›⟩
    cases b' with
    | none => exact .inl ⟨_, _, hcomp, hne⟩
    | some _ => obtain ⟨_, _, _, _, read⟩ := pool_completed hcomp; exact (hne (readCompleted_exact read).1).elim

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
  refine ⟨current, registry, tag, b, ack, ?_⟩
  intro view meaning allowed facts
  have exactSelection (i : ({output} : Set String)) : result.receipt.result.derivationPath = drv ∧
      result.receipt.result.outputName = i.val :=
    ⟨selection.1, selection.2.trans (Set.mem_singleton_iff.mp i.property).symm⟩
  rw [acknowledged_publication_iff (evidence := linked inserted) allowed facts drv {output}
    (fun _ => result) target (fun _ => current) view exactSelection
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
    have noParent : fields.contains "parent" = false := by
      have hAux (t : Std.DTreeMap.Internal.Impl String (fun _ => Json)) :
          Std.DTreeMap.Internal.Impl.contains "parent" t =
            (Std.DTreeMap.Internal.Impl.Const.get? t "parent").isSome := by
        induction t with
        | leaf => rfl
        | inner _ k _ l r ihl ihr =>
          simp only [Std.DTreeMap.Internal.Impl.contains, Std.DTreeMap.Internal.Impl.Const.get?]
          cases compare "parent" k <;> simp [ihl, ihr]
      have hEq : fields.contains "parent" = (fields.get? "parent").isSome := hAux fields.inner.inner
      rw [hEq]
      cases hVal : fields.get? "parent" with
      | none => rfl
      | some _ =>
        unfold Json.getObjVal? at ordinary; dsimp only at ordinary
        rw [hVal] at ordinary; cases ordinary
    have notMem : "parent" ∉ fields := fun h => by
      rw [Std.TreeMap.Raw.mem_iff_contains, noParent] at h; cases h
    apply Triple.of_ok read
    simp only [WorkEvidence.decode, encoded, valid]
    set_option experimental.vcgen true in vcgen <;> simp_all [Json.getObj?, pure, Except.pure]
  | _ =>
    dsimp only [fromJson?] at accepted
    unfold instFromJsonWorkEvidence.fromJson at accepted
    simp [Json.getObjValAs?, Json.getObjValD, Option.getD, Except.toOption,
      Json.getObjVal?, fromJson?, Json.getStr?, Bind.bind, Except.bind,
      Except.mapError, throw] at accepted

/-- Matching the path is insufficient when the receiving store resolves
it to a different NAR in the same interpreted view. -/
public theorem Receiving.reject_stale {target result root pin registry tag t}
    (read : Receiving target result root pin registry tag t)
    {view : DestinationObservation Artifact String} {other : Artifact}
    (meaning : Interprets registry tag pin t view)
    (resolved : view.resolve other.path = some other)
    (same : other.path = root.path) (changed : other ≠ root) : False := by
  rw [same] at resolved
  exact changed (Option.some.inj (resolved.symm.trans (read.2.2.2 view meaning).1))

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
  obtain ⟨work, page, z, row, job, declared, _, evaluation, _, _, attempt, owner, auth, _,
    profile, operation, reported, pageAttempt, pageSource, member, ordinal, name, answer,
    offer, membership, _, evidence, output, exactItem, _⟩ :=
    seen.from_open valid address decoded issued checked reflected applied selected
  rw [anchored] at membership
  refine ⟨work, page, z, row, job, attempt, owner, auth, profile, operation, evaluation,
    reported, pageAttempt, pageSource, member, ordinal, name, answer, ⟨declared, offer⟩, membership, exactItem, ?_⟩
  obtain ⟨store, pub, result, live, bytes, raw, assignment, expected, h, i, j, k,
    parsed, stores, configured, won, recorded, _, captured, _, _, _, accepted, selection, success,
    _, drv, destination, displayed, encoded, _, _, routeKey, dir, origin, target, _, agrees⟩ :=
      published worker dynamic read publication advertised
  have encodedJob : item.evidence = WorkEvidence.encode job.drvPath job.outputs := by rw [exactItem]; exact evidence
  have jobEq := decode_job (jobCodec job encodedJob) encodedJob parsed
  have descriptor := descriptorCodec expected _ routeKey dir origin target encoded
  obtain ⟨receiptDrv, _, pathEq⟩ := agrees descriptor
  have shared := terminal store stores raw h assignment i j bytes parsed won recorded
  obtain ⟨handle, receipt, _⟩ := seen.matches_read live recorded (fun decision returned => by
    rw [recorded] at returned; cases returned; exact shared) accepted
  have bytesEq : x.bytes = bytes := by cases seen.terminal.symm.trans shared; rfl
  rw [jobEq] at drv pathEq; rw [exactItem] at selection pathEq
  have buildDrv : build.derivationPath = job.drvPath := drv
  obtain ⟨receiver, tag, final, proof⟩ := receiving captured
  exact ⟨selection, success, buildDrv, by rw [receipt, receiptDrv, buildDrv], output,
    by rw [receipt, displayed], pathEq, pub, result, live, expected, store, i, j, k, receiver, tag,
    stop, configured, destination, stores, by rw [bytesEq]; exact recorded, handle.symm, receipt.symm,
    by rw [handle]; exact descriptor, routeKey, origin, target, captured, final, by rw [receipt]; exact proof⟩

end Destination

end Hydra.Web.Jobsets.NativeAttribution


/-! Invert the native family check on historical reads. -/

namespace Hydra.Web.Jobsets.NativeFamily

open Hydra.Controller Hydra.Jobset NativePublication
open Hydra.Store Hydra.Store.PublicationEvidence
open Hydra.Store.PublicationRefinement Hydra.Store.PublicationRefinement.Joint
open Hydra.JobPublication Hydra.Availability
open Hydra.WP Std.WP
open Hydra.Web.Jobsets (Stores RemoteService)
open Lean (Json fromJson?)
open Hydra.Realization (Interpretation)
open Hydra.JobPublication (DestinationObservation)

variable {target : Destination} {result : Completed} {journal : NativePublication.Journal}
  {s t : World}

local notation "Names" => Std.HashSet (List String)

private theorem grouped (name : α → List String) (xs : Array α) (job : List String) :
    (groups name xs).getD job #[] = xs.filter (fun x => name x == job) := by
  have inv : ∀ i m, m = groups name xs → i = xs.size →
      m.getD job #[] = (xs.extract 0 i).filter (fun x => name x == job) := by
    rintro _ _ rfl rfl
    unfold groups
    apply Array.foldl_induction (fun i (m : Std.HashMap (List String) (Array α)) =>
      m.getD job #[] = (xs.extract 0 i).filter (fun x => name x == job))
    · simp
    intro i m ih
    rw [Std.HashMap.getD_insert, Array.extract_succ_right (by omega) i.isLt, Array.filter_push]
    split
    · rename_i same
      erw [ite_eq_left same]
      rw [beq_iff_eq.mp same, ih]
      rfl
    · rename_i different
      erw [ite_eq_right different]
      exact ih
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
    rcases pair with ⟨name, chosen⟩
    rw [List.foldlM_cons] at h
    obtain ⟨next, _, step, rest⟩ := EIO.bind_ok h
    obtain ⟨clear, later⟩ := ih rest
    have hstep : (next = initial ∧ (chosen.size ≤ 1 ∨
        ∃ a b, observe target chosen (inventory.getD name #[]) a = .ok true b)) ∨
        next = initial.insert name := by
      apply Triple.of_ok step
      set_option experimental.vcgen true in vcgen <;> grind
    rcases hstep with ⟨rfl, h1⟩ | rfl
    · refine ⟨clear, fun mem => ?_⟩
      rcases List.mem_cons.mp mem with eq | inTail
      · cases eq; exact h1.resolve_left (by omega)
      · exact later inTail
    · simp only [Std.HashSet.mem_insert, beq_iff_eq, not_or] at clear
      refine ⟨clear.2, fun mem => ?_⟩
      rcases List.mem_cons.mp mem with eq | inTail
      · cases eq; exact (clear.1 rfl).elim
      · exact later inTail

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
    intro blocked
    unfold display at retained shown
    split at retained
    · rename_i prior was
      rw [was] at shown
      cases present : prior.retained <;> simp [present, blocked] at retained shown
      cases Option.some.inj (was.symm.trans retained)
      exact Bool.false_ne_true (present.symm.trans live)
    · rename_i was
      change build.publication = some info at retained
      rw [was] at retained
      cases retained
  unfold unavailable at h
  dsimp only at h
  rw [← grouped (·.name) requested] at many
  rw [← grouped (·.name) requested, ← grouped (·.build.selection.name) rows]
  apply (checked many h clear).2
  rw [Std.HashMap.mem_toList_iff_getElem?_eq_some]
  rw [Std.HashMap.getD_eq_getD_getElem?] at many ⊢
  cases eq : (groups Selection.name requested)[build.selection.name]? with
  | none => rw [eq] at many; cases many
  | some => rfl

/-- Each row keeps its original dispatch key, output name and path. The
selected family permits a permutation of the caller's output order. -/
public theorem observe_exact (h : observe target requested rows s = .ok true t) :
    (rows.toList.map (fun row => row.build.selection)).Perm requested.toList ∧
    (∀ row ∈ rows, ∃ member, row.member = some member ∧ row.key = member.result.handle.key ∧
      row.build.selection.output = member.result.receipt.result.outputName ∧
      row.build.outputPath = some member.result.receipt.result.path) ∧
    ∃ receipt, target.observeFamily (rows.filterMap (·.member)) s = .ok (some receipt) t := by
  apply Triple.of_ok h
  unfold observe
  set_option experimental.vcgen true in vcgen <;> simp_all [Except.toOption]
  · rename_i hvalid _ _ _
    simpa [Function.comp_def] using (exactSelections_iff ..).mp hvalid.1.1.1
  · rename_i hvalid _ _ _ _
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp ‹_ ∈ rows›
    have ok := hvalid.2 i hi
    unfold aligned at ok
    cases eq : rows[i].member with
    | none => simp [eq] at ok
    | some member => simp [eq] at ok; exact ⟨member, rfl, ok.1.1.1.1.1.1.2, ok.1.1.1.2, ok.1.2⟩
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
    obtain ⟨_, _, call⟩ := displayed h many (info := info) (by rw [unchanged, retained])
      live (by rw [unchanged, single])
    obtain ⟨_, found, _⟩ := observe_exact call
    obtain ⟨_, checked, _⟩ := found sibling (Array.mem_filter.mpr ⟨present, by simp [same]⟩)
    rw [missing] at checked
    cases checked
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
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok done
  change kept = some member at live
  subst kept
  obtain ⟨store, pub, result, v, current, installed, policy, completed, read, same, _⟩ :=
    NativeAttribution.inspected_member (pool := pool) checked (.inl rfl)
  exact ⟨evidence, store, pub, result, _, v, current, decoded, installed, policy,
    completed, read, Option.some.inj same⟩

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
  intro members artifact
  obtain ⟨_, _, receipt, call⟩ := observe_exact positive
  obtain ⟨roots, registry, tag, attachments, a, configured, read⟩ := Destination.family_read call
  obtain ⟨_, expected, _, e, captured⟩ := selected_capture read
  obtain ⟨_, _, _, _, c, d, stdout, _, live, _, _, verify, last, same⟩ := capture_calls captured
  have range : {x | x ∈ receipt.roots} = Set.range artifact := by
    rw [roots]; ext x; change x ∈ members.map (·.result.receipt.result.artifact) ↔ _
    simp only [Array.mem_iff_getElem, Array.size_map, Array.getElem_map, Set.mem_range]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨i, h⟩ => ⟨_, i.isLt, h⟩⟩
  refine ⟨registry, tag, attachments, a, c, d, e, stdout, live, receipt, configured, read,
    roots, verify, last, ?_, ?_⟩
  · intro view recorded agree
    have usable := receipt.usable (recorded_coherent _)
    rw [range] at usable; rw [← family_closure]
    exact usable_at_cut_iff (recorded := recorded) (receiver := view) usable agree
  · intro view registered accepted
    have usable := receipt.usable (verified_rows (receiver := view) same registered accepted)
    rw [range] at usable
    refine ⟨usable, ?_⟩; rw [← family_closure]
    exact (usable_iff ..).mp ((AddressedClosure.usable_iff_resolved_usable_and_total
      _ _ _ _ view.resolved.refersTo (fun _ _ => Iff.rfl)).mp usable).1

end Hydra.Web.Jobsets.NativeFamily
