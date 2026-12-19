module

public import HydraWebGatewayLaws.Jobsets.NativeAttribution
public import HydraSystemLaws.Delivery.NativePublication
import HydraDeliveryNixLaws.NativePublication
public import HydraRegistryRealizationApi.RealizationRegistration
public import HydraWeb.Jobsets.Remote
public import HydraFoundationProof.WP
public import HydraWebGatewayLaws.Jobsets.Remote
import all HydraWeb.Jobsets.Remote
import all HydraWeb.Jobsets.NativeWorker
import all HydraWeb.Jobsets.SelectedPublication
import all HydraAdmission.LiveAdmission

/-! Trace an advertised native path through the actual worker and
publication reads. This establishes one current observation. It does
not establish which intent belongs to a browser command or how long
the receiver keeps the artifact. -/


namespace Hydra.Web.Jobsets.NativeAttribution

open Hydra.Agent Hydra.Completion Hydra.Controller NativeWorker Hydra.Evaluator
open NativePublication
open Hydra.WP

variable {pool : Pool} {key : Key} {job : Iets.Job} {output : String} {s t : World}
  {status : Observation} {realized : Option Realized} {info : Hydra.Jobset.Publication} {path : String}

/-- Either a displayed path or a retained family member identifies the
same completed winner, journal observation and exact live handle. -/
public theorem inspected_member {reply : NativeWorker.Reply} {member : Option NativePublication.Member}
    (h : pool.inspect key job output s = .ok (reply, member) t)
    (positive : member.isSome = true ∨ ∃ info path, reply.2.2 = some (info, some path)) :
    ∃ store publication result u current,
      Hydra.Web.Jobsets.NativeWorker.Pool.store pool = .inr store ∧ Hydra.Web.Jobsets.NativeWorker.Pool.publication pool = some publication ∧
      Hydra.Web.Jobsets.NativeWorker.Pool.completed pool store key job output s = .ok (.terminal .succeeded, some result) u ∧
      NativePublication.observe (Hydra.Web.Jobsets.NativeWorker.Publication.journal publication) (Hydra.Web.Jobsets.NativeWorker.Publication.destination publication)
        result u = .ok (some current) t ∧
      member = some ⟨Hydra.Web.Jobsets.NativeWorker.Publication.destination publication, result, current⟩ ∧
      reply = (.terminal .succeeded,
        some ⟨result.receipt.result.path, some (Hydra.Web.Jobsets.NativeWorker.Pool.config pool).name⟩,
        some (⟨(Hydra.Web.Jobsets.NativeWorker.Publication.destination publication).name, true, none⟩, some result.receipt.result.path)) := by
  unfold Pool.inspect at h
  cases hs : Hydra.Web.Jobsets.NativeWorker.Pool.store pool <;> cases hp : Hydra.Web.Jobsets.NativeWorker.Pool.publication pool <;> simp only [hs, hp] at h
  all_goals try
    obtain ⟨⟨_,_⟩,_,_,h⟩ := EIO.bind_ok h
    obtain ⟨hEq, rfl⟩ := EIO.pure_ok h
    cases hEq
    simp at positive
  · obtain ⟨⟨history,completed⟩,u,hc,h⟩ := EIO.bind_ok h
    dsimp only at h
    split at h
    · obtain ⟨current,v,hcur,h⟩ := EIO.bind_ok h
      cases current with
      | error =>
        obtain ⟨hEq, rfl⟩ := EIO.pure_ok h
        cases hEq
        simp [Except.toOption] at positive
      | ok root =>
        cases root with
        | none =>
          obtain ⟨hEq, rfl⟩ := EIO.pure_ok h
          cases hEq
          simp [Except.toOption] at positive
        | some displayed =>
          obtain ⟨hEq, rfl⟩ := EIO.pure_ok h
          cases hEq
          have obs := EIO.lift_toBaseIO_ok hcur
          cases completed with
          | none => cases (EIO.pure_ok obs).1
          | some result =>
            obtain ⟨checked,w,hobs,hr⟩ := EIO.bind_ok obs
            cases checked with
            | none => cases (EIO.pure_ok hr).1
            | some checked =>
              obtain ⟨hEq2, rfl⟩ := EIO.pure_ok hr
              cases hEq2
              exact ⟨_, _, result, u, checked, rfl, rfl, hc, hobs, rfl, rfl⟩
    · obtain ⟨hEq, rfl⟩ := EIO.pure_ok h
      cases hEq
      simp at positive

private structure CompletedWitness (pool : Pool) (store : ReservedEvidenceStore UInt64 UInt64 String ByteArray)
    (key : Key) (job : Iets.Job) (output : String) (s t : World) (status : Observation)
    (result : Completed) where
  expected : LaunchDescriptor.Expected
  place : LiveAdmission.Placement UInt64 UInt64 String
  chosen : Config.expected (Hydra.Web.Jobsets.NativeWorker.Pool.config pool)
    (Hydra.Web.Jobsets.NativeWorker.Pool.tools pool) job output = .ok expected
  offered : Pool.placement pool expected = .ok place
  read : readCompleted store (place.firstCall key) s = .ok (status, some result) t

private theorem completed {store : ReservedEvidenceStore UInt64 UInt64 String ByteArray} {result : Completed}
    (h : Hydra.Web.Jobsets.NativeWorker.Pool.completed pool store key job output s = .ok (status, some result) t) :
    Nonempty (CompletedWitness pool store key job output s t status result) := by
  unfold Hydra.Web.Jobsets.NativeWorker.Pool.completed at h
  cases e : Config.expected (Hydra.Web.Jobsets.NativeWorker.Pool.config pool) (Hydra.Web.Jobsets.NativeWorker.Pool.tools pool) job output with
  | error =>
    rw [e] at h
    obtain ⟨_,_,_,h⟩ := EIO.bind_ok h
    cases (EIO.pure_ok h).1
  | ok expected =>
    rw [e] at h
    obtain ⟨p,_,hp,h⟩ := EIO.bind_ok h
    cases he : Pool.placement pool expected <;> rw [he] at hp
    · cases (IO.ofExcept_ok hp).1
    · obtain ⟨hEq, rfl⟩ := IO.ofExcept_ok hp
      cases hEq
      exact ⟨⟨expected, p, e, he, h⟩⟩

open RealizationHandoff (SelectedIntent)
open Hydra.Jobset (Build)
variable {service : Hydra.Web.Jobsets.RemoteService} {observed : Option Hydra.Web.Jobsets.RunObservation}
  {intent : SelectedIntent} {build : Build}

private structure NativeWitness (pool : Pool) (service : Hydra.Web.Jobsets.RemoteService)
    (observed : Option Hydra.Web.Jobsets.RunObservation) (intent : SelectedIntent) (key : Key)
    (info : Hydra.Jobset.Publication) (path : String) (build : Build) (s t : World) where
  evidence : WorkEvidence
  u : World
  history : Observation
  realized : Option Realized
  decoded : WorkEvidence.decode intent s = .ok evidence u
  observed : pool.observePublication key ⟨evidence.derivationPath, evidence.outputs⟩
    intent.origin.selection u = .ok (history, realized, some (info, some path)) t
  selection : build.selection = ⟨intent.origin.name, intent.origin.selection⟩
  derivation : build.derivationPath = evidence.derivationPath
  worker : build.worker = realized.bind (·.worker)
  status : history = .terminal .succeeded → build.status = .succeeded

private theorem native
    (worker : Hydra.Web.Jobsets.Stores.worker (Hydra.Web.Jobsets.RemoteService.stores service) = some pool.observer)
    (read : Hydra.Web.Jobsets.RemoteService.readUnreserved service observed intent key s = .ok build t)
    (publication : build.publication = some info) (advertised : build.outputPath = some path) :
    Nonempty (NativeWitness pool service observed intent key info path build s t) := by
  unfold Hydra.Web.Jobsets.RemoteService.readUnreserved at read
  obtain ⟨evidence,u,hd,h⟩ := EIO.bind_ok read
  simp only [worker] at h
  obtain ⟨⟨status, realized, pub⟩,v,hp,hb⟩ := EIO.bind_ok h
  obtain ⟨_, _, h1, h2⟩ := EIO.bind_ok hb
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok h1
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok h2
  cases pub with
  | none => cases publication
  | some pair =>
    rcases pair with ⟨_,_⟩
    cases publication
    cases advertised
    exact ⟨⟨evidence,u,status,realized,hd,hp,rfl,rfl,rfl,by rintro rfl; rfl⟩⟩

variable {scope : DynamicScope}

private structure SelectedWitness (pool : Pool) (job : Iets.Job) (output : String)
    (scope : DynamicScope) (expected : LaunchDescriptor.Expected)
    (place : LiveAdmission.Placement UInt64 UInt64 String) where
  drvEq : expected.derivationPath = job.drvPath
  nameEq : expected.outputName = output
  profile : expected.profile = scope.key
  dir : expected.storeDir = some (Hydra.Web.Jobsets.NativeWorker.Pool.tools pool).storeDir.toString
  origin : expected.originStore = some scope.originStore
  target : expected.targetStore = some scope.targetStore
  request : DerivationEvidence.Request (Hydra.Web.Jobsets.NativeWorker.Pool.tools pool).storeDir job output
  outputEq : expected.outputPath = request.reportedPath
  encoded : LaunchDescriptor.encode expected = .ok place.descriptor
  claimant : place.claimant = 0
  operation : place.operation = 0

private theorem selected {expected : LaunchDescriptor.Expected}
    {place : LiveAdmission.Placement UInt64 UInt64 String}
    (dynamic : (Hydra.Web.Jobsets.NativeWorker.Pool.config pool).dynamicScope = some scope)
    (chosen : Config.expected (Hydra.Web.Jobsets.NativeWorker.Pool.config pool) (Hydra.Web.Jobsets.NativeWorker.Pool.tools pool) job output = .ok expected)
    (offered : Pool.placement pool expected = .ok place) :
    Nonempty (SelectedWitness pool job output scope expected place) := by
  unfold Config.expected at chosen
  simp only [dynamic] at chosen
  cases he : DerivationEvidence.request (Hydra.Web.Jobsets.NativeWorker.Pool.tools pool).storeDir job output <;>
    rw [he] at chosen <;> cases chosen
  rename_i request
  unfold Pool.placement at offered
  generalize eq : LaunchDescriptor.encode _ = encoded at offered
  cases encoded <;> cases offered
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, request, rfl, eq, rfl, rfl⟩⟩

/-- Invert the internal native read for the supplied intent and key. The
protected inventory must still associate them. The receipt comparison
uses a round trip only for the descriptor encoded on this call. -/
public theorem published
    (worker : Hydra.Web.Jobsets.Stores.worker (Hydra.Web.Jobsets.RemoteService.stores service) = some pool.observer)
    (dynamic : (Hydra.Web.Jobsets.NativeWorker.Pool.config pool).dynamicScope = some scope)
    (read : Hydra.Web.Jobsets.RemoteService.readUnreserved service observed intent key s = .ok build t)
    (publication : build.publication = some info) (advertised : build.outputPath = some path) :
    ∃ evidence store pub result current assignment bytes expected u v w z,
      WorkEvidence.decode intent s = .ok evidence u ∧
      Hydra.Web.Jobsets.NativeWorker.Pool.store pool = .inr store ∧
      Hydra.Web.Jobsets.NativeWorker.Pool.publication pool = some pub ∧
      store.authority key u = .ok (.terminal assignment .succeeded) v ∧
      store.read key v = .ok (.terminal (.succeeded bytes)) w ∧
      store.lookupGrantReceipt key 0 ⟨0, none, result.handle.dispatch.descriptor⟩ w =
        .ok (some (.recorded (.granted assignment))) z ∧
      NativePublication.observe (Hydra.Web.Jobsets.NativeWorker.Publication.journal pub) (Hydra.Web.Jobsets.NativeWorker.Publication.destination pub) result z =
        .ok (some current) t ∧
      current.retained.observation.roots = #[result.receipt.result.artifact] ∧
      result.handle = ⟨key, ⟨0, 0, assignment, result.handle.dispatch.descriptor⟩⟩ ∧
      NativeResult.read result.handle bytes = some result.receipt ∧
      build.selection = ⟨intent.origin.name, intent.origin.selection⟩ ∧
      build.status = .succeeded ∧ build.worker = some (Hydra.Web.Jobsets.NativeWorker.Pool.config pool).name ∧
      build.derivationPath = evidence.derivationPath ∧
      info = ⟨(Hydra.Web.Jobsets.NativeWorker.Publication.destination pub).name, true, none⟩ ∧ path = result.receipt.result.path ∧
      LaunchDescriptor.encode expected = .ok result.handle.dispatch.descriptor ∧
      expected.derivationPath = evidence.derivationPath ∧ expected.outputName = intent.origin.selection ∧
      expected.profile = scope.key ∧ expected.storeDir = some (Hydra.Web.Jobsets.NativeWorker.Pool.tools pool).storeDir.toString ∧
      expected.originStore = some scope.originStore ∧ expected.targetStore = some scope.targetStore ∧
      Outputs.named evidence.outputs intent.origin.selection = [expected.outputPath] ∧
      (LaunchDescriptor.decode result.handle.dispatch.descriptor = .ok (.exact expected) →
        result.receipt.result.derivationPath = build.derivationPath ∧
        result.receipt.result.outputName = intent.origin.selection ∧
        Outputs.agrees evidence.outputs intent.origin.selection path = true) := by
  obtain ⟨nw⟩ := native worker read publication advertised
  have hp := nw.observed
  unfold Pool.observePublication at hp
  obtain ⟨⟨_, member⟩, _, inspected, done⟩ := EIO.bind_ok hp
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok done
  obtain ⟨store,pub,result,z,current,hs,hpub,hc,ho,_,display⟩ :=
    inspected_member inspected (.inr ⟨_, _, rfl⟩)
  obtain ⟨hhist, hr, hi, pathEq⟩ : nw.history = _ ∧ nw.realized = _ ∧ info = _ ∧ path = _ :=
    by simpa only [Prod.mk.injEq, Option.some.injEq] using display
  obtain ⟨cw⟩ := completed hc
  obtain ⟨sw⟩ := selected dynamic cw.chosen cw.offered
  obtain ⟨_,assignment,bytes,v,w,authority,readBytes,lookup,handle,receipt⟩ := readCompleted_exact cw.read
  refine ⟨nw.evidence,store,pub,result,current,assignment,bytes,cw.expected,nw.u,v,w,z,nw.decoded,
    hs,hpub,authority,readBytes,?_,ho,current.exactRoot,?_,receipt,nw.selection,nw.status hhist,?_,
    nw.derivation,hi,pathEq,?_,sw.drvEq,sw.nameEq,sw.profile,sw.dir,sw.origin,sw.target,?_,?_⟩
  · rw [handle]
    simpa only [LiveAdmission.Placement.firstCall, sw.claimant, sw.operation] using lookup
  · rw [handle]; simp only [LiveAdmission.Placement.firstCall, sw.claimant, sw.operation]
  · rw [nw.worker, hr]; rfl
  · rw [handle]; exact sw.encoded
  · rw [sw.outputEq]; exact sw.request.unique
  · intro decoded
    obtain ⟨a,b,c⟩ := result.receipt.known_output decoded
    refine ⟨a.trans (sw.drvEq.trans nw.derivation.symm), b.trans sw.nameEq,
      (sw.request.agrees_iff path).mpr ?_⟩
    intro literal member
    exact (c literal (sw.outputEq.trans member)).symm.trans pathEq.symm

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
    (fixed : (Hydra.Web.Jobsets.NativeWorker.Pool.config pool).dynamicScope = none)
    (chosen : Config.expected (Hydra.Web.Jobsets.NativeWorker.Pool.config pool) (Hydra.Web.Jobsets.NativeWorker.Pool.tools pool) job output = .ok expected) :
    ∃ profile ∈ (Hydra.Web.Jobsets.NativeWorker.Pool.config pool).profiles, Profile.expected profile (Hydra.Web.Jobsets.NativeWorker.Pool.tools pool) = expected ∧
      profile.derivationPath = job.drvPath ∧ profile.outputName = output ∧
      OutputPath.agrees job.outputs output profile.outputPath = true := by
  unfold Config.expected at chosen
  simp only [fixed] at chosen
  unfold Hydra.Web.Jobsets.NativeWorker.Config.profileFor at chosen
  cases found : (Hydra.Web.Jobsets.NativeWorker.Pool.config pool).profiles.find? (fun profile =>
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
    (read : Hydra.Web.Jobsets.NativeWorker.winningGrant store call assignment s = .ok (some grant) t) :
    store.lookupGrantReceipt call.key call.operation call.request s =
      .ok (some (.recorded (.granted assignment))) t := by
  unfold Hydra.Web.Jobsets.NativeWorker.winningGrant at read
  obtain ⟨r, u, lookup, read⟩ := EIO.bind_ok read
  cases r with
  | granted g =>
    obtain ⟨a, receipt, h⟩ := (WorkerDispatch.recover_iff _ _ _).mp lookup
    dsimp only at read
    split at read
    · rename_i eq
      rw [h] at eq
      obtain ⟨hEq, rfl⟩ := EIO.pure_ok read
      cases hEq
      exact eq ▸ receipt
    · cases (EIO.pure_ok read).1
  | _ => cases (EIO.pure_ok read).1

private structure ObservedFixedWitness (pool : Pool) (store : ReservedStore) (key : Key)
    (job : Iets.Job) (output : String) (status : Observation) (path : String)
    (label : Option String) (s t : World) where
  statusEq : status = .terminal .succeeded
  labelEq : label = some (Hydra.Web.Jobsets.NativeWorker.Pool.config pool).name
  profile : Profile
  mem : profile ∈ (Hydra.Web.Jobsets.NativeWorker.Pool.config pool).profiles
  assignment : Authorized.Assignment
  descriptor : String
  u : World
  auth : store.authority key s = .ok (.terminal assignment .succeeded) u
  receipt : store.lookupGrantReceipt key 0 ⟨0, none, descriptor⟩ u =
    .ok (some (.recorded (.granted assignment))) t
  encoded : LaunchDescriptor.encode
    (Profile.expected profile (Hydra.Web.Jobsets.NativeWorker.Pool.tools pool)) = .ok descriptor
  drv : profile.derivationPath = job.drvPath
  named : profile.outputName = output
  out : profile.outputPath = path
  agrees : OutputPath.agrees job.outputs output path = true

private theorem observed_fixed {store : ReservedStore} {label : Option String}
    (statusOnly : Hydra.Web.Jobsets.NativeWorker.Pool.store pool = .inl store)
    (fixed : (Hydra.Web.Jobsets.NativeWorker.Pool.config pool).dynamicScope = none)
    (answer : pool.observe key job output s = .ok (status, some ⟨path, label⟩) t) :
    Nonempty (ObservedFixedWitness pool store key job output status path label s t) := by
  unfold Pool.observe at answer
  simp only [statusOnly] at answer
  obtain ⟨authority, u, read, answer⟩ := EIO.bind_ok answer
  split at answer
  · cases chosen : Config.expected (Hydra.Web.Jobsets.NativeWorker.Pool.config pool) (Hydra.Web.Jobsets.NativeWorker.Pool.tools pool) job output with
    | error => rw [chosen] at answer; cases (EIO.pure_ok answer).1
    | ok expected =>
      rw [chosen] at answer
      obtain ⟨place, v, created, answer⟩ := EIO.bind_ok answer
      cases hp : Pool.placement pool expected <;> rw [hp] at created
      · cases (IO.ofExcept_ok created).1
      · obtain ⟨hEq, rfl⟩ := IO.ofExcept_ok created
        cases hEq
        obtain ⟨result, w, checked, answer⟩ := EIO.bind_ok answer
        cases result with
        | none => cases (EIO.pure_ok answer).1
        | some g =>
          have receipt := winner checked
          obtain ⟨profile, member, rfl, drv, named, agrees⟩ := matched_profile fixed chosen
          obtain ⟨hEq2, rfl⟩ := EIO.pure_ok answer
          cases hEq2
          unfold Pool.placement at hp
          generalize encoded : LaunchDescriptor.encode _ = code at hp
          cases code <;> cases hp
          exact ⟨⟨rfl, rfl, profile, member, _, _, _, read, receipt, encoded, drv, named, rfl, agrees⟩⟩
  · cases (EIO.pure_ok answer).1

/-- Fixed profiles report the path selected by a historical assignment.
The exact grant comparison is a store answer. This branch makes no
publication observation and does not need a local result. -/
public theorem fixed_path {store : ReservedStore}
    (worker : Hydra.Web.Jobsets.Stores.worker (Hydra.Web.Jobsets.RemoteService.stores service) = some pool.observer)
    (statusOnly : Hydra.Web.Jobsets.NativeWorker.Pool.store pool = .inl store)
    (fixed : (Hydra.Web.Jobsets.NativeWorker.Pool.config pool).dynamicScope = none)
    (read : Hydra.Web.Jobsets.RemoteService.readUnreserved service observed intent key s = .ok build t) :
    build.publication = none ∧ (build.outputPath = none → build.worker = none) ∧
    ∀ path, build.outputPath = some path →
      build.status = .succeeded ∧ build.worker = some (Hydra.Web.Jobsets.NativeWorker.Pool.config pool).name ∧
      ∃ profile ∈ (Hydra.Web.Jobsets.NativeWorker.Pool.config pool).profiles, ∃ evidence assignment descriptor u v,
        WorkEvidence.decode intent s = .ok evidence u ∧
        store.authority key u = .ok (.terminal assignment .succeeded) v ∧
        store.lookupGrantReceipt key 0 ⟨0, none, descriptor⟩ v =
          .ok (some (.recorded (.granted assignment))) t ∧
        LaunchDescriptor.encode (Profile.expected profile (Hydra.Web.Jobsets.NativeWorker.Pool.tools pool)) = .ok descriptor ∧
        build.selection = ⟨intent.origin.name, intent.origin.selection⟩ ∧
        build.derivationPath = evidence.derivationPath ∧ profile.derivationPath = build.derivationPath ∧
        profile.outputName = build.selection.output ∧ profile.outputPath = path ∧
        OutputPath.agrees evidence.outputs build.selection.output path = true := by
  unfold Hydra.Web.Jobsets.RemoteService.readUnreserved at read
  obtain ⟨evidence, u, decoded, h⟩ := EIO.bind_ok read
  simp only [worker] at h
  obtain ⟨⟨status, realized, pub⟩, v, hp, hb⟩ := EIO.bind_ok h
  obtain ⟨_, _, h1, h2⟩ := EIO.bind_ok hb
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok h1
  dsimp only at h2
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok h2
  change pool.observePublication _ _ _ _ = _ at hp
  unfold Pool.observePublication at hp
  obtain ⟨⟨reply,member⟩,_,hp,done⟩ := EIO.bind_ok hp
  obtain ⟨hEq1, rfl⟩ := EIO.pure_ok done
  cases hEq1
  unfold Pool.inspect at hp
  simp only [statusOnly] at hp
  obtain ⟨⟨history, result⟩, w, observedAt, done⟩ := EIO.bind_ok hp
  obtain ⟨hEq2, rfl⟩ := EIO.pure_ok done
  cases hEq2
  cases result with
  | none => exact ⟨rfl, fun _ => rfl, fun _ impossible => by cases impossible⟩
  | some r =>
    cases r
    refine ⟨rfl, fun impossible => (by cases impossible), ?_⟩
    intro path returned
    cases returned
    obtain ⟨ofw⟩ := observed_fixed statusOnly fixed observedAt
    exact ⟨by rw [ofw.statusEq]; rfl, ofw.labelEq, ofw.profile, ofw.mem, evidence, ofw.assignment,
      ofw.descriptor, u, ofw.u, decoded, ofw.auth, ofw.receipt, ofw.encoded, rfl, rfl,
      ofw.drv, ofw.named, ofw.out, ofw.agrees⟩

/-- Historical reads are independent of the worker client. This comparison
keeps the opened stores, publication observer, policy and tools fixed. -/
public theorem observer_independent_of_client {other : Pool}
    (store : Hydra.Web.Jobsets.NativeWorker.Pool.store pool = Hydra.Web.Jobsets.NativeWorker.Pool.store other)
    (policy : Hydra.Web.Jobsets.NativeWorker.Pool.config pool = Hydra.Web.Jobsets.NativeWorker.Pool.config other)
    (tools : Hydra.Web.Jobsets.NativeWorker.Pool.tools pool = Hydra.Web.Jobsets.NativeWorker.Pool.tools other)
    (destination : Hydra.Web.Jobsets.NativeWorker.Pool.publication pool = Hydra.Web.Jobsets.NativeWorker.Pool.publication other) :
    pool.observer = other.observer := by
  cases pool
  cases other
  cases store
  cases policy
  cases tools
  cases destination
  rfl

private theorem recheck {store pub result u}
    (evidenced : Hydra.Web.Jobsets.NativeWorker.Pool.store pool = .inr store)
    (installed : Hydra.Web.Jobsets.NativeWorker.Pool.publication pool = some pub)
    (done : Hydra.Web.Jobsets.NativeWorker.Pool.completed pool store key job output s = .ok (.terminal .succeeded, some result) u) :
    let checked := (NativePublication.observe (Hydra.Web.Jobsets.NativeWorker.Publication.journal pub)
      (Hydra.Web.Jobsets.NativeWorker.Publication.destination pub) result).toBaseIO u
    let path := checked.val.toOption.bind fun live =>
      live.map fun _ => result.receipt.result.path
    let message := match checked.val with
      | .ok (some _) => none
      | .ok none => some "Current retention is unconfirmed"
      | .error _ => some "Current retention verification failed"
    pool.observePublication key job output s = .ok (.terminal .succeeded,
      some ⟨result.receipt.result.path, some (Hydra.Web.Jobsets.NativeWorker.Pool.config pool).name⟩,
      some (⟨(Hydra.Web.Jobsets.NativeWorker.Publication.destination pub).name, path.isSome, message⟩, path)) checked.state := by
  unfold Pool.observePublication Pool.inspect
  simp only [evidenced, installed, bind_assoc]
  rw [EIO.bind_of_ok _ done]
  dsimp only
  simp only [bind_assoc]
  let action := NativePublication.observe (Hydra.Web.Jobsets.NativeWorker.Publication.journal pub) (Hydra.Web.Jobsets.NativeWorker.Publication.destination pub) result
  let root := fun observed : Option (Current (Hydra.Web.Jobsets.NativeWorker.Publication.destination pub) result) =>
    observed.map fun checked => (⟨Hydra.Web.Jobsets.NativeWorker.Publication.destination pub, result, checked⟩ : NativePublication.Member)
  cases hx : action u with
  | error err v =>
    have hCur : (liftM (action >>= fun observed => pure (root observed)).toBaseIO :
        IO (Except IO.Error (Option NativePublication.Member))) u = .ok (.error err) v := by
      rw [EIO.lift_BaseIO_eq, EIO.toBaseIO_eq, EIO.bind_of_error _ hx]
    erw [EIO.bind_of_ok _ hCur]
    rw [EIO.toBaseIO_eq_error.mpr hx]
    exact (EIO.bind_of_ok _ (EIO.pure_eq _ v)).trans (EIO.pure_eq _ v)
  | ok answer v =>
    have hCur : (liftM (action >>= fun observed => pure (root observed)).toBaseIO :
        IO (Except IO.Error (Option NativePublication.Member))) u = .ok (.ok (root answer)) v := by
      rw [EIO.lift_BaseIO_eq, EIO.toBaseIO_eq, EIO.bind_of_ok _ hx, EIO.pure_eq]
    erw [EIO.bind_of_ok _ hCur]
    rw [EIO.toBaseIO_eq_ok.mpr hx]
    cases answer with
    | none => exact (EIO.bind_of_ok _ (EIO.pure_eq _ v)).trans (EIO.pure_eq _ v)
    | some live => exact (EIO.bind_of_ok _ (EIO.pure_eq _ v)).trans (EIO.pure_eq _ v)

/-- After a checked terminal receipt, the direct gateway preserves historical
success and the worker name even if the receiving check fails. Only a live
capture exposes the path. Neither the local cache nor the worker receipt
supplies a fallback path. -/
public theorem receiving_display {store pub result evidence u v}
    (worker : Hydra.Web.Jobsets.Stores.worker (Hydra.Web.Jobsets.RemoteService.stores service) = some pool.observer)
    (evidenced : Hydra.Web.Jobsets.NativeWorker.Pool.store pool = .inr store)
    (installed : Hydra.Web.Jobsets.NativeWorker.Pool.publication pool = some pub)
    (decoded : WorkEvidence.decode intent s = .ok evidence u)
    (done : Hydra.Web.Jobsets.NativeWorker.Pool.completed pool store key ⟨evidence.derivationPath, evidence.outputs⟩
      intent.origin.selection u = .ok (.terminal .succeeded, some result) v)
    (observed : Option Hydra.Web.Jobsets.RunObservation) :
    let journal := Hydra.Web.Jobsets.NativeWorker.Publication.journal pub
    let destination := Hydra.Web.Jobsets.NativeWorker.Publication.destination pub
    let checked := (NativePublication.observe journal destination result).toBaseIO v
    ∃ build, Hydra.Web.Jobsets.RemoteService.readUnreserved service observed intent key s = .ok build checked.state ∧
      build.status = .succeeded ∧ build.worker = some (Hydra.Web.Jobsets.NativeWorker.Pool.config pool).name ∧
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
  dsimp only [Hydra.Web.Jobsets.RemoteService.readUnreserved]
  rw [EIO.bind_of_ok _ decoded]
  simp only [worker]
  erw [EIO.bind_of_ok _ check]
  dsimp only
  rw [EIO.bind_of_ok _ (EIO.pure_eq _ _)]
  refine ⟨_, EIO.pure_eq _ _, rfl, rfl, ?_⟩
  dsimp only [checked, journal, destination]
  cases h : NativePublication.observe (Hydra.Web.Jobsets.NativeWorker.Publication.journal pub) (Hydra.Web.Jobsets.NativeWorker.Publication.destination pub) result v with
  | error => rw [EIO.toBaseIO_eq_error.mpr h]; exact ⟨rfl, rfl⟩
  | ok answer =>
    rw [EIO.toBaseIO_eq_ok.mpr h]
    cases answer with
    | none => exact ⟨rfl, rfl⟩
    | some live =>
      obtain ⟨cw⟩ := completed done
      exact ⟨rfl, rfl, observe_exact h, live.exactRoot, read_observe_lineage cw.read h⟩

/-- The same successful terminal receipt, checked against a journal for
a different ledger in this domain, yields a verification failure. Even
a matching cached path cannot make the gateway advertise the artifact. -/
public theorem changed_identity_hides_path {store pub result evidence u v lineage other}
    (worker : Hydra.Web.Jobsets.Stores.worker (Hydra.Web.Jobsets.RemoteService.stores service) = some pool.observer)
    (evidenced : Hydra.Web.Jobsets.NativeWorker.Pool.store pool = .inr store)
    (installed : Hydra.Web.Jobsets.NativeWorker.Pool.publication pool = some pub)
    (decoded : WorkEvidence.decode intent s = .ok evidence u)
    (done : Hydra.Web.Jobsets.NativeWorker.Pool.completed pool store key ⟨evidence.derivationPath, evidence.outputs⟩
      intent.origin.selection u = .ok (.terminal .succeeded, some result) v)
    (pinned : store.lineage = some lineage)
    (named : (Hydra.Web.Jobsets.NativeWorker.Publication.journal pub).names lineage.domain other)
    (changed : lineage.identity ≠ other)
    (observed : Option Hydra.Web.Jobsets.RunObservation) :
    ∃ build error w,
      NativePublication.observe (Hydra.Web.Jobsets.NativeWorker.Publication.journal pub) (Hydra.Web.Jobsets.NativeWorker.Publication.destination pub) result v =
        .error error w ∧
      Hydra.Web.Jobsets.RemoteService.readUnreserved service observed intent key s = .ok build w ∧
      build.status = .succeeded ∧ build.worker = some (Hydra.Web.Jobsets.NativeWorker.Pool.config pool).name ∧
      build.outputPath = none ∧ build.publication = some ⟨(Hydra.Web.Jobsets.NativeWorker.Publication.destination pub).name,
        false, some "Current retention verification failed"⟩ := by
  obtain ⟨cw⟩ := completed done
  obtain ⟨error, w, failed⟩ := changed_identity (destination := Hydra.Web.Jobsets.NativeWorker.Publication.destination pub)
    cw.read pinned named changed
  have display := receiving_display worker evidenced installed decoded done observed
  dsimp +zetaHave only at display
  rw [EIO.toBaseIO_eq_error.mpr failed] at display
  obtain ⟨build, read, status, label, absent, message⟩ := display
  exact ⟨build, error, w, failed, read, status, label, absent, message⟩

end Hydra.Web.Jobsets.NativeAttribution
