import Batteries.Tactic.OpenPrivate
import HydraWebLaws.Jobsets.NativeAttribution
import HydraDeliveryLaws.NativePublication
import HydraRegistryRealizationApi.RealizationRegistration
import HydraWeb.Jobsets.Remote
import HydraFoundation.EST

/-! Trace an advertised native path through the actual worker and
publication reads. This establishes one current observation. It does
not establish which intent belongs to a browser command or how long
the receiver keeps the artifact. -/

namespace Hydra.Web.Jobsets.NativeAttribution

open Hydra.Agent Hydra.Completion Hydra.Controller NativeWorker Hydra.Evaluator
open NativePublication
local notation "Token" => ST.Internal.Void IO.RealWorld
open private Pool.store Pool.publication Pool.completed Publication.destination Publication.journal
  in NativeWorker.Pool.inspect
open private Pool.config Pool.tools Pool.placement Config.expected from HydraWeb.Jobsets.NativeWorker

variable {pool : Pool} {key : Key} {job : Iets.Job} {output : String} {s t : Token}
  {status : Observation} {realized : Option Realized} {info : Hydra.Jobset.Publication} {path : String}

private theorem lifted {α : Type} {action : IO α} {x : α}
    (ok : (liftM action.toBaseIO : IO (Except IO.Error α)) s = .ok (.ok x) t) :
    action s = .ok x t := by
  change EST.Out.ok (action.toBaseIO s).val (action.toBaseIO s).state = _ at ok
  unfold EIO.toBaseIO at ok
  cases h : action s <;> rw [h] at ok <;> cases ok
  rfl

/-- Either a displayed path or a retained family member identifies the
same completed winner, journal observation and exact live handle. -/
theorem inspected_member {reply : NativeWorker.Reply} {member : Option NativePublication.Member}
    (h : pool.inspect key job output s = .ok (reply, member) t)
    (positive : member.isSome = true ∨ ∃ info path, reply.2.2 = some (info, some path)) :
    ∃ store publication result u current,
      Pool.store pool = .inr store ∧ Pool.publication pool = some publication ∧
      Pool.completed pool store key job output s = .ok (.terminal .succeeded, some result) u ∧
      NativePublication.observe (Publication.journal publication) (Publication.destination publication)
        result u = .ok (some current) t ∧
      member = some ⟨Publication.destination publication, result, current⟩ ∧
      reply = (.terminal .succeeded,
        some ⟨result.receipt.result.path, some (Pool.config pool).name⟩,
        some (⟨(Publication.destination publication).name, true, none⟩, some result.receipt.result.path)) := by
  unfold Pool.inspect at h
  cases hs : Pool.store pool <;> cases hp : Pool.publication pool <;> simp only [hs, hp] at h
  all_goals try
    obtain ⟨⟨_,_⟩,_,_,h⟩ := Hydra.EST.bind_ok.mp h
    cases h; simp at positive
  · obtain ⟨⟨history,completed⟩,u,hc,h⟩ := Hydra.EST.bind_ok.mp h
    dsimp only at h
    split at h
    · obtain ⟨current,v,hcur,h⟩ := Hydra.EST.bind_ok.mp h
      cases current with
      | error => cases h; simp [Except.toOption] at positive
      | ok root =>
        cases root with
        | none => cases h; simp [Except.toOption] at positive
        | some displayed =>
          cases h
          have obs := lifted hcur
          cases completed with
          | none => cases obs
          | some result =>
            obtain ⟨checked,w,hobs,hr⟩ := Hydra.EST.bind_ok.mp obs
            cases checked with
            | none => cases hr
            | some checked =>
              cases hr
              exact ⟨_, _, result, u, checked, rfl, rfl, hc, hobs, rfl, rfl⟩
    · cases h; simp at positive

private theorem completed {store : ReservedEvidenceStore UInt64 UInt64 String ByteArray} {result : Completed}
    (h : Pool.completed pool store key job output s = .ok (status, some result) t) :
    ∃ expected place,
      Config.expected (Pool.config pool) (Pool.tools pool) job output = .ok expected ∧
      Pool.placement pool expected = .ok place ∧
      readCompleted store (place.firstCall key) s = .ok (status, some result) t := by
  unfold Pool.completed at h
  cases e : Config.expected (Pool.config pool) (Pool.tools pool) job output with
  | error =>
    rw [e] at h
    obtain ⟨_,_,_,h⟩ := Hydra.EST.bind_ok.mp h
    cases h
  | ok expected =>
    rw [e] at h
    obtain ⟨p,_,hp,h⟩ := Hydra.EST.bind_ok.mp h
    cases he : Pool.placement pool expected <;> rw [he] at hp <;> cases hp
    exact ⟨expected, p, rfl, he, h⟩

open private Hydra.Web.Jobsets.RemoteService Hydra.Web.Jobsets.RunObservation
  Hydra.Web.Jobsets.RemoteService.readUnreserved Hydra.Web.Jobsets.RemoteService.stores
  Hydra.Web.Jobsets.Stores.worker from HydraWeb.Jobsets.Remote
open RealizationHandoff (SelectedIntent)
open Hydra.Jobset (Build)
variable {service : Hydra.Web.Jobsets.RemoteService} {observed : Option Hydra.Web.Jobsets.RunObservation}
  {intent : SelectedIntent} {build : Build}
private theorem native
    (worker : Hydra.Web.Jobsets.Stores.worker (Hydra.Web.Jobsets.RemoteService.stores service) = some pool.observer)
    (read : Hydra.Web.Jobsets.RemoteService.readUnreserved service observed intent key s = .ok build t)
    (publication : build.publication = some info) (advertised : build.outputPath = some path) :
    ∃ evidence u history realized,
      WorkEvidence.decode intent s = .ok evidence u ∧
      pool.observePublication key ⟨evidence.derivationPath, evidence.outputs⟩ intent.origin.selection u =
        .ok (history, realized, some (info, some path)) t ∧
      build.selection = ⟨intent.origin.name, intent.origin.selection⟩ ∧
      build.derivationPath = evidence.derivationPath ∧
      build.worker = realized.bind (·.worker) ∧
      (history = .terminal .succeeded → build.status = .succeeded) := by
  unfold Hydra.Web.Jobsets.RemoteService.readUnreserved at read
  obtain ⟨evidence,u,hd,h⟩ := Hydra.EST.bind_ok.mp read
  simp only [worker] at h
  obtain ⟨⟨status, realized, pub⟩,v,hp,hb⟩ := Hydra.EST.bind_ok.mp h
  cases hb
  cases pub with
  | none => cases publication
  | some pair =>
    rcases pair with ⟨_,_⟩
    cases publication
    cases advertised
    exact ⟨evidence,u,status,realized,hd,hp,rfl,rfl,rfl,by rintro rfl; rfl⟩

variable {scope : DynamicScope}

private theorem selected {expected : LaunchDescriptor.Expected}
    {place : LiveAdmission.Placement UInt64 UInt64 String}
    (dynamic : (Pool.config pool).dynamicScope = some scope)
    (chosen : Config.expected (Pool.config pool) (Pool.tools pool) job output = .ok expected)
    (offered : Pool.placement pool expected = .ok place) :
    expected.derivationPath = job.drvPath ∧ expected.outputName = output ∧
    expected.profile = scope.key ∧ expected.storeDir = some (Pool.tools pool).storeDir.toString ∧
    expected.originStore = some scope.originStore ∧ expected.targetStore = some scope.targetStore ∧
    (∃ request : DerivationEvidence.Request (Pool.tools pool).storeDir job output,
      expected.outputPath = request.reportedPath) ∧
    LaunchDescriptor.encode expected = .ok place.descriptor ∧
    place.claimant = 0 ∧ place.operation = 0 := by
  unfold Config.expected at chosen
  simp only [dynamic] at chosen
  cases he : DerivationEvidence.request (Pool.tools pool).storeDir job output <;>
    rw [he] at chosen <;> cases chosen
  rename_i request
  unfold Pool.placement at offered
  generalize eq : LaunchDescriptor.encode _ = encoded at offered
  cases encoded <;> cases offered
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨request, rfl⟩, rfl, rfl, rfl⟩

/-- Invert the internal native read for the supplied intent and key. The
protected inventory must still associate them. The receipt comparison
uses a round trip only for the descriptor encoded on this call. -/
theorem published
    (worker : Hydra.Web.Jobsets.Stores.worker (Hydra.Web.Jobsets.RemoteService.stores service) = some pool.observer)
    (dynamic : (Pool.config pool).dynamicScope = some scope)
    (read : Hydra.Web.Jobsets.RemoteService.readUnreserved service observed intent key s = .ok build t)
    (publication : build.publication = some info) (advertised : build.outputPath = some path) :
    ∃ evidence store pub result current assignment bytes expected u v w z,
      WorkEvidence.decode intent s = .ok evidence u ∧
      Pool.store pool = .inr store ∧
      Pool.publication pool = some pub ∧
      store.authority key u = .ok (.terminal assignment .succeeded) v ∧
      store.read key v = .ok (.terminal (.succeeded bytes)) w ∧
      store.lookupGrantReceipt key 0 ⟨0, none, result.handle.dispatch.descriptor⟩ w =
        .ok (some (.recorded (.granted assignment))) z ∧
      NativePublication.observe (Publication.journal pub) (Publication.destination pub) result z =
        .ok (some current) t ∧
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
        Outputs.agrees evidence.outputs intent.origin.selection path = true) := by
  obtain ⟨evidence,u,history,realized,hd,hp,sel,drv,label,status⟩ :=
    native worker read publication advertised
  unfold Pool.observePublication at hp
  obtain ⟨⟨_, member⟩, _, inspected, done⟩ := Hydra.EST.bind_ok.mp hp
  cases done
  obtain ⟨store,pub,result,z,current,hs,hpub,hc,ho,_,display⟩ :=
    inspected_member inspected (.inr ⟨_, _, rfl⟩)
  obtain ⟨rfl, hr, hi, pathEq⟩ : history = _ ∧ realized = _ ∧ info = _ ∧ path = _ :=
    by simpa only [Prod.mk.injEq, Option.some.injEq] using display
  obtain ⟨expected,place,chosen,offered,success⟩ := completed hc
  obtain ⟨drvEq,nameEq,profile,dir,origin,target,⟨request,outputEq⟩,encoded,claimant,operation⟩ :=
    selected dynamic chosen offered
  obtain ⟨_,assignment,bytes,v,w,authority,readBytes,lookup,handle,receipt⟩ := readCompleted_exact success
  refine ⟨evidence,store,pub,result,current,assignment,bytes,expected,u,v,w,z,hd,hs,hpub,authority,
    readBytes,?_,ho,current.exactRoot,?_,receipt,sel,status rfl,?_,drv,hi,pathEq,?_,
    drvEq,nameEq,profile,dir,origin,target,?_,?_⟩
  · rw [handle]
    simpa only [LiveAdmission.Placement.firstCall, claimant, operation] using lookup
  · rw [handle]; simp only [LiveAdmission.Placement.firstCall, claimant, operation]
  · rw [label,hr]; rfl
  · rw [handle]; exact encoded
  · rw [outputEq]; exact request.unique
  · intro decoded
    obtain ⟨a,b,c⟩ := result.receipt.known_output decoded
    refine ⟨a.trans (drvEq.trans drv.symm), b.trans nameEq, (request.agrees_iff path).mpr ?_⟩
    intro literal member
    exact (c literal (outputEq.trans member)).symm.trans pathEq.symm

/-- Link the current root to an attributed sample when this terminal read
is reflected in its protected history. Equality of keys or paths alone
does not identify the terminal bytes. -/
theorem Seen.matches_read {a : JobsetRunRegistry.Allocation} {cut : Cut} {x : Sample}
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

open private winningGrant Config.profileFor Profile.expected from HydraWeb.Jobsets.NativeWorker

private theorem matched_profile {expected : LaunchDescriptor.Expected}
    (fixed : (Pool.config pool).dynamicScope = none)
    (chosen : Config.expected (Pool.config pool) (Pool.tools pool) job output = .ok expected) :
    ∃ profile ∈ (Pool.config pool).profiles, Profile.expected profile (Pool.tools pool) = expected ∧
      profile.derivationPath = job.drvPath ∧ profile.outputName = output ∧
      OutputPath.agrees job.outputs output profile.outputPath = true := by
  unfold Config.expected at chosen
  simp only [fixed] at chosen
  unfold Config.profileFor at chosen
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
  obtain ⟨r, u, lookup, read⟩ := Hydra.EST.bind_ok.mp read
  cases r with
  | granted g =>
    obtain ⟨a, receipt, h⟩ := (WorkerDispatch.recover_iff _ _ _).mp lookup
    dsimp only at read
    split at read
    · rename_i eq
      rw [h] at eq
      cases read
      exact eq ▸ receipt
    · cases read
  | _ => cases read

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
  unfold Pool.observe at answer
  simp only [statusOnly] at answer
  obtain ⟨authority, u, read, answer⟩ := Hydra.EST.bind_ok.mp answer
  split at answer
  · cases chosen : Config.expected (Pool.config pool) (Pool.tools pool) job output with
    | error => rw [chosen] at answer; cases answer
    | ok expected =>
      rw [chosen] at answer
      obtain ⟨place, v, created, answer⟩ := Hydra.EST.bind_ok.mp answer
      cases hp : Pool.placement pool expected <;> rw [hp] at created <;> cases created
      obtain ⟨result, w, checked, answer⟩ := Hydra.EST.bind_ok.mp answer
      cases result with
      | none => cases answer
      | some g =>
        have receipt := winner checked
        obtain ⟨profile, member, rfl, drv, named, agrees⟩ := matched_profile fixed chosen
        cases answer
        unfold Pool.placement at hp
        generalize encoded : LaunchDescriptor.encode _ = code at hp
        cases code <;> cases hp
        exact ⟨rfl, rfl, profile, member, _, _, _, read, receipt, encoded, drv, named, rfl, agrees⟩
  · cases answer

/-- Fixed profiles report the path selected by a historical assignment.
The exact grant comparison is a store answer. This branch makes no
publication observation and does not need a local result. -/
theorem fixed_path {store : ReservedStore}
    (worker : Hydra.Web.Jobsets.Stores.worker (Hydra.Web.Jobsets.RemoteService.stores service) = some pool.observer)
    (statusOnly : Pool.store pool = .inl store)
    (fixed : (Pool.config pool).dynamicScope = none)
    (read : Hydra.Web.Jobsets.RemoteService.readUnreserved service observed intent key s = .ok build t) :
    build.publication = none ∧ (build.outputPath = none → build.worker = none) ∧
    ∀ path, build.outputPath = some path →
      build.status = .succeeded ∧ build.worker = some (Pool.config pool).name ∧
      ∃ profile ∈ (Pool.config pool).profiles, ∃ evidence assignment descriptor u v,
        WorkEvidence.decode intent s = .ok evidence u ∧
        store.authority key u = .ok (.terminal assignment .succeeded) v ∧
        store.lookupGrantReceipt key 0 ⟨0, none, descriptor⟩ v =
          .ok (some (.recorded (.granted assignment))) t ∧
        LaunchDescriptor.encode (Profile.expected profile (Pool.tools pool)) = .ok descriptor ∧
        build.selection = ⟨intent.origin.name, intent.origin.selection⟩ ∧
        build.derivationPath = evidence.derivationPath ∧ profile.derivationPath = build.derivationPath ∧
        profile.outputName = build.selection.output ∧ profile.outputPath = path ∧
        OutputPath.agrees evidence.outputs build.selection.output path = true := by
  unfold Hydra.Web.Jobsets.RemoteService.readUnreserved at read
  obtain ⟨evidence, u, decoded, h⟩ := Hydra.EST.bind_ok.mp read
  simp only [worker] at h
  obtain ⟨⟨status, realized, pub⟩, v, hp, hb⟩ := Hydra.EST.bind_ok.mp h
  cases hb
  change pool.observePublication _ _ _ _ = _ at hp
  unfold Pool.observePublication at hp
  obtain ⟨⟨reply,member⟩,_,hp,done⟩ := Hydra.EST.bind_ok.mp hp
  cases done
  unfold Pool.inspect at hp
  simp only [statusOnly] at hp
  obtain ⟨⟨history, result⟩, w, observedAt, done⟩ := Hydra.EST.bind_ok.mp hp
  cases done
  cases result with
  | none => exact ⟨rfl, fun _ => rfl, fun _ impossible => by cases impossible⟩
  | some r =>
    cases r
    refine ⟨rfl, fun impossible => (by cases impossible), ?_⟩
    intro path returned
    cases returned
    obtain ⟨rfl, rfl, profile, mem, assignment, descriptor, z, auth, receipt, encoded, drv, named, out, agrees⟩ :=
      observed_fixed statusOnly fixed observedAt
    exact ⟨rfl, rfl, profile, mem, evidence, assignment, descriptor, u, z, decoded, auth, receipt,
      encoded, rfl, rfl, drv, named, out, agrees⟩

/-- Historical reads are independent of the worker client. This comparison
keeps the opened stores, publication observer, policy and tools fixed. -/
theorem observer_independent_of_client {other : Pool}
    (store : Pool.store pool = Pool.store other)
    (policy : Pool.config pool = Pool.config other)
    (tools : Pool.tools pool = Pool.tools other)
    (destination : Pool.publication pool = Pool.publication other) :
    pool.observer = other.observer := by
  cases pool
  cases other
  cases store
  cases policy
  cases tools
  cases destination
  rfl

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
  simp only [evidenced, installed]
  erw [Hydra.EST.bind_apply]
  erw [Hydra.EST.bind_of_ok _ done]
  dsimp only
  let action := NativePublication.observe (Publication.journal pub) (Publication.destination pub) result
  let root := fun observed : Option (Current (Publication.destination pub) result) =>
    observed.map fun checked => (⟨Publication.destination pub, result, checked⟩ : NativePublication.Member)
  let current : IO (Option NativePublication.Member) := do return root (← action)
  have run : (liftM current.toBaseIO : IO _) u = .ok (current.toBaseIO u).val (current.toBaseIO u).state := rfl
  erw [Hydra.EST.bind_of_ok _ run]
  have eq : current u = match action u with
      | .ok answer v => .ok (root answer) v
      | .error err v => .error err v := by
    unfold current
    erw [Hydra.EST.bind_apply]
    cases action u <;> rfl
  unfold EIO.toBaseIO
  simp only [eq, action]
  cases NativePublication.observe (Publication.journal pub) (Publication.destination pub) result u with
  | error => rfl
  | ok answer =>
    cases answer with
    | none => rfl
    | some live => rfl

/-- After a checked terminal receipt, the direct gateway preserves historical
success and the worker name even if the receiving check fails. Only a live
capture exposes the path. Neither the local cache nor the worker receipt
supplies a fallback path. -/
theorem receiving_display {store pub result evidence u v}
    (worker : Hydra.Web.Jobsets.Stores.worker (Hydra.Web.Jobsets.RemoteService.stores service) = some pool.observer)
    (evidenced : Pool.store pool = .inr store)
    (installed : Pool.publication pool = some pub)
    (decoded : WorkEvidence.decode intent s = .ok evidence u)
    (done : Pool.completed pool store key ⟨evidence.derivationPath, evidence.outputs⟩
      intent.origin.selection u = .ok (.terminal .succeeded, some result) v)
    (observed : Option Hydra.Web.Jobsets.RunObservation) :
    let journal := Publication.journal pub
    let destination := Publication.destination pub
    let checked := (NativePublication.observe journal destination result).toBaseIO v
    ∃ build, Hydra.Web.Jobsets.RemoteService.readUnreserved service observed intent key s = .ok build checked.state ∧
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
  dsimp only [Hydra.Web.Jobsets.RemoteService.readUnreserved]
  erw [Hydra.EST.bind_of_ok _ decoded]
  simp only [worker]
  erw [Hydra.EST.bind_of_ok _ check]
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  dsimp only [checked, EIO.toBaseIO, journal, destination]
  cases h : NativePublication.observe (Publication.journal pub) (Publication.destination pub) result v with
  | error => exact ⟨rfl, rfl⟩
  | ok answer =>
    cases answer with
    | none => exact ⟨rfl, rfl⟩
    | some live =>
      obtain ⟨_, _, _, _, terminal⟩ := completed done
      exact ⟨rfl, rfl, observe_exact h, live.exactRoot, read_observe_lineage terminal h⟩

/-- The same successful terminal receipt, checked against a journal for
a different ledger in this domain, yields a verification failure. Even
a matching cached path cannot make the gateway advertise the artifact. -/
theorem changed_identity_hides_path {store pub result evidence u v lineage other}
    (worker : Hydra.Web.Jobsets.Stores.worker (Hydra.Web.Jobsets.RemoteService.stores service) = some pool.observer)
    (evidenced : Pool.store pool = .inr store)
    (installed : Pool.publication pool = some pub)
    (decoded : WorkEvidence.decode intent s = .ok evidence u)
    (done : Pool.completed pool store key ⟨evidence.derivationPath, evidence.outputs⟩
      intent.origin.selection u = .ok (.terminal .succeeded, some result) v)
    (pinned : store.lineage = some lineage)
    (named : (Publication.journal pub).names lineage.domain other)
    (changed : lineage.identity ≠ other)
    (observed : Option Hydra.Web.Jobsets.RunObservation) :
    ∃ build error w,
      NativePublication.observe (Publication.journal pub) (Publication.destination pub) result v =
        .error error w ∧
      Hydra.Web.Jobsets.RemoteService.readUnreserved service observed intent key s = .ok build w ∧
      build.status = .succeeded ∧ build.worker = some (Pool.config pool).name ∧
      build.outputPath = none ∧ build.publication = some ⟨(Publication.destination pub).name,
        false, some "Current retention verification failed"⟩ := by
  obtain ⟨_, _, _, _, terminal⟩ := completed done
  obtain ⟨error, w, failed⟩ := changed_identity (destination := Publication.destination pub)
    terminal pinned named changed
  have display := receiving_display worker evidenced installed decoded done observed
  simp only [EIO.toBaseIO, failed] at display
  obtain ⟨build, read, status, label, absent, message⟩ := display
  exact ⟨build, error, w, failed, read, status, label, absent, message⟩

end Hydra.Web.Jobsets.NativeAttribution
