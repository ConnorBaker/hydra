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
  in NativeWorker.Pool.observePublication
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

private theorem display
    (h : pool.observePublication key job output s = .ok (status, realized, some (info, some path)) t) :
    status = .terminal .succeeded ∧
    ∃ store publication result u current,
      Pool.store pool = .inr store ∧ Pool.publication pool = some publication ∧
      Pool.completed pool store key job output s = .ok (.terminal .succeeded, some result) u ∧
      NativePublication.observe (Publication.journal publication) (Publication.destination publication)
        result u = .ok (some current) t ∧
      info = ⟨(Publication.destination publication).name, true, none⟩ ∧
      realized = some ⟨path, some (Pool.config pool).name⟩ ∧
      path = result.receipt.result.path := by
  unfold Pool.observePublication at h
  cases hs : Pool.store pool <;> cases hp : Pool.publication pool <;> simp only [hs, hp] at h
  all_goals try
    obtain ⟨⟨_,_⟩,_,_,h⟩ := Hydra.EST.bind_ok.mp h
    cases h
  · obtain ⟨⟨history,completed⟩,u,hc,h⟩ := Hydra.EST.bind_ok.mp h
    dsimp only at h
    split at h
    · obtain ⟨current,v,hcur,h⟩ := Hydra.EST.bind_ok.mp h
      cases current with
      | error => cases h
      | ok root =>
        cases root with
        | none => cases h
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
              simp only [Option.bind_some, checked.exactRoot] at hr
              cases hr
              exact ⟨rfl, _, _, result, u, checked, rfl, rfl, hc, hobs, rfl, rfl, rfl⟩
    · cases h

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
  obtain ⟨rfl,store,pub,result,z,current,hs,hpub,hc,ho,hi,hr,pathEq⟩ := display hp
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

end Hydra.Web.Jobsets.NativeAttribution
