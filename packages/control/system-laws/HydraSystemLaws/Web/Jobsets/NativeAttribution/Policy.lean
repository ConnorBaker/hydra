module

public import HydraAuthorityLaws.Execution.RequestResolution
public import HydraSystemLaws.Web.Jobsets.NativeAttribution.Caller
import all HydraAuthorityLaws.Execution.RequestResolution
import all HydraWeb.Jobsets.Remote
import all HydraWeb.Jobsets.NativeWorker
import all HydraSystemLaws.Web.Jobsets.NativeAttribution.Retained

/-! Interpret a published historical row under a policy allowing reuse.
The accepted request comes from the realization registry. The recipient's
current observation and the worker's terminal reference remain separate. -/


namespace Hydra.Web.Jobsets.NativeAttribution.Reuse

open Hydra.Controller Hydra.Completion Hydra.Agent Hydra.RequestResolution
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Hydra.Controller.RealizationInventory (Reflects Registered)
open Hydra.Jobset (Build)
open NativeWorker NativePublication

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
  obtain ⟨⟨key, fresh, checks⟩, _⟩ :=
    (Request.propose_eq_some_iff _ _ _ _ _).mp accepted
  obtain ⟨noInput, selected, _, _, _, decoded, _⟩ := checks
  refine ⟨key.symm, (Grpc.Completion.read_encode decoded).symm, selected, noInput, ?_⟩
  cases h : req.startNotBefore with
  | none => rfl
  | some cutoff =>
    obtain ⟨_, impossible, _⟩ := fresh.2 cutoff h
    cases impossible

/-- Apply the policy at a position supplied by `historical_publication`.
Inventory reflection identifies the registered request. Assume only that
exact descriptors used on this route round trip. The policy can propose
precisely the observed terminal reference for that key, without either
freshness bound. It does not establish when a worker started. -/
public theorem historical_proposal {service : RemoteService} {pool : Pool} {scope : DynamicScope}
    {observed : Option RunObservation} {all : Array (SelectedIntent × Key)}
    {receipt : DurableReceipt} {row prior : SelectedIntent × Key} {base calls}
    {build : Build} {info : Jobset.Publication} {path : String}
    (worker : Hydra.Web.Jobsets.Stores.worker (RemoteService.stores service) = some pool.observer)
    (dynamic : (Hydra.Web.Jobsets.NativeWorker.Pool.config pool).dynamicScope = some scope)
    (queried : ReadRow service observed all receipt row build)
    (registered : Registered base calls prior)
    (reflected : Reflects (ReportMaterialization.Runtime.history base calls) all)
    (origin : prior.1.origin = ⟨receipt.attempt, build.selection.name, build.selection.output⟩)
    (publication : build.publication = some info) (advertised : build.outputPath = some path)
    (codec : ∀ (expected : LaunchDescriptor.Expected) descriptor,
      expected.profile = scope.key → expected.storeDir = some (Hydra.Web.Jobsets.NativeWorker.Pool.tools pool).storeDir.toString →
      expected.originStore = some scope.originStore → expected.targetStore = some scope.targetStore →
      LaunchDescriptor.encode expected = .ok descriptor →
      LaunchDescriptor.decode descriptor = .ok (.exact expected)) :
    row = prior ∧ ∃ store pub result live bytes s t u v,
      Hydra.Web.Jobsets.NativeWorker.Pool.store pool = .inr store ∧ Hydra.Web.Jobsets.NativeWorker.Pool.publication pool = some pub ∧
      store.read prior.2 s = .ok (.terminal (.succeeded bytes)) t ∧
      NativePublication.observe (Hydra.Web.Jobsets.NativeWorker.Publication.journal pub) (Hydra.Web.Jobsets.NativeWorker.Publication.destination pub) result u =
        .ok (some live) v ∧
      live.captured (Hydra.Web.Jobsets.NativeWorker.Publication.journal pub) u v ∧
      result.handle.key = prior.2 ∧ result.receipt.encode = bytes ∧
      result.receipt.result.path = path ∧
      live.retained.observation.roots = #[result.receipt.result.artifact] ∧
      ∀ input key selected reference inputCut startCut,
        let request : Request Unit SelectedIntent Nat := ⟨key, (), selected, inputCut, startCut⟩
        let seen : Evidence := ⟨prior.1, result, Hydra.Web.Jobsets.NativeWorker.Publication.destination pub, live⟩
        request.propose (policy scope (Hydra.Web.Jobsets.NativeWorker.Pool.tools pool).storeDir.toString (Hydra.Web.Jobsets.NativeWorker.Publication.destination pub))
            (seen.attempt input) (.success reference) = some (.succeeded reference) ↔
          key = prior.2 ∧ selected = prior.1 ∧ reference = bytes ∧ inputCut = none ∧ startCut = none := by
  have same := prior_eq queried registered reflected origin
  subst row
  obtain ⟨a, b, read⟩ := queried.called advertised
  obtain ⟨evidence, store, pub, result, live, assignment, bytes, expected, _, s, t, u,
    decoded, owner, configured, _, terminal, _, captured, roots, handle, valid, _, _, _, drv, _,
    pathEq, encoded, _, _, profile, dir, source, target, _, agrees⟩ :=
      published worker dynamic read publication advertised
  have descriptor := codec _ _ profile dir source target encoded
  obtain ⟨sameDrv, output, agreesPath⟩ := agrees descriptor
  have keyEq : result.handle.key = prior.2 := congrArg (·.key) handle
  have canonical := Grpc.Completion.read_encode valid
  refine ⟨rfl, store, pub, result, live, bytes, s, t, u, b, owner, configured, terminal,
    captured, observe_exact captured, keyEq, canonical, pathEq.symm, roots, ?_⟩
  intro input key selected reference inputCut startCut request seen
  constructor
  · intro ok
    obtain ⟨key', ref, intent, cut, start⟩ := necessary ok
    exact ⟨key'.trans keyEq, intent, ref.trans canonical, cut, start⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    apply (Request.propose_eq_some_iff _ _ _ _ _).mpr
    refine ⟨⟨keyEq, ⟨by simp [request], by simp [request]⟩, rfl, rfl, rfl, rfl, rfl,
      valid, rfl, roots, evidence, expected, a, _, decoded, descriptor, profile, dir,
      source, target, sameDrv.trans drv, output, ?_⟩, rfl⟩
    rw [pathEq] at agreesPath
    exact agreesPath

end Hydra.Web.Jobsets.NativeAttribution.Reuse
