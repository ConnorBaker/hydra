module

public import HydraQueueNix.Planning.WorkerLocality
public import HydraWorkerLaws.Protocol.NamedAuthority.Staging
import all HydraQueueNix.DurableQueue.RealizationEligibility
import all HydraNixExecution.LaunchScope.Preparation
import all HydraNixExecution.LaunchScope
import all Init.System.IO
import all Init.System.ST

/-! The worker measures and stages under the same provisioning. These
observations do not assert unchanged contents or a particular wire cost. -/

namespace Hydra.Controller.Planning.WorkerLocality

open Hydra.Agent Hydra.Agent.LaunchScope Hydra.Agent.LaunchScope.Preparation
open Hydra.Controller.DurableQueue.RealizationEligibility (same_selection)
open Hydra.Protocol.NamedAuthority (Staged)
local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Profiles" => Std.HashMap String ProvisionedScope

variable {offers : Capture} {policy : DurableQueue.RealizationEligibility.Policy}
    {x : Target offers policy} {nix : System.FilePath} {scopes : Profiles}
    {s t : Token} {bytes : Nat}

/-- A successful worker observation selects a provisioned profile using
the captured offer's work and estimates exactly its derivation. -/
@[expose] public def Target.Measured (x : Target offers policy) (nix : System.FilePath)
    (scopes : Profiles) (worker : ProvisionedScope) (bytes : Nat) (s t : Token) : Prop :=
  scopeFor scopes x.selection.work = some worker ∧ worker.supportsFootprint = true ∧
  (∃ launch : Launch worker.launch x.selection.expected,
    LaunchScope.resolve worker.launch x.selection.work = .ok ⟨x.selection.expected, launch⟩) ∧
  Store.DerivationFootprint.estimate nix (worker.cache.getD worker.launch.origin)
    worker.launch.target worker.launch.storeDir x.selection.expected.derivationPath s =
      .ok (some bytes) t

/-- Recover the exact operator route from the callback registered with
the footprint service. The selection and worker resolve the same work. -/
public theorem Target.measured
    (ok : footprint nix scopes x.grant.val.request.descriptor s = .ok (some bytes) t) :
    ∃ worker, x.Measured nix scopes worker bytes s t := by
  unfold footprint footprintSelection at ok
  rw [x.selection.decoded] at ok
  cases dynamic : scopeFor scopes x.selection.work with
  | none => simp [Except.toOption, dynamic] at ok; cases ok
  | some worker =>
    by_cases good : worker.supportsFootprint = true
    · cases found : LaunchScope.resolve worker.launch x.selection.work with
      | error e => simp [Except.toOption, dynamic, good, found, guard] at ok; cases ok
      | ok result =>
        obtain ⟨expected, launch⟩ := result
        obtain rfl := same_selection x.selection.decoded found
        simp [Except.toOption, dynamic, good, found, guard] at ok
        exact ⟨worker, dynamic, good, ⟨launch, found⟩, ok⟩
    · simp [Except.toOption, dynamic, good, guard] at ok; cases ok

variable {scope : Scope} {cache : Store.Nix.Client}

/-- For direct staging the measured target and the receiving origin use
one selector. Both agree with the route in the captured offer. -/
public theorem Target.Measured.direct
    (measured : x.Measured nix scopes ⟨scope, .direct cache⟩ bytes s t) :
    x.selection.scope.origin.store = scope.origin.store ∧
    x.selection.scope.target.store = scope.target.store ∧
    x.selection.scope.storeDir = scope.storeDir ∧
    scope.origin.store = scope.target.store ∧
    Store.DerivationFootprint.estimate nix cache scope.target scope.storeDir
      x.selection.expected.derivationPath s = .ok (some bytes) t := by
  obtain ⟨_, good, ⟨launch, _⟩, read⟩ := measured
  simp only [ProvisionedScope.supportsFootprint, directStores, Bool.and_eq_true, beq_iff_eq] at good
  obtain ⟨origin, target, directory, _⟩ := x.selection.launch.same_work launch
  exact ⟨origin, target, directory, good.2.1.1, read⟩

/-- A direct probe cannot report even zero for a profile whose destination
differs from the store where staging checks the inputs. -/
public theorem Target.split_stores
    (dynamic : scopeFor scopes x.selection.work = some ⟨scope, .direct cache⟩)
    (different : scope.origin.store ≠ scope.target.store) :
    footprint nix scopes x.grant.val.request.descriptor s ≠ .ok (some bytes) t := by
  intro ok
  obtain ⟨worker, measured⟩ := Target.measured (x := x) ok
  cases Option.some.inj (measured.1.symm.trans dynamic)
  exact different measured.direct.2.2.2.1

open Hydra.Agent.NamedAuthority (openNix)
open Hydra.Protocol.NamedAuthority (Delivered)
open Hydra.Store.DerivationReplica (stage_trace)

/-- If the measured offer became this dispatch and the same provisioned
worker configuration gives a fresh Start, the copy request used the measured cache
and derivation. Its destination and the measured target share a selector.
The instance claim and handoff still concern the exact assigned dispatch. -/
public theorem Target.Measured.staged_start
    {opened installed p q start finish : Token} {i : WorkerInstance}
    {route : NamedAuthority.Route} {call : NamedAuthority.Call}
    {resolveWork : String → IO ExecutionAuthority.NixSelection} {trust : Bool}
    {observer : Option (ExecutionAuthority.NixObserver UInt64 UInt64 String)}
    {worker configured : ExecutionAuthority.Worker UInt64 UInt64 String Store.Realization.Bundle}
    {h : Control.DispatchHandle} {assignment : Nat}
    (measured : x.Measured nix scopes ⟨scope, .direct cache⟩ bytes s t)
    (assigned : h = ⟨x.grant.val.key, ⟨x.grant.val.operation, x.grant.val.request.claimant,
      assignment, x.grant.val.request.descriptor⟩⟩)
    (created : openNix route call nix resolveWork trust (.bound i) observer opened = .ok worker installed)
    (checked : checkLaunches worker nix scopes
      (fun encoded => (·.1) <$> LaunchDescriptor.NamedCapacity.interpret encoded) p = .ok configured q)
    (started : configured.start h start = .ok .started finish) :
    scope.origin.store = scope.target.store ∧
    Store.DerivationFootprint.estimate nix cache scope.target scope.storeDir
      x.selection.expected.derivationPath s = .ok (some bytes) t ∧
    ∃ a b c u v, worker.Probed h start a b ∧
      Delivered call a b (route, .current h) (.current true) ∧
      Staged nix scope cache x.selection.work h b c ∧
      (∃ root table j k, Store.PublicationEvidence.advertiseAt nix cache
        (endpoints scope cache h).1.scope x.selection.expected.derivationPath b =
          .ok (root, table) j ∧
        cache.copyDerivationTo nix scope.origin x.selection.expected.derivationPath j = .ok () k) ∧
      worker.Rechecked h c u ∧
      Delivered call u v (route, .claimAt h i) (.claim .acquired) ∧
      configured.Handoff h start u v finish := by
  have selected : ((·.1) <$> LaunchDescriptor.NamedCapacity.interpret h.dispatch.descriptor) =
      .ok x.selection.work := by
    rw [assigned]
    dsimp only
    rw [x.selection.decoded]
    rfl
  obtain ⟨a, b, c, u, v, probe, current, staged, pending, claim, handoff⟩ :=
    Hydra.Protocol.NamedAuthority.staged_start created checked selected measured.1 started
  obtain ⟨_, _, _, same, estimate⟩ := measured.direct
  refine ⟨same, estimate, a, b, c, u, v, probe, current, staged, ?_, pending, claim, handoff⟩
  obtain ⟨_, _, _, _, _, _, found, copied, _⟩ := staged
  obtain rfl := same_selection x.selection.decoded found
  obtain ⟨_, _, j, k, ad, transfer, _⟩ := stage_trace copied
  exact ⟨_, _, j, k, ad, transfer⟩

end Hydra.Controller.Planning.WorkerLocality
