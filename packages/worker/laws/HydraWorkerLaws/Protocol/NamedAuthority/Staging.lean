module

public import HydraWorkerLaws.ExecutionAuthority.Prelaunch
public import HydraNixExecution.LaunchScope.Preparation
public import HydraWorker.LaunchDescriptor.NamedCapacity
public import HydraNixExecution.NamedAuthority
public import HydraWorkerLaws.Protocol.NamedAuthority
public import HydraStoreLaws.DerivationReplica.Advertised
import all HydraNixExecution.LaunchScope
import HydraFoundation.EST
import all HydraWorker.ExecutionAuthority.Core
import all HydraWorker.ExecutionAuthority.Completion
import all HydraWorkerLaws.ExecutionAuthority.Prelaunch
import all HydraNixExecution.LaunchScope.Preparation
import all HydraWorker.NamedAuthority.Worker
import all Init.System.IO
import all Init.System.ST

/-! Direct workers inspect the grant before staging a dynamic derivation.
Only a later claim can authorize submission of the realization. -/

namespace Hydra.Protocol.NamedAuthority

open Hydra.Agent Hydra.Agent.LaunchScope Hydra.Agent.LaunchScope.Preparation
open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.NamedAuthority

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {nix : System.FilePath} {h : DispatchHandle} {descriptor : String}
  {scope : Scope} {cache : Store.Nix.Client} {scopes : Std.HashMap String ProvisionedScope}
  {s t a b c : Token}

/-- The exact descriptor resolved, staging returned a receiving receipt
and the origin passed the launch's system and output checks. -/
@[expose] public def Staged (nix : System.FilePath) (scope : Scope) (cache : Store.Nix.Client)
    (descriptor : String) (h : DispatchHandle) (b c : Token) : Prop :=
  let pair := endpoints scope cache h
  ∃ expected, ∃ launch : Launch scope expected, ∃ receipt prepared z,
    LaunchDescriptor.decode descriptor = .ok (.exact expected) ∧
    resolve scope descriptor = .ok ⟨expected, launch⟩ ∧
    Store.DerivationReplica.stageAdvertised nix pair.1 pair.2 launch.request b = .ok receipt z ∧
    launch.prepare nix z = .ok prepared c

private theorem discarded {α : Type} {action : IO α}
    (ok : discard action s = .ok () t) : ∃ x, action s = .ok x t := by
  change (do let _ ← action; pure () : IO Unit) s = _ at ok
  obtain ⟨x, _, got, done⟩ := EST.bind_ok.mp ok
  cases done
  exact ⟨x, got⟩

private theorem prepared
    (ok : prepareLaunch ⟨scope, .direct cache⟩ descriptor nix h b = .ok () c) :
    Staged nix scope cache descriptor h b c := by
  unfold prepareLaunch at ok
  obtain ⟨⟨expected, launch⟩, u, got, rest⟩ := EST.bind_ok.mp ok
  have eq : resolve scope descriptor = .ok ⟨expected, launch⟩ ∧ b = u := by
    change IO.ofExcept (resolve scope descriptor) b = _ at got
    cases result : resolve scope descriptor <;> rw [result] at got <;> cases got
    exact ⟨rfl, rfl⟩
  obtain ⟨resolved, rfl⟩ := eq
  dsimp only [endpoints] at rest
  obtain ⟨_, z, copied, checked⟩ := EST.bind_ok.mp rest
  obtain ⟨receipt, copied⟩ := discarded copied
  obtain ⟨prepared, checked⟩ := discarded checked
  exact ⟨expected, launch, receipt, prepared, z, resolve_exact resolved, resolved, copied, checked⟩

variable {worker : ExecutionAuthority.Worker UInt64 UInt64 String Store.Realization.Bundle}
  {route : Route} {call : Call}

private theorem current
    (uses : worker.UsesExecutionAt h (route.execution call h))
    (probe : worker.Probed h s a b) :
    Delivered call a b (route, .current h) (.current true) := by
  obtain ⟨_, _, _, dispatch⟩ := probe
  unfold ExecutionAuthority.Worker.UsesExecutionAt at uses
  rw [uses] at dispatch
  simp only [Route.execution, ↓reduceIte] at dispatch
  obtain ⟨reply, _, called, done⟩ := EST.bind_ok.mp dispatch
  cases reply with
  | current value =>
    cases value <;> cases done
    exact exchange_iff.mpr ⟨called, rfl⟩
  | _ => cases done

/-- On a named worker configured for a direct cache, a fresh Start observed
the dispatch as current, staged its exact work and passed the launch check
before acquiring the instance-bound permission and posting the task. -/
public theorem staged_start {opened installed x y z : Token} {i : WorkerInstance}
    {resolveWork : String → IO ExecutionAuthority.NixSelection} {trust : Bool}
    {observer : Option (ExecutionAuthority.NixObserver UInt64 UInt64 String)}
    {configured : ExecutionAuthority.Worker UInt64 UInt64 String Store.Realization.Bundle}
    (created : NamedAuthority.openNix route call nix resolveWork trust (.bound i) observer opened =
      .ok worker installed)
    (checked : checkLaunches worker nix scopes
      (fun encoded => (·.1) <$> LaunchDescriptor.NamedCapacity.interpret encoded) x =
      .ok configured y)
    (selected : ((·.1) <$> LaunchDescriptor.NamedCapacity.interpret h.dispatch.descriptor) =
      .ok descriptor)
    (dynamic : scopeFor scopes descriptor = some ⟨scope, .direct cache⟩)
    (started : configured.start h z = .ok .started t) :
    ∃ a b c u v, worker.Probed h z a b ∧
      Delivered call a b (route, .current h) (.current true) ∧
      Staged nix scope cache descriptor h b c ∧ worker.Rechecked h c u ∧
      Delivered call u v (route, .claimAt h i) (.claim .acquired) ∧
      configured.Handoff h z u v t := by
  have used := NamedAuthority.openNix_uses_journal created
  have guard := NamedAuthority.openNix_uses_execution created h
  unfold checkLaunches at checked
  split at checked
  · rename_i empty
    simp [scopeFor, empty] at dynamic
  cases checked
  obtain ⟨u, v, delivered, handoff⟩ := start_claim (used.withLaunchCheck _) started
  obtain ⟨a, b, c, probe, ready, pending⟩ := handoff.checked
  refine ⟨a, b, c, u, v, probe, current guard probe, ?_, pending, delivered, handoff⟩
  unfold preflight at ready
  obtain ⟨details, d, work, rest⟩ := EST.bind_ok.mp ready
  simp only [selected] at work
  change EST.Out.ok descriptor b = EST.Out.ok details d at work
  cases work
  rw [dynamic] at rest
  obtain ⟨_, _, ran, done⟩ := EST.bind_ok.mp rest
  cases done
  exact prepared ran

open Hydra.Store.DerivationReplica
open Hydra.Store.PublicationEvidence (Coherent)

/-- With the origin also serving as target, the selected derivation has
a usable closure in any coherent interpretation of this receiving observation.
The observation precedes the launch check and grants no retention lease. -/
public theorem Staged.at_target (staged : Staged nix scope cache descriptor h b c)
    (same : scope.origin.store = scope.target.store) :
    let pair := endpoints scope cache h
    ∃ expected, ∃ launch : Launch scope expected, ∃ receipt prepared z,
      LaunchDescriptor.decode descriptor = .ok (.exact expected) ∧
      stageAdvertised nix pair.1 pair.2 launch.request b = .ok receipt z ∧
      launch.prepare nix z = .ok prepared c ∧
      prepared.observed.observation.derivation.system ∈ scope.systems ∧
      receipt.root.path = expected.derivationPath ∧
      receipt.destination.selector = scope.target.store ∧
      Store.DerivationFootprint.missing receipt.destination.table receipt.advertised.toList = some 0 ∧
      ∀ declared resolution accepted, Coherent receipt.destination.table declared resolution accepted →
        resolution expected.derivationPath = some receipt.root ∧
        AddressedClosure.usable declared resolution accepted {receipt.root} := by
  obtain ⟨expected, launch, r, prepared, z, decoded, _, stage, checked⟩ := staged
  exact ⟨expected, launch, r, prepared, z, decoded, stage, checked, prepared.eligible,
    r.reported, r.received.trans same, r.none_missing, fun _ _ _ coherent => stage_confirms stage coherent⟩

end Hydra.Protocol.NamedAuthority
