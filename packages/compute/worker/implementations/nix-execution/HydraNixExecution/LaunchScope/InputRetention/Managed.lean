module

public import HydraNixExecution.LaunchScope.Preparation
public import HydraStore.Retention

/-! A managed worker keeps the advertised derivation in its own store
through the physical execution interval. -/

namespace Hydra.Agent.LaunchScope.Preparation

open Lean Hydra.Agent.ExecutionAuthority
open Hydra.Agent.Control (DispatchHandle)
open Hydra.Store.Retention (Registry ReleaseAuthority)

/-- One supervisor's protected launch authority and execution boundary.
The actor may change across restarts of the same authority. -/
public structure InputRetention where
  directory : System.FilePath
  history : String
  scope : String
  boundary : ManagedExecution UInt64 UInt64 String Store.Realization.Bundle

namespace InputRetention

/-- Canonical grant and occurrence in a retained input record. -/
public def encode (history scope : String) (id : Recovery.ExecutionIdentity) (h : DispatchHandle) : String :=
  (Json.mkObj [
    ("history", toJson history), ("scope", toJson scope),
    ("boundary", toJson id.boundary), ("occurrence", toJson id.occurrence),
    ("request", toJson h.key.request), ("generation", toJson h.key.generation),
    ("assignment", toJson h.dispatch.assignment), ("operation", toJson h.dispatch.operation),
    ("claimant", toJson h.dispatch.claimant), ("descriptor", toJson h.dispatch.descriptor)
  ]).compress

/-- The registry binds the local store, receiving profile and exact
closure. Bind the remaining execution and dispatch coordinates. -/
public def attachment (owner : InputRetention) (h : DispatchHandle) : String :=
  encode owner.history owner.scope (owner.boundary.identity h) h

private def localRegistry (directory nix : System.FilePath) (route : Scope) :
    IO (Registry × ReleaseAuthority) := do
  unless localStore route.origin.store && route.origin.store == route.target.store do
    throw (IO.userError "managed input retention requires a single local store")
  Store.Retention.openLocal nix route.origin (directory / "inputs")
    s!"{route.profile}/local" route.storeDir

/-- The supervisor and detached execution must share this receiving store. -/
public def registry (owner : InputRetention) (nix : System.FilePath) (route : Scope) :
    IO (Registry × ReleaseAuthority) :=
  localRegistry owner.directory nix route

private def work (h : DispatchHandle) : Except String String :=
  (·.1) <$> LaunchDescriptor.NamedCapacity.interpret h.dispatch.descriptor

/-- Whether this provisioned profile pins `expected.derivationPath` in the
local `inputs` GC-root registry through physical quiescence. -/
@[expose] public def retainsLocalInputs (profile : ProvisionedScope) : Bool :=
  match profile.cache with
  | .direct _ => true
  | .managed _ | .none => localRetentionEligible profile.launch

/-- Every launch whose receiving store is local (`direct`, or `managed`/`none`
on a single local store) roots its derivation receipt before local preparation
and the later claim, closing the pre-build GC window. -/
public def preflight (owner : InputRetention) (nix : System.FilePath)
    (scopes : Std.HashMap String ProvisionedScope) (h : DispatchHandle) : IO Bool := do
  let descriptor ← IO.ofExcept (work h)
  let some profile := scopeFor scopes descriptor | return false
  let ⟨_, launch⟩ ← IO.ofExcept (resolve profile.launch descriptor)
  let destReceipt? ← match profile.cache with
    | .direct cache =>
      let (source, target) := endpoints profile.launch cache h
      let receipt ← Store.DerivationReplica.stageAdvertised nix source target launch.request
      pure (some receipt.destination)
    | .managed cache =>
      let (source, target) := endpoints profile.launch cache h
      let receipt ← prepareManaged nix source target launch
      pure (if localRetentionEligible profile.launch then some receipt else none)
    | .none =>
      if localRetentionEligible profile.launch then
        pure (some (← captureLocalOrigin nix h launch))
      else
        pure none
  if let some destReceipt := destReceipt? then
    let (registry, _) ← owner.registry nix profile.launch
    let _ ← registry.ensure (owner.boundary.occurrence h) destReceipt (some (owner.attachment h))
  let _ ← launch.prepare nix
  return true

private def cleanup (owner : InputRetention) (nix : System.FilePath) (route : Scope)
    (h : DispatchHandle) : IO Unit := do
  let (_, authority) ← owner.registry nix route
  match ← authority.tryReleaseAttached (owner.boundary.occurrence h) (owner.attachment h) with
  | .busy => throw (IO.userError "input registry busy")
  | .missing => throw (IO.userError "missing input binding")
  | .mismatch => throw (IO.userError "input attachment mismatch")
  | .released => return ()

open Hydra.Agent.Recovery

/-- Repeatable after an uncertain cleanup. The boundary still has to
attest physical quiescence. Preserve that evidence if cleanup fails. -/
public def quiesce (owner : InputRetention) (nix : System.FilePath)
    (scopes : Std.HashMap String ProvisionedScope) (id : ExecutionIdentity) (h : DispatchHandle) :
    IO (Option (Quiescence × Except IO.Error Unit)) := do
  let some quiet ← owner.boundary.quiesce id h | return none
  unless id == owner.boundary.identity h && quiet.identity == id do return none
  let .ok descriptor := work h | return some (quiet, .ok ())
  let some profile := scopeFor scopes descriptor | return some (quiet, .ok ())
  if !retainsLocalInputs profile then return some (quiet, .ok ())
  return some (quiet, ← (owner.cleanup nix profile.launch h).toBaseIO)

/-- Diagnostic IO must not turn a proven join into an unavailable one. -/
public def managed (owner : InputRetention) (nix : System.FilePath)
    (scopes : Std.HashMap String ProvisionedScope) :
    ManagedExecution UInt64 UInt64 String Store.Realization.Bundle :=
  { owner.boundary with quiesce := fun id h => do
      let some (quiet, result) ← owner.quiesce nix scopes id h | return none
      if let .error cause := result then
        discard <| (IO.eprintln s!"managed inputs {id.occurrence}: {cause}").toBaseIO
      return some quiet }

/-- Only the original launch writer can attest that no compliant Start
can still consume this pin. A claimed launch needs its exact retained
physical disposition. Reading the journal never retires a pending claim. -/
public def finished (journal : Journal UInt64 UInt64 String) (h : DispatchHandle)
    (id : ExecutionIdentity) : IO Bool := do
  match ← journal.read h.key h.dispatch with
  | .retiredUnused => return true
  | .retiredClaimed =>
    let some managed := journal.managed | return false
    let some permission ← managed.read h.key h.dispatch | return false
    return permission.identity == id &&
      (permission.quiescence == some "whole-action-joined" ||
       permission.quiescence == some "prevented-before-launch")
  | _ => return false

end InputRetention
end Hydra.Agent.LaunchScope.Preparation
