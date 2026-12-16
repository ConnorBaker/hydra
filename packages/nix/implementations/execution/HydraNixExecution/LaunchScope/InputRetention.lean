module

public import HydraNixExecution.LaunchScope.Preparation
public import HydraStore.Retention
public import HydraWorker.NamedAuthority
import HydraWorkerFilesystem.ExecutionBoundary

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

/-- A direct advertised launch must root its receiving receipt before
local preparation and the later claim. Other profiles use the old check. -/
public def preflight (owner : InputRetention) (nix : System.FilePath)
    (scopes : Std.HashMap String ProvisionedScope) (h : DispatchHandle) : IO Bool := do
  let descriptor ← IO.ofExcept (work h)
  let some profile := scopeFor scopes descriptor | return false
  let .direct cache := profile.cache | do
    prepareLaunch profile descriptor nix h
    return true
  let ⟨_, launch⟩ ← IO.ofExcept (resolve profile.launch descriptor)
  let (source, target) := endpoints profile.launch cache h
  let receipt ← Store.DerivationReplica.stageAdvertised nix source target launch.request
  let (registry, _) ← owner.registry nix profile.launch
  let _ ← registry.ensure (owner.boundary.occurrence h) receipt.destination (some (owner.attachment h))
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
  let some ⟨route, .direct _⟩ := scopeFor scopes descriptor | return some (quiet, .ok ())
  return some (quiet, ← (owner.cleanup nix route h).toBaseIO)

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

/-- Retry one immutable attachment under its original checked route.
The caller opens the writer with the same protected history, fleet and
claimant as the worker. No launch or settlement operation is invoked. -/
public def retry (directory nix : System.FilePath) (profile : ProvisionedScope)
    (route : NamedAuthority.Route) (nativeHistory : String) (journal : Journal UInt64 UInt64 String)
    (cursor : ManagedCursor) : IO Store.Retention.Cleanup := do
  let .direct _ := profile.cache | throw (IO.userError "expected an advertised input profile")
  let some lineage := journal.lineage | throw (IO.userError "missing launch history")
  unless lineage.identity == nativeHistory do throw (IO.userError "wrong native launch history")
  let ledger := some (lineage.domain, route.history)
  let boundary ← ExecutionBoundary.Boundary.reopen directory
  boundary.requireLedger ledger
  unless ← (directory / "inputs").isDir do return .missing
  let (registry, authority) ← localRegistry directory nix profile.launch
  let key := s!"{cursor.key.request}-{cursor.key.generation}-{cursor.assignment}"
  let some (bytes, root) ← registry.tryReadSingleAttachment key | return .missing
  let json ← IO.ofExcept (Json.parse bytes)
  let operation ← IO.ofExcept (json.getObjValAs? UInt64 "operation")
  let descriptor ← IO.ofExcept (json.getObjValAs? String "descriptor")
  let h : DispatchHandle := ⟨cursor.key, operation, route.claimant, cursor.assignment, descriptor⟩
  let id := boundary.identity ⟨h.key, h.dispatch⟩
  unless id.occurrence == key && encode route.history route.scope id h == bytes do return .mismatch
  let ⟨expected, _⟩ ← IO.ofExcept (resolve profile.launch (← IO.ofExcept (work h)))
  unless root.path == expected.derivationPath do return .mismatch
  lineage.verify
  unless ← finished journal h id do throw (IO.userError "input use is not confirmed closed")
  boundary.requireLedger ledger
  authority.tryReleaseAttached key bytes

end InputRetention
end Hydra.Agent.LaunchScope.Preparation
