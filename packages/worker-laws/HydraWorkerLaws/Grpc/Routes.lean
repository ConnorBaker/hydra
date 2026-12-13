import HydraWorkerRpc.Grpc
import HydraWorkerRpc.Grpc.Activities
import HydraWorkerRpc.Grpc.Footprint.Group
import HydraTransport.Grpc.Routes
import Grpc.Health

/-! Worker listener registration starts from health alone. Two optional
read-only probes precede either worker control variant. -/

namespace Hydra.Agent.Grpc.Routes

open _root_.Grpc (Server)
open Hydra.Transport.Grpc.Routes
open Hydra.Agent.ExecutionAuthority (Worker)
open Hydra.Completion (Key)

/-- The two possible initial tables in the worker executable. -/
def base (enabled : Bool) (claimant : UInt64) (scope : String)
    (scalar : String → IO (Option Nat)) (batch : Array String → IO (Option Nat)) : Server :=
  let health := _root_.Grpc.Health.register _root_.Grpc.Server.empty
  if enabled then
    Footprint.Group.register (Footprint.register health claimant scope scalar) claimant scope batch
  else health

variable (enabled : Bool) (claimant : UInt64) (scope : String)
  (scalar : String → IO (Option Nat)) (batch : Array String → IO (Option Nat))

/-- Lookup at each enabled probe returns its own guarded callback. -/
def Probes (server : Server) : Prop :=
  lookup server "/hydra.footprint.v1.WorkerFootprint/Observe" =
    some (.clientStream (Transport.Grpc.oneRequest (Footprint.handle claimant scope scalar))) ∧
  lookup server "/hydra.footprint.v1.WorkerFootprint/ObserveGroup" =
    some (.clientStream (Transport.Grpc.oneRequest (Footprint.Group.handle claimant scope batch)))

private theorem plain :
    ["/grpc.health.v1.Health/Check", "/hydra.worker.v1.RealizationWorker/Control"].Nodup := by decide

private theorem extended :
    ["/grpc.health.v1.Health/Check", "/hydra.footprint.v1.WorkerFootprint/Observe",
      "/hydra.footprint.v1.WorkerFootprint/ObserveGroup",
      "/hydra.worker.v1.RealizationWorker/Control"].Nodup := by decide

/-- Ordinary control cannot shadow health or either optional probe. -/
theorem ordinary (worker : Worker UInt64 UInt64 String Store.Realization.Bundle)
    (allowed : String → Bool) (authority : Option RouteAuthority) :
    let server := register (base enabled claimant scope scalar batch) worker allowed authority
    Unique server ∧ (enabled → Probes claimant scope scalar batch server) := by
  cases enabled
  · exact ⟨plain, by intro impossible; contradiction⟩
  · exact ⟨extended, fun _ => ⟨rfl, rfl⟩⟩

/-- The direct named worker can install one optional activity reader
after Control. The extra method leaves each configured footprint probe
in place and resolves to the scoped lookup. -/
theorem activities (worker : Worker UInt64 UInt64 String Store.Realization.Bundle)
    (allowed : String → Bool) (authority : RouteAuthority) (read : Activities.Lookup) :
    let control := register (base enabled claimant scope scalar batch) worker allowed (some authority)
    let server := Activities.register control worker.ledgerIdentity authority allowed read
    Unique server ∧ (enabled → Probes claimant scope scalar batch server) ∧
      lookup server "/hydra.worker.v1.RealizationWorker/Control" =
        lookup control "/hydra.worker.v1.RealizationWorker/Control" ∧
      lookup server "/hydra.activities.v1.WorkerActivities/Read" =
        some (.clientStream (Transport.Grpc.oneRequest
          (Activities.handle worker.ledgerIdentity authority allowed read))) := by
  cases enabled
  · refine ⟨?_, by intro impossible; contradiction, rfl, rfl⟩
    change ["/grpc.health.v1.Health/Check", "/hydra.worker.v1.RealizationWorker/Control",
      "/hydra.activities.v1.WorkerActivities/Read"].Nodup
    decide
  · refine ⟨?_, fun _ => ⟨rfl, rfl⟩, rfl, rfl⟩
    change ["/grpc.health.v1.Health/Check", "/hydra.footprint.v1.WorkerFootprint/Observe",
      "/hydra.footprint.v1.WorkerFootprint/ObserveGroup",
      "/hydra.worker.v1.RealizationWorker/Control", "/hydra.activities.v1.WorkerActivities/Read"].Nodup
    decide

/-- Evidenced control installs the same paths but a different callback. -/
theorem evidenced
    (worker : Worker UInt64 UInt64 String Store.Realization.Bundle (Completion.Evidenced.Decision ByteArray))
    (read : Key → IO (Completion.Evidenced.Observation ByteArray)) (nix : System.FilePath)
    (allowed : String → Bool) (authority : Option RouteAuthority) :
    let server := registerEvidenced (base enabled claimant scope scalar batch)
      worker read nix allowed authority
    Unique server ∧ (enabled → Probes claimant scope scalar batch server) := by
  cases enabled
  · exact ⟨plain, by intro impossible; contradiction⟩
  · exact ⟨extended, fun _ => ⟨rfl, rfl⟩⟩

open private registerCommands in Hydra.Agent.Grpc.register
open private decodeRequest in Hydra.Agent.Grpc.callVia

/-- The worker control decoder rejected this single message. -/
def Malformed (bytes : ByteArray) : Prop :=
  ∃ reason, decodeRequest bytes = .error reason

/-- At the resolved Control path the full action is a pure rejection,
before any route read or worker effect. -/
def Rejects (server : Server) (bytes : ByteArray) : Prop :=
  ∃ handle, lookup server "/hydra.worker.v1.RealizationWorker/Control" =
      some (.clientStream (Transport.Grpc.oneRequest handle)) ∧
    Transport.Grpc.oneRequest handle #[bytes] =
      pure (ByteArray.empty, .invalidArgument "invalid worker control request")

private theorem rejects (worker : Worker UInt64 UInt64 String Store.Realization.Bundle Decision)
    (complete : DispatchHandle → Evidence → IO CompletionReply)
    (allowed : String → Bool) (authority : Option RouteAuthority)
    {bytes : ByteArray} (bad : Malformed bytes) :
    Rejects (registerCommands (base enabled claimant scope scalar batch)
      worker complete allowed authority) bytes := by
  obtain ⟨_, failed⟩ := bad
  cases enabled <;> refine ⟨_, rfl, ?_⟩ <;>
    simp only [Transport.Grpc.oneRequest_singleton, failed]

/-- An ordinary worker rejects malformed messages before commanding work. -/
theorem ordinary_rejects (worker : Worker UInt64 UInt64 String Store.Realization.Bundle)
    (allowed : String → Bool) (authority : Option RouteAuthority)
    {bytes : ByteArray} (bad : Malformed bytes) :
    Rejects (register (base enabled claimant scope scalar batch) worker allowed authority) bytes :=
  rejects enabled claimant scope scalar batch worker _ allowed authority bad

/-- An evidenced worker also rejects before reading completion history. -/
theorem evidenced_rejects
    (worker : Worker UInt64 UInt64 String Store.Realization.Bundle (Completion.Evidenced.Decision ByteArray))
    (read : Key → IO (Completion.Evidenced.Observation ByteArray)) (nix : System.FilePath)
    (allowed : String → Bool) (authority : Option RouteAuthority)
    {bytes : ByteArray} (bad : Malformed bytes) :
    Rejects (registerEvidenced (base enabled claimant scope scalar batch)
      worker read nix allowed authority) bytes :=
  rejects enabled claimant scope scalar batch worker _ allowed authority bad

end Hydra.Agent.Grpc.Routes
