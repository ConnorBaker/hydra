module

public import HydraWorkerRpcLaws.Grpc.RouteCheck
public import HydraWorkerServer.Grpc
public import HydraWorkerRpc.Grpc.Activities
public import HydraWorkerRpc.Grpc.Footprint.Group
public import HydraTransport.Grpc.Routes
public import HydraTransportLaws.Grpc.Routes
public import HydraTransportLaws.Grpc.Unary
public import Grpc.Health
public import HydraFoundationProof.WP
public import HydraWorkerServerLaws.Grpc
import all HydraWorkerRpc.Grpc
import all HydraWorkerRpc.Grpc.RouteCheck
import all HydraWorkerRpcLaws.Grpc.RouteCheck
import all HydraWorkerServer.Grpc
import all HydraWorkerRpc.Grpc.Activities
import all HydraWorkerRpc.Grpc.Activities.Generated
import all HydraWorkerRpc.Grpc.Footprint
import all HydraWorkerRpc.Grpc.Footprint.Generated
import all HydraWorkerRpc.Grpc.Footprint.Group
import all HydraWorkerRpc.Grpc.Wire
import all HydraWorkerRpc.NamedAuthority.Generated
import all Grpc.Health
import all Grpc.Server
import all HydraTransport.Grpc
import all HydraTransport.Grpc.Routes

/-! Worker listener registration starts from health alone. Two optional
read-only probes precede either worker control variant. -/

namespace Hydra.Agent.Grpc.Routes

open _root_.Grpc (Server)
open Hydra.Transport.Grpc.Routes
open Hydra.Agent.ExecutionAuthority (Worker)
open Hydra.Completion (Key)

/-- The two possible initial tables in the worker executable. -/
public def base (enabled : Bool) (claimant : UInt64) (scope : String)
    (scalar : String → IO (Option Nat)) (batch : Array String → IO (Option Nat)) : Server :=
  let health := _root_.Grpc.Health.register _root_.Grpc.Server.empty
  if enabled then
    Footprint.Group.register (Footprint.register health claimant scope scalar) claimant scope batch
  else health

variable (enabled : Bool) (claimant : UInt64) (scope : String)
  (scalar : String → IO (Option Nat)) (batch : Array String → IO (Option Nat))

/-- Lookup at each enabled probe returns its own guarded callback. -/
public def Probes (server : Server) : Prop :=
  lookup server "/hydra.footprint.v1.WorkerFootprint/Observe" =
    some (.clientStream (Transport.Grpc.oneRequest (Footprint.handle claimant scope scalar))) ∧
  lookup server "/hydra.footprint.v1.WorkerFootprint/ObserveGroup" =
    some (.clientStream (Transport.Grpc.oneRequest (Footprint.Group.handle claimant scope batch)))

local macro "unique_routes" : tactic =>
  `(tactic| (
    simp only [Hydra.Transport.Grpc.Routes.Unique, path, register, registerEvidenced,
      registerControl, registerScopedControl, Activities.register, RouteCheck.register,
      Footprint.register, Footprint.Group.register, base, _root_.Grpc.Health.register,
      Transport.Grpc.registerUnary, _root_.Grpc.Server.registerClientStream,
      _root_.Grpc.Server.register, _root_.Grpc.Server.registerWithContext,
      _root_.Grpc.Server.empty, Array.toList_push, Array.toList_empty, List.map_append,
      List.map_cons, List.map_nil, List.nil_append, List.cons_append,
      Bool.false_eq_true, ↓reduceIte, Footprint.service, Footprint.method,
      Footprint.Group.method, serviceName, methodName, RouteCheck.service, RouteCheck.method,
      Activities.service, Activities.method]
    decide))

private theorem control_routes (pinned : Option String)
    (handle : Request → IO Reply) (allowed : String → Bool) (authority : Option RouteAuthority) :
    let server := registerControl (base enabled claimant scope scalar batch) pinned handle allowed authority
    Unique server ∧ (enabled → Probes claimant scope scalar batch server) := by
  cases enabled
  · exact ⟨by unique_routes, by intro h; cases h⟩
  · exact ⟨by unique_routes, fun _ => ⟨rfl, rfl⟩⟩

/-- Ordinary control cannot shadow health or either optional probe. -/
public theorem ordinary (worker : Worker UInt64 UInt64 String Store.Realization.Bundle)
    (allowed : String → Bool) (authority : Option RouteAuthority) :
    let server := register (base enabled claimant scope scalar batch) worker allowed authority
    Unique server ∧ (enabled → Probes claimant scope scalar batch server) :=
  control_routes enabled claimant scope scalar batch worker.ledgerIdentity _ allowed authority

/-- The direct named worker can install one optional activity reader
after Control. The extra method leaves each configured footprint probe
in place and resolves to the scoped lookup. -/
public theorem activities (worker : Worker UInt64 UInt64 String Store.Realization.Bundle)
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
  · exact ⟨by unique_routes, fun h => absurd h (by decide), rfl, rfl⟩
  · exact ⟨by unique_routes, fun _ => ⟨rfl, rfl⟩, rfl, rfl⟩

/-- Evidenced control installs the same paths but a different callback. -/
public theorem evidenced
    (worker : Worker UInt64 UInt64 String Store.Realization.Bundle (Completion.Evidenced.Decision ByteArray))
    (read : Key → IO (Completion.Evidenced.Observation ByteArray)) (nix : System.FilePath)
    (allowed : String → Bool) (authority : Option RouteAuthority) :
    let server := registerEvidenced (base enabled claimant scope scalar batch)
      worker read nix allowed authority
    Unique server ∧ (enabled → Probes claimant scope scalar batch server) :=
  control_routes enabled claimant scope scalar batch worker.ledgerIdentity _ allowed authority

/-- Check resolves to this authority and this worker's history pin. -/
public def Checks (server : Server) (pinned : Option String) (authority : RouteAuthority) : Prop :=
  lookup server "/hydra.authority.v1.WorkerRoute/Check" =
    some (.clientStream (Transport.Grpc.oneRequest (RouteCheck.handle pinned authority)))

set_option maxHeartbeats 400000 in
/-- Direct named workers install Control, then an enabled Check, then
the optional activity reader. The control callback and probes survive. -/
public theorem direct_checked (worker : Worker UInt64 UInt64 String Store.Realization.Bundle)
    (allowed : String → Bool) (authority : RouteAuthority) (read : Option Activities.Lookup) :
    let control := register (base enabled claimant scope scalar batch) worker allowed (some authority)
    let checked := RouteCheck.register control worker.ledgerIdentity authority
    let server := match read with
      | none => checked
      | some fetch => Activities.register checked worker.ledgerIdentity authority allowed fetch
    Unique server ∧ (enabled → Probes claimant scope scalar batch server) ∧
      lookup server "/hydra.worker.v1.RealizationWorker/Control" =
        lookup control "/hydra.worker.v1.RealizationWorker/Control" ∧
      Checks server worker.ledgerIdentity authority ∧
      lookup server "/hydra.activities.v1.WorkerActivities/Read" =
        read.map (fun fetch => .clientStream (Transport.Grpc.oneRequest
          (Activities.handle worker.ledgerIdentity authority allowed fetch))) := by
  cases enabled <;> cases read <;> refine ⟨by unique_routes, ?_, rfl, rfl, rfl⟩
  · intro h; cases h
  · intro h; cases h
  · exact fun _ => ⟨rfl, rfl⟩
  · exact fun _ => ⟨rfl, rfl⟩

open Hydra.Protocol
open Hydra.WP

/-- An OK handler equation at the rendered worker route. Matching the first
message to the caller’s challenge is a separate premise. -/
public def CheckRan (server : Server) (messages : Array ByteArray) (reply : ByteArray)
    (a b : World) : Prop :=
  ∃ status : _root_.Grpc.Status,
    Ran server "/hydra.authority.v1.WorkerRoute/Check" messages reply status a b ∧
    status.code = .ok

/-- A positive native call supplies a checked challenge and a local
trace. Pairing this call to the registered invocation additionally
projects a service trace and the worker's own read of that route. -/
public theorem checked_exchange {endpoint : Transport.Grpc.Endpoint} {route : NamedAuthority.Route}
    {s t : World} (ok : RouteCheck.client endpoint route s = .ok true t) :
    ∃ deadline u nonce v bytes w now,
      let request := NamedAuthority.Grpc.encodeRequest nonce route .verify
      let events := [RequestReply.Event.request request, .response bytes]
      (liftM endpoint.deadline : IO Nat) s = .ok deadline u ∧
      IO.getRandomBytes 32 u = .ok nonce v ∧
      NamedAuthority.Grpc.decodeRequest request = .ok (route, .verify) ∧
      (endpoint.withConnectionBefore deadline (maxReceivedWireBytes := some 32768)
        fun connection => do
          let response ← Transport.Grpc.boundedUnaryResponse connection 32768
            RouteCheck.service RouteCheck.method endpoint.authority request
          Transport.Grpc.unaryBody "worker route" 256 response) v = .ok bytes w ∧
      (liftM IO.monoMsNow : IO Nat) w = .ok now t ∧ now < deadline ∧
      (RequestReply.caller request (fun q b => RouteCheck.accepts q b = true)).MTr
        .ready events (.accepted bytes) ∧
      ∀ {server pinned authority} {messages : Array ByteArray} {a b},
        Checks server pinned authority →
        messages[0]? = some request → CheckRan server messages bytes a b →
        messages = #[request] ∧ pinned = some route.history ∧ authority.claimant = route.claimant ∧
          authority.read a = .ok (route.history, some route.scope) b ∧
          bytes = RouteCheck.receipt request ∧
          ∀ old, AuthorityCall.Projected (RouteCheck.Answers pinned authority a b) request old events := by
  obtain ⟨_, _, nonce, _, _, _, _, start, draw, decoded, sent, clock, timely, caller⟩ :=
    RouteCheck.client_trace ok
  refine ⟨_, _, _, _, _, _, _, start, draw, decoded, sent, clock, timely, caller, ?_⟩
  intro server pinned authority messages a b installed first ran
  obtain ⟨status, ⟨handle, found, invoked⟩, good⟩ := ran
  unfold Checks at installed
  cases installed.symm.trans found
  obtain ⟨input, rfl, handled⟩ := Transport.Grpc.oneRequest_ok invoked good
  have same := Option.some.inj (show some input = _ from first)
  subst input
  have answer : RouteCheck.Answers pinned authority a b _ _ := ⟨status, handled, good⟩
  have projected := fun old => (AuthorityCall.projected_iff (old := old)).mpr
    ⟨_, RequestReply.response_trace answer⟩
  obtain ⟨_, _, pin, claimant, read, receipt⟩ :=
    RouteCheck.projected_read decoded caller (projected (.request (NamedAuthority.Grpc.encodeRequest nonce route .verify)))
  exact ⟨rfl, pin, claimant, read, receipt, projected⟩


/-- The worker control decoder rejected this single message. -/
public def Malformed (bytes : ByteArray) : Prop :=
  ∃ reason, decodeRequest bytes = .error reason

/-- At the resolved Control path the full action is a pure rejection,
before any route read or worker effect. -/
public def Rejects (server : Server) (bytes : ByteArray) : Prop :=
  ∃ handle, lookup server "/hydra.worker.v1.RealizationWorker/Control" =
      some (.clientStream (Transport.Grpc.oneRequest handle)) ∧
    Transport.Grpc.oneRequest handle #[bytes] =
      pure (ByteArray.empty, .invalidArgument "invalid worker control request")

public theorem rejects (pinned : Option String) (handle : Request → IO Reply)
    (allowed : String → Bool) (authority : Option RouteAuthority)
    {bytes : ByteArray} (bad : Malformed bytes) :
    Rejects (registerControl (base enabled claimant scope scalar batch)
      pinned handle allowed authority) bytes := by
  obtain ⟨_, failed⟩ := bad
  cases enabled <;> refine ⟨_, rfl, ?_⟩ <;>
    simp only [Transport.Grpc.oneRequest_singleton, failed]

/-- An ordinary worker rejects malformed messages before commanding work. -/
public theorem ordinary_rejects (worker : Worker UInt64 UInt64 String Store.Realization.Bundle)
    (allowed : String → Bool) (authority : Option RouteAuthority)
    {bytes : ByteArray} (bad : Malformed bytes) :
    Rejects (register (base enabled claimant scope scalar batch) worker allowed authority) bytes :=
  rejects enabled claimant scope scalar batch worker.ledgerIdentity _ allowed authority bad

/-- An evidenced worker also rejects before reading completion history. -/
public theorem evidenced_rejects
    (worker : Worker UInt64 UInt64 String Store.Realization.Bundle (Completion.Evidenced.Decision ByteArray))
    (read : Key → IO (Completion.Evidenced.Observation ByteArray)) (nix : System.FilePath)
    (allowed : String → Bool) (authority : Option RouteAuthority)
    {bytes : ByteArray} (bad : Malformed bytes) :
    Rejects (registerEvidenced (base enabled claimant scope scalar batch)
      worker read nix allowed authority) bytes :=
  rejects enabled claimant scope scalar batch worker.ledgerIdentity _ allowed authority bad

end Hydra.Agent.Grpc.Routes
