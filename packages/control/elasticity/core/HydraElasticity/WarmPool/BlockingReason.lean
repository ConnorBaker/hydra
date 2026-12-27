module

public import HydraWorkerRecovery.WorkerInstance
public import Lean.Data.Json

/-!
# Warm-pool host blocking reasons

Structured, exact-integer diagnostics explaining why a managed warm-pool host
member is not currently ready to accept new realization launches. Empty
diagnostics certify that the member is unheld, not draining, reachable with a
matching live `WorkerInstance` on its open launch gate, and advertised under a
matching non-draining directory entry.
-/

namespace Hydra.Controller.WarmPool

open Hydra.Agent (WorkerInstance)
open Lean (FromJson Json ToJson toJson)

/-- Exact reason a warm-pool host member cannot currently accept new launches. -/
public inductive HostBlockingReason where
  /-- An unreleased assignment charge holds this slot at `generation`. -/
  | slotHeld (generation : Nat)
  /-- An operator requested drain (`allowDrain` records whether closing idle is permitted). -/
  | drainRequested (allowDrain : Bool)
  /-- The `RouteCheck` probe did not confirm reachability. -/
  | routeUnreachable
  /-- No `WorkerInstance` is currently admitted on the launch gate. -/
  | gateClosed
  /-- A live executor is ready, but `allowReopen = false` blocks gate activation. -/
  | reopenDisabled (live : WorkerInstance)
  /-- The admitted gate instance does not match the probed live instance. -/
  | instanceMismatch (admitted : WorkerInstance) (live : Option WorkerInstance)
  /-- No executor directory entry exists for this claimant. -/
  | directoryMissing
  /-- The executor directory entry is marked draining. -/
  | directoryDraining
  /-- The executor directory route does not match the configured host/port. -/
  | directoryRouteMismatch
  /-- The executor directory entry advertises a different `WorkerInstance`. -/
  | directoryInstanceMismatch (directoryWorker : WorkerInstance)
  /-- An operator configured `expectedWorker`, but the live route did not confirm it. -/
  | expectedWorkerUnconfirmed (expected : WorkerInstance)
  /-- Resource telemetry could not be read for this host. -/
  | telemetryUnavailable (detail : String)
  /-- A measured metric exceeded its exact integer threshold. -/
  | resourceThresholdExceeded (metric : String) (observed threshold : Nat) (unit : String)
  /-- The worker gate is open under a fenced activation barrier and awaits operator activation. -/
  | activationPending
  deriving DecidableEq, Repr

public instance : ToJson HostBlockingReason where
  toJson reason :=
    let obj (kind : String) (fields : List (String × Json) := []) : Json :=
      Json.mkObj (("kind", Json.str kind) :: fields)
    match reason with
    | .slotHeld gen => obj "slotHeld" [("generation", toJson gen)]
    | .drainRequested allow => obj "drainRequested" [("allowDrain", toJson allow)]
    | .routeUnreachable => obj "routeUnreachable"
    | .gateClosed => obj "gateClosed"
    | .reopenDisabled live => obj "reopenDisabled" [("live", Json.str live.text)]
    | .instanceMismatch adm live => obj "instanceMismatch"
        [("admitted", Json.str adm.text), ("live", (live.map (Json.str ·.text)).getD Json.null)]
    | .directoryMissing => obj "directoryMissing"
    | .directoryDraining => obj "directoryDraining"
    | .directoryRouteMismatch => obj "directoryRouteMismatch"
    | .directoryInstanceMismatch w => obj "directoryInstanceMismatch" [("directoryWorker", Json.str w.text)]
    | .expectedWorkerUnconfirmed expected => obj "expectedWorkerUnconfirmed" [("expected", Json.str expected.text)]
    | .telemetryUnavailable detail => obj "telemetryUnavailable" [("detail", Json.str detail)]
    | .resourceThresholdExceeded metric obs thr unit => obj "resourceThresholdExceeded"
        [("metric", Json.str metric), ("observed", toJson obs), ("threshold", toJson thr), ("unit", Json.str unit)]
    | .activationPending => obj "activationPending"

/-- Pure host-member diagnostic over the observed launch gate, live probe, and
directory state. Empty iff the host is ready to serve new launches immediately. -/
@[expose] public def diagnoseHostMember (allowReopen allowDrain drainRequested : Bool)
    (admitted : Option WorkerInstance) (held : Bool) (generation : Nat)
    (live : Option WorkerInstance) (routeReachable : Bool)
    (directoryPresent directoryDraining directoryRouteMatches : Bool)
    (directoryWorker : Option WorkerInstance)
    (expectedWorker : Option WorkerInstance := none)
    (activationPending : Bool := false) : List HostBlockingReason :=
  let holdReasons := if held then [.slotHeld generation] else []
  let drainReasons := if drainRequested then [.drainRequested allowDrain] else []
  let routeReasons := if routeReachable then [] else [.routeUnreachable]
  let expectedReasons :=
    match expectedWorker with
    | none => []
    | some expected =>
      if live == some expected then [] else [.expectedWorkerUnconfirmed expected]
  let gateReasons :=
    match admitted, live with
    | none, some actor =>
      if allowReopen then [.gateClosed] else [.gateClosed, .reopenDisabled actor]
    | none, none => [.gateClosed]
    | some a, some actor =>
      if a == actor then [] else [.instanceMismatch a (some actor)]
    | some a, none => [.instanceMismatch a none]
  let dirReasons :=
    if !directoryPresent then [.directoryMissing]
    else
      (if directoryDraining then [.directoryDraining] else []) ++
      (if directoryRouteMatches then [] else [.directoryRouteMismatch]) ++
      (match admitted, directoryWorker with
       | some a, some dw => if a == dw then [] else [.directoryInstanceMismatch dw]
       | some _, none => [.directoryMissing]
       | none, _ => [])
  let actReasons := if activationPending then [.activationPending] else []
  holdReasons ++ drainReasons ++ routeReasons ++ expectedReasons ++ gateReasons ++ dirReasons ++ actReasons

end Hydra.Controller.WarmPool
