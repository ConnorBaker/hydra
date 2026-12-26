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
  toJson
    | .slotHeld gen => Json.mkObj [("kind", Json.str "slotHeld"), ("generation", toJson gen)]
    | .drainRequested allow =>
      Json.mkObj [("kind", Json.str "drainRequested"), ("allowDrain", toJson allow)]
    | .routeUnreachable => Json.mkObj [("kind", Json.str "routeUnreachable")]
    | .gateClosed => Json.mkObj [("kind", Json.str "gateClosed")]
    | .reopenDisabled live =>
      Json.mkObj [("kind", Json.str "reopenDisabled"), ("live", Json.str live.text)]
    | .instanceMismatch adm live =>
      Json.mkObj [
        ("kind", Json.str "instanceMismatch"),
        ("admitted", Json.str adm.text),
        ("live", match live with | some w => Json.str w.text | none => Json.null)
      ]
    | .directoryMissing => Json.mkObj [("kind", Json.str "directoryMissing")]
    | .directoryDraining => Json.mkObj [("kind", Json.str "directoryDraining")]
    | .directoryRouteMismatch => Json.mkObj [("kind", Json.str "directoryRouteMismatch")]
    | .directoryInstanceMismatch w =>
      Json.mkObj [("kind", Json.str "directoryInstanceMismatch"), ("directoryWorker", Json.str w.text)]
    | .expectedWorkerUnconfirmed expected =>
      Json.mkObj [("kind", Json.str "expectedWorkerUnconfirmed"), ("expected", Json.str expected.text)]
    | .telemetryUnavailable detail =>
      Json.mkObj [("kind", Json.str "telemetryUnavailable"), ("detail", Json.str detail)]
    | .resourceThresholdExceeded metric obs thr unit =>
      Json.mkObj [
        ("kind", Json.str "resourceThresholdExceeded"),
        ("metric", Json.str metric),
        ("observed", toJson obs),
        ("threshold", toJson thr),
        ("unit", Json.str unit)
      ]
    | .activationPending => Json.mkObj [("kind", Json.str "activationPending")]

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

/-- `diagnoseHostMember` returns no blocking reasons exactly when the host is
unheld, not draining, reachable, confirms any configured `expectedWorker`,
is admitted with the matching live instance, is advertised under a matching
non-draining directory entry, and has no pending activation barrier. -/
public theorem diagnoseHostMember_isEmpty_iff (allowReopen allowDrain drainRequested : Bool)
    (admitted : Option WorkerInstance) (held : Bool) (generation : Nat)
    (live : Option WorkerInstance) (routeReachable : Bool)
    (directoryPresent directoryDraining directoryRouteMatches : Bool)
    (directoryWorker : Option WorkerInstance)
    (expectedWorker : Option WorkerInstance := none)
    (activationPending : Bool := false) :
    (diagnoseHostMember allowReopen allowDrain drainRequested admitted held generation
        live routeReachable directoryPresent directoryDraining directoryRouteMatches
        directoryWorker expectedWorker activationPending).isEmpty = true ↔
      held = false ∧ drainRequested = false ∧ routeReachable = true ∧
      (∀ expected, expectedWorker = some expected → live = some expected) ∧
      (∃ a, admitted = some a ∧ live = some a ∧ directoryWorker = some a) ∧
      directoryPresent = true ∧ directoryDraining = false ∧ directoryRouteMatches = true ∧
      activationPending = false := by
  unfold diagnoseHostMember
  dsimp only
  have hHold : (if held then [HostBlockingReason.slotHeld generation] else []) = [] ↔ held = false := by
    cases held <;> simp
  have hDrain : (if drainRequested then [HostBlockingReason.drainRequested allowDrain] else []) = [] ↔ drainRequested = false := by
    cases drainRequested <;> simp
  have hRoute : (if routeReachable then [] else [HostBlockingReason.routeUnreachable]) = [] ↔ routeReachable = true := by
    cases routeReachable <;> simp
  have hAct : (if activationPending then [HostBlockingReason.activationPending] else []) = [] ↔ activationPending = false := by
    cases activationPending <;> simp
  have hExp : (match expectedWorker with
      | none => []
      | some expected =>
        if live == some expected then [] else [HostBlockingReason.expectedWorkerUnconfirmed expected]) = [] ↔
      ∀ expected, expectedWorker = some expected → live = some expected := by
    cases expectedWorker with
    | none => simp
    | some expected =>
      cases live with
      | none => simp
      | some actor => simp [beq_iff_eq]
  have hDir : ∀ (adm dw : Option WorkerInstance),
      (if !directoryPresent then [HostBlockingReason.directoryMissing]
      else
        (if directoryDraining then [.directoryDraining] else []) ++
        (if directoryRouteMatches then [] else [.directoryRouteMismatch]) ++
        (match adm, dw with
         | some a, some dw => if a == dw then [] else [.directoryInstanceMismatch dw]
         | some _, none => [.directoryMissing]
         | none, _ => [])) = [] ↔
      directoryPresent = true ∧ directoryDraining = false ∧ directoryRouteMatches = true ∧
      (∀ a, adm = some a → dw = some a) := by
    intro adm dw
    cases directoryPresent with
    | false => simp
    | true =>
      cases directoryDraining with
      | true => simp
      | false =>
        cases directoryRouteMatches with
        | false => simp
        | true =>
          cases adm with
          | none => simp
          | some a =>
            cases dw with
            | none => simp
            | some dw =>
              by_cases h : (a == dw) = true
              · simp [beq_iff_eq.mp h]
              · have hf : (a == dw) = false := Bool.eq_false_iff.mpr h
                have hne : a ≠ dw := fun heq => h (by simp [heq])
                simp [hf, Ne.symm hne]
  have hGate : (match admitted, live with
      | none, some actor =>
        if allowReopen then [HostBlockingReason.gateClosed] else [.gateClosed, .reopenDisabled actor]
      | none, none => [.gateClosed]
      | some a, some actor =>
        if a == actor then [] else [.instanceMismatch a (some actor)]
      | some a, none => [.instanceMismatch a none]) = [] ↔
      ∃ a, admitted = some a ∧ live = some a := by
    cases admitted with
    | none => cases live <;> cases allowReopen <;> simp
    | some a =>
      cases live with
      | none => simp
      | some actor =>
        by_cases h : (a == actor) = true
        · simp [beq_iff_eq.mp h]
        · have hf : (a == actor) = false := Bool.eq_false_iff.mpr h
          have hne : a ≠ actor := fun heq => h (by simp [heq])
          simp [hf, Ne.symm hne]
  rw [List.isEmpty_iff,
    List.append_eq_nil_iff, List.append_eq_nil_iff, List.append_eq_nil_iff,
    List.append_eq_nil_iff, List.append_eq_nil_iff, List.append_eq_nil_iff]
  exact ⟨
    fun ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ =>
      let ⟨a, ha, hl⟩ := hGate.mp h5
      let ⟨hdp, hdd, hdm, hdw⟩ := (hDir admitted directoryWorker).mp h6
      ⟨hHold.mp h1, hDrain.mp h2, hRoute.mp h3, hExp.mp h4, ⟨a, ha, hl, hdw a ha⟩, hdp, hdd, hdm, hAct.mp h7⟩,
    fun ⟨hh, hd, hr, he, ⟨a, ha, hl, hdw⟩, hdp, hdd, hdm, hact⟩ =>
      ⟨⟨⟨⟨⟨⟨hHold.mpr hh, hDrain.mpr hd⟩, hRoute.mpr hr⟩, hExp.mpr he⟩,
        hGate.mpr ⟨a, ha, hl⟩⟩,
        (hDir admitted directoryWorker).mpr ⟨hdp, hdd, hdm, fun a' ha' => by cases ha.symm.trans ha'; exact hdw⟩⟩,
        hAct.mpr hact⟩⟩

end Hydra.Controller.WarmPool
