module

public import HydraNixExecution.ExecutionAuthority
public import HydraNixExecution.NativeResult
public import HydraStore.RealizationObservations
public import HydraWorker.Protocol.WorkerControl.ColdResult

/-! Replay a retained Nix result under the original selection. The worker
uses the same evidence projection for freshly returned and recovered bundles. -/

namespace Hydra.Agent.NixExecutionBoundary.Result

open Hydra.Agent.ExecutionAuthority (NixSelection)
open Hydra.Protocol.WorkerControl (Evidence)
open Hydra.Protocol.WorkerControl.ColdResult (Readback Request)
open Hydra.Store.Realization (Bundle)
open Hydra.WorkerExecution (Phase)

/-- The original Nix derivation document and build report retained together. -/
public structure Payload where
  /-- The derivation document read by the original executor. -/
  derivation : String
  /-- The build report from the original execution. -/
  report : String

/-- Interpret the original result under this exact Nix work selection. -/
public def Payload.interpret (payload : Payload) (selection : NixSelection) : Option Bundle :=
  (Agent.interpretRealization selection.target selection.storeDir selection.job selection.output
    payload.derivation payload.report).toOption

/-- Project the historical, single-output evidence carried by the worker. -/
public def Payload.check (payload : Payload) (selection : NixSelection) : Option Evidence :=
  (payload.interpret selection).bind NativeResult.evidenceOf

end Hydra.Agent.NixExecutionBoundary.Result
