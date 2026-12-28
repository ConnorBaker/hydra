module

public import HydraNixExecution.NixExecutionBoundary.Result
public import HydraNixExecutionRecovery.Boundary
public import HydraNixExecutionLaws.NativeResult
public import HydraNixLaws.Direct
public import HydraNixLaws.Realization
public import HydraStoreNixLaws.RealizationRefinement
public import HydraWorkerLaws.ExecutionAuthority.Launch
public import HydraWorkerLaws.ExecutionAuthority.Settlement
public import HydraWorkerLaws.ExecutionAuthority.Observation
public import HydraWorkerLaws.ExecutionAuthority.CompletionSession
public import HydraWorkerServer.Grpc
public import HydraWorkerServer.Grpc.Completion
public import HydraWorkerServerLaws.Grpc
public import HydraFoundationProof.WP
import HydraFoundationProof.Mutex
import HydraNixExecutionLaws.NixExecutionBoundary.Service
import all HydraNixExecution.NixExecutionBoundary.Core
import all HydraNixExecution.NixExecutionBoundary.Result
import all HydraNixExecutionRecovery.Boundary
import all HydraWorkerFilesystem.ExecutionBoundary
import all HydraWorker.ExecutionAuthority.Core
import all HydraWorker.ExecutionAuthority.Observation
import all HydraWorkerLaws.ExecutionAuthority.Launch
import all HydraWorkerLaws.ExecutionAuthority.Settlement
import all HydraWorkerLaws.ExecutionAuthority.CompletionSession
import all HydraWorkerServer.Grpc
import all HydraWorkerServerLaws.Grpc

/-! Attribution of the cold success branch and result payload refinement. -/

namespace Hydra.Agent.NixExecutionBoundary

open Lean Hydra.Completion Hydra.Agent.ExecutionAuthority Hydra.Agent.ExecutionBoundary Hydra.Agent.Recovery
open Hydra.Agent.Control (DispatchHandle Evidence)
open Hydra.Protocol.WorkerControl.ColdResult (Request)
open Hydra.Store.Realization (Bundle)
open Hydra.Agent.Grpc (InterpretedCompletion interpreted_completion interpret completeEvidenced)
open CompletionHistory Hydra.WP Std.WP

/-- A directory observation checks the full admission, not just the numeric
occurrence shared by grants with the same key and assignment. Records are
version 2 and carry the scope and grant. A bare marker has no result. -/
public def Recorded (dir : Boundary) (grant : DispatchHandle) (encoded : String) (s t : World) : Prop :=
  ∃ path a admission b bytes text record,
    dir.decisionFile grant s = .ok path a ∧ readIfPresent path a = .ok (some admission) b ∧
    readIfPresent (path.withExtension "quiescence") b = .ok (some bytes) t ∧
    String.fromUTF8? bytes = some text ∧ ((Json.parse text).bind fromJson?) = .ok (record : JoinedRecord) ∧
    admission = grant.admission.toUTF8 ∧ record.version = 2 ∧
    record.scope = dir.name ∧ record.admission.toUTF8 = admission ∧ record.result = some encoded

section
set_option experimental.vcgen true

/-- The terminal bytes were read alongside an admission for this exact
dispatch. No promise about the writer or the truth of its report follows. -/
public theorem recorded {dir : Boundary} {grant : DispatchHandle} {encoded : String}
    (ok : dir.recoverResult grant s = .ok (some encoded) t) : Recorded dir grant encoded s t := by
  apply Triple.of_ok ok; unfold Boundary.recoverResult Boundary.readJoined; vcgen; all_goals try contradiction
  subst_vars; simp only [Option.join, Option.bind_eq_bind, Option.bind_eq_some_iff, beq_iff_eq] at *
  obtain ⟨_, ⟨text, utf, record, data, check⟩, rfl⟩ := ‹∃ a, _›
  have parsedOk : (Json.parse text).bind fromJson? = .ok record := by
    cases h : (Json.parse text).bind (fromJson? (α := JoinedRecord)) <;> rw [h] at data <;> cases data; rfl
  split at check <;> try cases check
  rename_i checked; simp only [Bool.and_eq_true, beq_iff_eq] at checked
  refine ⟨_, _, _, _, _, text, record, ‹_›, ‹_›, ‹_›, utf, parsedOk, ‹_›,
    checked.1.1, checked.1.2, checked.2, Option.some.inj check⟩

end

end Hydra.Agent.NixExecutionBoundary
