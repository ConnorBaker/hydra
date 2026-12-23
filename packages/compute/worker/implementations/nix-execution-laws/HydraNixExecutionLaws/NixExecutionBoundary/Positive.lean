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

/-! Attribution of the cold success branch, result payload refinement,
and historical replay. -/

namespace Hydra.Agent.NixExecutionBoundary.Result

open Hydra.Agent.ExecutionAuthority (NixSelection)
open Hydra.Protocol.WorkerControl (Evidence)
open Hydra.Protocol.WorkerControl.ColdResult (Readback Request)
open Hydra.Store.Realization (Bundle)
open Hydra.WorkerExecution (Phase)
open Hydra.Realization (Interpretation)
open Hydra.Evaluator

end Hydra.Agent.NixExecutionBoundary.Result

namespace Hydra.Agent.NixExecutionBoundary

open Lean Hydra.Completion Hydra.Agent.ExecutionAuthority Hydra.Agent.ExecutionBoundary Hydra.Agent.Recovery
open Hydra.Agent.Control (DispatchHandle Evidence)
open Hydra.Protocol.WorkerControl.ColdResult (Request)
open Hydra.Store.Realization (Bundle)
open Hydra.Agent.Grpc (InterpretedCompletion interpreted_completion interpret completeEvidenced)
open CompletionHistory Hydra.WP Std.WP

local notation "Adapter" => ManagedExecution UInt64 UInt64 String Bundle
local notation "Native" => Worker UInt64 UInt64 String Bundle (Evidenced.Decision ByteArray)
local notation "Reader" => Key → IO (Evidenced.Observation ByteArray)

/-- A directory observation checks the full admission, not just the numeric
occurrence shared by grants with the same key and assignment. Records are
version 2 and carry the scope and grant. A bare marker has no result. -/
public def Recorded (dir : Boundary) (grant : Binding) (encoded : String) (s t : World) : Prop :=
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
public theorem recorded {dir : Boundary} {grant : Binding} {encoded : String}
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

/-- The inner success bytes identify the work projection and payload.
The full grant comes from the outer lookup. -/
public def successRecord (selected : NixSelection) (payload : Result.Payload) (protect : Bool) : String :=
  Transcript.encode ⟨.ofSelection selected, payload.derivation, payload.report⟩ protect

variable {config : Configuration} {resolve : String → IO NixSelection} {protect : Bool}
  {adapter : Adapter} {a b s t : World} {h : DispatchHandle} {bundle : Bundle}

end

section
variable {worker : Native} {launches : Recovery.Journal UInt64 UInt64 String}
    {journal : ManagedJournal UInt64 UInt64 String}
/-- A positive recovered result at the exact execution boundary.
The permission and lookup are observations, not a guarantee of the
physical origin or continued availability of the retained bytes. -/
@[expose] public def Readback (config : Configuration) (resolve : String → IO NixSelection)
    (protect : Bool) (b : World) (journal : ManagedJournal UInt64 UInt64 String)
    (h : DispatchHandle) (id : ExecutionIdentity) (bundle : Bundle) (s t : World) : Prop :=
  ∃ dir u permission v origin w x selected payload,
    Boundary.reopen config.directory u = .ok dir b ∧ journal.read h.key h.dispatch s = .ok (some permission) v ∧
    permission.identity = id ∧ id = dir.identity ⟨h.key, h.dispatch⟩ ∧ dir.ledger v = .ok origin w ∧
    dir.recoverResult ⟨h.key, h.dispatch⟩ w = .ok (some (successRecord selected payload protect)) x ∧
    Recorded dir ⟨h.key, h.dispatch⟩ (successRecord selected payload protect) w x ∧
    resolve h.dispatch.descriptor x = .ok selected t ∧ supports selected = true ∧
    Agent.interpretRealization selected.target selected.storeDir selected.job selected.output
      payload.derivation payload.report = .ok bundle
/-- Snapshots of one managed permission for the exact dispatch in one
authority history. Once present, the execution identity persists. A later
row can differ in quiescence evidence. Other transactions may intervene. -/
public structure ClaimHistory where
  /-- Permission for the exact dispatch at each authority transaction cut. -/
  row : Nat → Option ManagedPermission
  /-- A later cut retains a permission with the same execution identity. -/
  retains : ∀ n p, row n = some p → ∃ q, row (n + 1) = some q ∧ q.identity = p.identity
/-- A successful acquisition fills an empty slot in one transition. -/
public def ClaimHistory.Fresh (history : ClaimHistory) (i : Nat) (id : ExecutionIdentity) : Prop :=
  history.row i = none ∧ ∃ p, history.row (i + 1) = some p ∧ p.identity = id
private theorem ClaimHistory.later (history : ClaimHistory) {i j : Nat} {p : ManagedPermission}
    (present : history.row i = some p) (le : i ≤ j) :
    ∃ q, history.row j = some q ∧ q.identity = p.identity := by
  induction le with
  | refl => exact ⟨p, present, rfl⟩
  | step _ ih => obtain ⟨q, row, same⟩ := ih; obtain ⟨r, next, kept⟩ := history.retains _ q row; exact ⟨r, next, kept.trans same⟩
/-- Any positive sample follows the fresh claim, including a sample with
retirement evidence. No initial emptiness assumption is needed. -/
public theorem ClaimHistory.Fresh.before {history : ClaimHistory} {i j : Nat}
    {id : ExecutionIdentity} {p : ManagedPermission}
    (fresh : history.Fresh i id) (present : history.row j = some p) : i < j ∧ id = p.identity := by
  obtain ⟨empty, q, row, same⟩ := fresh
  rcases Nat.lt_or_ge i j with lt | ge
  · obtain ⟨r, read, kept⟩ := history.later row lt; cases present ▸ read; exact ⟨lt, (kept.trans same).symm⟩
  · obtain ⟨_, conflict, _⟩ := history.later present ge; cases empty ▸ conflict
end
section
variable {worker : Native} {h : DispatchHandle} {echo : Evidence} {s t : World}
    {nix : System.FilePath} {read : Reader}
end
end Hydra.Agent.NixExecutionBoundary
