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
occurrence shared by grants with the same key and assignment. Both record
versions carry the scope and grant. A bare legacy marker has no result. -/
public def Recorded (dir : Boundary) (grant : Binding) (encoded : String) (s t : World) : Prop :=
  ∃ path a admission b bytes text record,
    dir.decisionFile grant s = .ok path a ∧ readIfPresent path a = .ok (some admission) b ∧
    readIfPresent (path.withExtension "quiescence") b = .ok (some bytes) t ∧
    String.fromUTF8? bytes = some text ∧ ((Json.parse text).bind fromJson?) = .ok (record : JoinedRecord) ∧
    ((admission = (grant.record "admitted").toUTF8 ∧ record.version = 1) ∨
      (admission = grant.admission.toUTF8 ∧ record.version = 2)) ∧
    record.scope = dir.name ∧ record.admission.toUTF8 = admission ∧ record.result = some encoded

section
set_option experimental.vcgen true

/-- The terminal bytes were read alongside an admission for this exact
dispatch. No promise about the writer or the truth of its report follows. -/
public theorem recorded {dir : Boundary} {grant : Binding} {encoded : String}
    (ok : dir.recoverResult grant s = .ok (some encoded) t) : Recorded dir grant encoded s t := by
  apply Triple.of_ok ok; unfold Boundary.recoverResult Boundary.readJoined; vcgen; all_goals try contradiction
  subst_vars; simp only [Option.join, Option.bind_eq_bind, Option.bind_eq_some_iff, Bool.or_eq_true, beq_iff_eq] at *
  obtain ⟨_, ⟨text, utf, record, data, check⟩, rfl⟩ := ‹∃ a, _›
  have parsedOk : (Json.parse text).bind fromJson? = .ok record := by
    cases h : (Json.parse text).bind (fromJson? (α := JoinedRecord)) <;> rw [h] at data <;> cases data; rfl
  split at check
  all_goals
    rename_i hleg; split at check <;> try cases check
    rename_i checked; simp only [Bool.and_eq_true, beq_iff_eq] at checked
    refine ⟨_, _, _, _, _, text, record, ‹_›, ‹_›, ‹_›, utf, parsedOk, ?_, checked.1.2, checked.2, Option.some.inj check⟩
  · exact .inl ⟨beq_iff_eq.mp hleg, checked.1.1⟩
  · exact .inr ⟨‹_ = true ∨ _›.resolve_left hleg, checked.1.1⟩

/-- The inner success bytes identify the work projection and payload.
The full grant comes from the outer lookup. -/
public def successRecord (selected : NixSelection) (payload : Result.Payload) (protect : Bool) : String :=
  Transcript.encode ⟨.ofSelection selected, payload.derivation, payload.report⟩ protect

private theorem decoded_success {encoded : String} {protect : Bool} {transcript : Transcript}
    (ok : decodeRetained encoded protect = some (.succeeded transcript)) : transcript.encode protect = encoded := by
  unfold decodeRetained at ok; obtain ⟨json, _, rest⟩ := Option.bind_eq_some_iff.mp ok
  split at rest
  case' h_1 => split at rest; case isTrue => rename_i same; cases rest; exact beq_iff_eq.mp same
  all_goals obtain ⟨_, _, branch⟩ := Option.bind_eq_some_iff.mp rest; split at branch <;> cases branch

variable {config : Configuration} {resolve : String → IO NixSelection} {protect : Bool}
  {adapter : Adapter} {a b s t : World} {h : DispatchHandle} {bundle : Bundle}

private theorem recovered_join {dir : Boundary} {id : ExecutionIdentity}
    (ok : recoverJoined dir resolve protect id h s = .ok (some bundle) t) :
    ∃ origin w x selected payload,
      id = dir.identity ⟨h.key, h.dispatch⟩ ∧ dir.ledger s = .ok origin w ∧
      dir.recoverResult ⟨h.key, h.dispatch⟩ w = .ok (some (successRecord selected payload protect)) x ∧
      resolve h.dispatch.descriptor x = .ok selected t ∧ supports selected = true ∧
      Agent.interpretRealization selected.target selected.storeDir selected.job selected.output
        payload.derivation payload.report = .ok bundle := by
  unfold recoverJoined at ok; apply Triple.of_OptionT_some ok; vcgen
  · obtain ⟨same, rfl⟩ := OptionT.guard_some (by assumption : (guard (id = dir.identity _) : OptionT IO Unit).run s = _)
    obtain ⟨origin, ledger⟩ := EIO.discard_ok (OptionT.lift_some (by assumption : (OptionT.lift (discard dir.ledger) : OptionT IO Unit).run _ = _))
    obtain ⟨decoded, rfl⟩ := OptionT.pure_some (by assumption : (OptionT.mk (pure (decodeRetained _ protect)) : OptionT IO _).run _ = _)
    have hResolve := OptionT.lift_some (by assumption : (OptionT.lift (resolve h.dispatch.descriptor) : OptionT IO _).run _ = _)
    obtain ⟨supported, rfl⟩ := OptionT.guard_some (by assumption : (guard (supports _ = true) : OptionT IO Unit).run _ = _)
    obtain ⟨check, rfl⟩ := OptionT.pure_some (by assumption : (OptionT.mk (pure (Request.checkTranscript _ _ _)) : OptionT IO _).run _ = _)
    subst_vars; obtain ⟨_, work, _⟩ := (Request.checkTranscript_exact ..).mp check
    have found : dir.recoverResult ⟨h.key, h.dispatch⟩ _ = .ok (some _) _ := (by assumption : (OptionT.mk (dir.recoverResult _) : OptionT IO _).run _ = _)
    rw [← decoded_success decoded] at found; cases ‹Transcript›; simp only at work; subst_vars
    refine ⟨origin, _, _, _, ⟨_, _⟩, rfl, ledger, found, hResolve, supported, ?_⟩
    cases h : Agent.interpretRealization selected.target selected.storeDir selected.job selected.output
        payload.derivation payload.report <;> simp_all [Result.Payload.interpret, Except.toOption]
  · exact (OptionT.fail_EIO_some_absurd ‹_›).elim

end

/-- Positive read by the callback installed by openExecution. -/
public theorem success_of_open {id : ExecutionIdentity} {recover}
    (opened : openExecution config resolve protect a = .ok adapter b)
    (installed : adapter.recoverResult = some recover) (ok : recover id h s = .ok (some bundle) t) :
    ∃ dir u origin w x selected payload,
      Boundary.reopen config.directory u = .ok dir b ∧ id = dir.identity ⟨h.key, h.dispatch⟩ ∧
      dir.ledger s = .ok origin w ∧
      dir.recoverResult ⟨h.key, h.dispatch⟩ w = .ok (some (successRecord selected payload protect)) x ∧
      resolve h.dispatch.descriptor x = .ok selected t ∧ supports selected = true ∧
      Agent.interpretRealization selected.target selected.storeDir selected.job selected.output
        payload.derivation payload.report = .ok bundle := by
  obtain ⟨dir, u, _, _, reopened, rfl⟩ := openExecution_ok opened; cases installed
  obtain ⟨_, _, _, _, _, trace⟩ := recovered_join ok; exact ⟨dir, u, _, _, _, _, _, reopened, trace⟩
section
variable {worker : Native} {launches : Recovery.Journal UInt64 UInt64 String}
    {journal : ManagedJournal UInt64 UInt64 String}
/-- The exact entry read by the completion's observation holds no local
task. This can occur when a worker recovers a managed binding. -/
public def Taskless (worker : Native) (h : DispatchHandle) (s : World) : Prop :=
  ∃ x i row, worker.verify s = .ok () x ∧
    findExact (((Hydra.WP.Mutex.ref worker.entries).get : BaseIO _) (worker.entries.mutex.lock x).state).val h =
      some (i, row) ∧ row.action = none
private theorem recovered {phase : WorkerExecution.Phase}
    (empty : Taskless worker h s) (observed : worker.observe h s = .ok (some ⟨phase, some (.ok bundle)⟩) t) :
    ∃ z y, worker.AtSample h s z y ∧ worker.Recovered h bundle y t := by
  obtain ⟨x, y, localRow, checked, seen, _, why⟩ := Worker.recover_or_local observed
  rcases why with ⟨localSuccess, _⟩ | ⟨_, saved⟩
  · obtain ⟨_, _, row, verify, found, missing⟩ := empty
    cases checked.symm.trans verify; have same := Worker.get_row found (congrArg ST.Out.val seen); subst localRow
    simp [Entry.observe, missing, BaseIO.pure_eq] at localSuccess
  · exact ⟨_, y, ⟨x, checked, rfl, congrArg ST.Out.state seen⟩, saved⟩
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
private theorem readback {Decision : Type} {worker : Worker UInt64 UInt64 String Bundle Decision} {u v : World}
    (opened : openExecution config resolve protect a = .ok adapter b)
    (route : worker.RetirementRoute launches journal adapter) (saved : worker.Recovered h bundle u v) :
    Readback config resolve protect b journal h (adapter.identity h) bundle u v := by
  obtain ⟨j, m, recover, p, x, managed, configured, read, same, got⟩ := saved; cases (route.2 ▸ managed)
  obtain ⟨dir, y, origin, w, z, selected, payload, reopened, id, ledger, found, rest⟩ := success_of_open opened configured got
  exact ⟨dir, y, p, x, origin, w, z, selected, payload, reopened, read, same, id, ledger, found, recorded found, rest⟩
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
/-- Uniqueness of the transaction position. Counting invocations also
requires that distinct committing calls have distinct positions. -/
public theorem ClaimHistory.Fresh.unique {history : ClaimHistory} {i k : Nat}
    {id other : ExecutionIdentity} (fresh : history.Fresh i id) (another : history.Fresh k other) :
    i = k ∧ id = other := by
  obtain ⟨a, ar, _⟩ := fresh.2; obtain ⟨b, br, bi⟩ := another.2
  obtain ⟨less, same⟩ := fresh.before br; have back := (another.before ar).1
  exact ⟨Nat.le_antisymm (Nat.le_of_lt_succ less) (Nat.le_of_lt_succ back), same.trans bi⟩
/-- The deployment places the actual claim and permission read at cuts
of one history for this journal and full grant. These positions refer
to transactions inside the invocations, not to replies or IO tokens. -/
public structure ClaimHistory.Reflects (history : ClaimHistory)
    (journal : ManagedJournal UInt64 UInt64 String) (h : DispatchHandle)
    (launcher : Native) (c d : World) (original : Adapter)
    (worker : Native) (s : World) (i j : Nat) : Prop where
  /-- The observed handoff acquires the permission at the indicated cut. -/
  claim : ∀ u v, journal.claim h.key h.dispatch (original.identity h) u = .ok .acquired v →
    launcher.Handoff h c u v d → history.Fresh i (original.identity h)
  /-- The observed read returns the permission at the indicated cut. -/
  read : ∀ z y p x, worker.AtSample h s z y →
    journal.read h.key h.dispatch y = .ok (some p) x → history.row j = some p
/-- The first locked read of this private attachment sees its initialized
row after worker verification. This requires fresh and isolated storage. -/
public def FreshAttachment (serving : Worker UInt64 UInt64 String Bundle) (h : DispatchHandle) : Prop :=
  ∀ (entries : Std.Mutex (Array (Entry UInt64 UInt64 String Bundle))) d u x,
    (Std.Mutex.new #[⟨h, .quiescent, none⟩] : IO _) d = .ok entries u → serving.verify u = .ok () x →
    (((Hydra.WP.Mutex.ref entries).get : BaseIO _) (entries.mutex.lock x).state).val = #[⟨h, .quiescent, none⟩]
/-- The fallback verifies its worker before the winner lookup and samples
a new private attachment between the two managed permission reads. -/
public def FallbackSample (serving : Worker UInt64 UInt64 String Bundle)
    (h : DispatchHandle) (s v z y : World) : Prop :=
  serving.verify s = .ok () v ∧ ∃ entries u point,
    (Std.Mutex.new #[⟨h, .quiescent, none⟩] : IO _) z = .ok entries u ∧
    ({ serving with entries } : Worker UInt64 UInt64 String Bundle).AtSample h u point y
end
section
variable {worker : Native} {h : DispatchHandle} {echo : Evidence} {s t : World}
    {nix : System.FilePath} {read : Reader}
end
end Hydra.Agent.NixExecutionBoundary
