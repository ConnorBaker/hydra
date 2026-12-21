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

/-- The named result comes from the same bundle accepted by the native
interpreter under the original selection. -/
public theorem Payload.check_recovers_bundle (payload : Payload) (selection : NixSelection)
    {evidence : Evidence} (recovered : payload.check selection = some evidence) :
    ∃ bundle, Agent.interpretRealization selection.target selection.storeDir selection.job selection.output
        payload.derivation payload.report = .ok bundle ∧
      bundle.derivationPath = evidence.derivationPath ∧
      bundle.outputs.toList = [(evidence.outputName, evidence.outputPath)] := by
  obtain ⟨bundle, interpreted, observed⟩ := Option.bind_eq_some_iff.mp recovered
  have accepted : Agent.interpretRealization selection.target selection.storeDir selection.job
      selection.output payload.derivation payload.report = .ok bundle := by
    cases replayed : Agent.interpretRealization selection.target selection.storeDir selection.job
        selection.output payload.derivation payload.report <;> simp_all [interpret, Except.toOption]
  exact ⟨bundle, accepted, NativeResult.evidenceOf_exact observed⟩
/-- The worker echo supplies the selected path in the target store and agrees
with any path fixed at admission. The origin needs separate evidence. -/
public theorem Payload.check_selection {payload : Payload} {s : NixSelection}
    {echo : Evidence} (ok : payload.check s = some echo) :
    echo.derivationPath = s.job.drvPath ∧ echo.outputName = s.output ∧
    Evaluator.Outputs.agrees s.job.outputs s.output echo.outputPath = true ∧
    ∃ bundle, payload.interpret s = some bundle ∧ bundle.client = s.target ∧
      bundle.storeDir = s.storeDir ∧
      bundle.interpretation.output s.job.drvPath s.output = some echo.outputPath := by
  obtain ⟨bundle, accepted, drv, outputs⟩ := Payload.check_recovers_bundle payload s ok
  obtain ⟨root, client, dir, path, single, agrees⟩ := interpretRealization_sound accepted
  simp [single] at outputs; obtain ⟨name, rfl⟩ := outputs; rw [← name]
  exact ⟨drv.symm.trans root, rfl, agrees, bundle, by simp [Payload.interpret, accepted, Except.toOption],
    client, dir, (bundle.interpretation_output_iff _ _ _).mpr ⟨root.symm, (Bundle.singleton_output_iff single _ _).mpr ⟨rfl, rfl⟩⟩⟩
/-- Two successful replays of the same selection admit a common interpretation
of their selected outputs exactly when they report the same path. This forgets
unselected siblings, provenance and artifact contents. -/
public theorem Payload.shared_iff {left right : Payload} {s : NixSelection}
    {x y : Evidence} (a : left.check s = some x) (b : right.check s = some y) :
    (∃ l r w, left.interpret s = some l ∧ right.interpret s = some r ∧
      l.interpretation.Extends w ∧ r.interpretation.Extends w) ↔ x.outputPath = y.outputPath := by
  obtain ⟨dx, nx, _, l, hl, _, _, lookL⟩ := Payload.check_selection a
  obtain ⟨dy, ny, _, r, hr, _, _, lookR⟩ := Payload.check_selection b
  constructor
  · rintro ⟨l', r', w, hl', hr', el, er⟩
    cases Option.some.inj (hl.symm.trans hl'); cases Option.some.inj (hr.symm.trans hr')
    exact Option.some.inj (((Interpretation.extends_iff _ _).mp el _ _ _ lookL).symm.trans
      ((Interpretation.extends_iff _ _).mp er _ _ _ lookR))
  · intro equal
    obtain ⟨first, seen, dl, ol⟩ := Payload.check_recovers_bundle left s a
    obtain ⟨second, read, dr, oright⟩ := Payload.check_recovers_bundle right s b
    refine ⟨first, second, first.interpretation, by simp [Payload.interpret, seen, Except.toOption],
      by simp [Payload.interpret, read, Except.toOption], (Interpretation.extends_iff _ _).mpr (fun _ _ _ h => h), ?_⟩
    rw [Interpretation.extends_iff]; intro d n p obs
    rw [second.interpretation_output_iff, Bundle.singleton_output_iff (Array.toList_inj.mp oright)] at obs
    rw [first.interpretation_output_iff, Bundle.singleton_output_iff (Array.toList_inj.mp ol)]
    simpa only [dl, dr, dx, dy, nx, ny, equal] using obs
/-- An evaluator literal suffices for agreement across successful replays. -/
public theorem Payload.literal_shared {left right : Payload} {s : NixSelection}
    {x y : Evidence} (a : left.check s = some x) (b : right.check s = some y)
    {p : String} (literal : Outputs.named s.job.outputs s.output = [some p]) :
    ∃ l r w, left.interpret s = some l ∧ right.interpret s = some r ∧
      l.interpretation.Extends w ∧ r.interpretation.Extends w := by
  have ax := (Payload.check_selection a).2.2.1; have by' := (Payload.check_selection b).2.2.1
  simp [Outputs.agrees, literal] at ax by'; exact (Payload.shared_iff a b).mpr (ax.symm.trans by')
/-- Instantiating the cold observation with the native checker identifies the
exact retained binding and work as well as the Nix bundle supplying the reply. -/
public theorem observed_nix_result {Binding Work : Type} [DecidableEq Binding] [DecidableEq Work]
    (read : Readback Binding Work Payload) (request : Request Binding Work)
    (resolve : Work → NixSelection) {phase : Phase} {evidence : Evidence}
    (observed : (read.observe request (·.interpret (resolve request.work))).map
      (fun reply => (reply.1, reply.2.bind NativeResult.evidenceOf)) = some (phase, some evidence)) :
    let selection := resolve request.work
    ∃ transcript bundle,
      read.phase = some phase ∧ read.claim = some request.binding ∧
      read.terminal = .joined (some transcript) ∧ transcript.binding = request.binding ∧
      transcript.work = request.work ∧
      Agent.interpretRealization selection.target selection.storeDir selection.job selection.output
        transcript.payload.derivation transcript.payload.report = .ok bundle ∧
      bundle.derivationPath = evidence.derivationPath ∧
      bundle.outputs.toList = [(evidence.outputName, evidence.outputPath)] := by
  let selection := resolve request.work; let check : Payload → Option Evidence := (·.check selection)
  obtain ⟨phaseRead, returned⟩ := (read.observed_success_iff request check phase evidence).mp
    ((read.observe_bind request (·.interpret selection) NativeResult.evidenceOf).symm.trans observed)
  obtain ⟨_, transcript, _, terminal, _, _, claim, binding, work, checked⟩ := (read.result_exact request check evidence).mp returned
  obtain ⟨bundle, interpreted, derivation, outputs⟩ := Payload.check_recovers_bundle _ selection checked
  exact ⟨transcript, bundle, phaseRead, claim, terminal, binding, work, interpreted, derivation, outputs⟩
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

/-- The occurrence alone cannot distinguish two different dispatches. -/
public theorem occurrence_alias (dir : Boundary) :
    let one : Binding := ⟨⟨17, 2⟩, ⟨1, 8, 3, "a"⟩⟩
    let other : Binding := ⟨one.key, ⟨2, 9, 3, "b"⟩⟩
    dir.identity one = dir.identity other ∧ one.dispatch.operation ≠ other.dispatch.operation ∧
      one.dispatch.claimant ≠ other.dispatch.claimant ∧ one.dispatch.descriptor ≠ other.dispatch.descriptor :=
  ⟨rfl, by decide, by decide, by decide⟩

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
/-- A protected result uses the same transcript check as the worker's
recovery callback after requiring the original ledger on the directory. -/
public theorem success_of_readProtected {directory expected} {id : ExecutionIdentity}
    (ok : readProtected directory expected resolve id h s = .ok (some bundle) t) :
    ∃ dir u v origin w x selected payload,
      Boundary.reopen directory s = .ok dir u ∧ dir.requireLedger (some expected) u = .ok () v ∧
      id = dir.identity ⟨h.key, h.dispatch⟩ ∧ dir.ledger v = .ok origin w ∧
      dir.recoverResult ⟨h.key, h.dispatch⟩ w = .ok (some (successRecord selected payload true)) x ∧
      resolve h.dispatch.descriptor x = .ok selected t ∧ supports selected = true ∧
      Agent.interpretRealization selected.target selected.storeDir selected.job selected.output
        payload.derivation payload.report = .ok bundle := by
  set_option experimental.vcgen true in (apply Triple.of_ok ok; unfold readProtected; vcgen); subst_vars
  obtain ⟨_, _, _, _, _, trace⟩ := recovered_join ‹recoverJoined _ _ _ _ _ _ = _›
  exact ⟨_, _, _, _, _, _, _, _, ‹Boundary.reopen _ _ = _›, ‹Boundary.requireLedger _ _ _ = _›, trace⟩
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
private theorem managed_handoff {launcher : Native} {original : Adapter}
    {initial : Recovery.Journal UInt64 UInt64 String} {c d : World}
    (source : launcher.RetirementRoute initial journal original) (started : launcher.start h c = .ok .started d) :
    ∃ u v, journal.claim h.key h.dispatch (original.identity h) u = .ok .acquired v ∧ launcher.Handoff h c u v d := by
  obtain ⟨u, v, claimed, posted⟩ := Worker.start_handoff started (by rw [Worker.Journaled, source.1]; rfl)
  exact ⟨u, v, by simpa [Worker.Acquired, source.2] using claimed, posted⟩
/-- An observed task submission and a successful cold completion. The
worker instances and cache histories may differ. The caller supplies the
shared managed journal, matching boundary identity and both completed
calls. Neither a temporal order nor a successful physical join follows
from the IO tokens. -/
public theorem taskless_completion {launcher : Native} {original : Adapter}
    {initial : Recovery.Journal UInt64 UInt64 String} {c d : World}
    {nix : System.FilePath} {echo : Evidence} {bytes : ByteArray} {result : Authorized.ResolveResult}
    (source : launcher.RetirementRoute initial journal original) (started : launcher.start h c = .ok .started d)
    (opened : openExecution config resolve protect a = .ok adapter b)
    (route : worker.RetirementRoute launches journal adapter)
    (preserved : original.identity h = adapter.identity h) (empty : Taskless worker h s)
    (returned : worker.complete h (fun reply => do
      let .ok output := reply | return none
      let receipt ← NativeResult.capture nix h echo output
      return receipt.map fun attested => .succeeded attested.encode) s =
        .ok (.proposed (.succeeded bytes) (.ok result)) t)
    (accepted : result = .committed ∨ result = .alreadyCommitted) :
    (∃ u v, journal.claim h.key h.dispatch (adapter.identity h) u = .ok .acquired v ∧ launcher.Handoff h c u v d) ∧
    ∃ (receipt : NativeResult.Receipt h), ∃ phase output z y i j,
      receipt.result.evidence = echo ∧ bytes = receipt.encode ∧
      worker.observe h s = .ok (some ⟨phase, some (.ok output)⟩) i ∧ worker.AtSample h s z y ∧
      Readback config resolve protect b journal h (adapter.identity h) output y i ∧
      output.derivationPath = echo.derivationPath ∧ output.outputs.toList = [(echo.outputName, echo.outputPath)] ∧
      NativeResult.capture nix h echo output i = .ok (some receipt) j ∧
      worker.Guard h (.succeeded bytes) result j t ∧ (result = .committed ∨ result = .alreadyCommitted) := by
  refine ⟨let ⟨u, v, claimed, posted⟩ := managed_handoff source started; ⟨u, v, preserved ▸ claimed, posted⟩, ?_⟩
  obtain ⟨receipt, echoOk, decision, phase, output, i, j, observed, _, evidence, capture, guard⟩ :=
    Hydra.Agent.Grpc.Completion.fresh_proposal returned
  obtain ⟨z, y, sample, got⟩ := recovered empty observed
  obtain ⟨derivation, path⟩ := NativeResult.evidenceOf_exact evidence; cases decision
  exact ⟨receipt, phase, output, z, y, i, j, echoOk, rfl, observed, sample, readback opened route got,
    derivation, path, capture, guard, accepted⟩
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
/-- Losing the row makes a positive read before a fresh claim possible,
even if the two observations agree on the full execution identity. -/
public theorem reset_reacquires (p : ManagedPermission) :
    ∃ row : Nat → Option ManagedPermission, row 0 = some p ∧ row 1 = none ∧ row 2 = some p ∧
      ¬ ∃ history : ClaimHistory, history.row = row := by
  refine ⟨fun n => if n = 1 then none else some p, rfl, rfl, rfl, fun ⟨history, row⟩ => ?_⟩
  obtain ⟨q, next, _⟩ := history.retains 0 p (by rw [row]; rfl); cases row ▸ next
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
/-- The fresh launch claim precedes the taskless completion's permission
read and identifies its boundary. This supplies the identity premise of
taskless_completion. It orders neither handler returns nor physical work. -/
public theorem ordered_taskless_completion {launcher : Native} {original : Adapter}
    {initial : Recovery.Journal UInt64 UInt64 String} {c d : World}
    {nix : System.FilePath} {echo : Evidence} {bytes : ByteArray}
    {result : Authorized.ResolveResult} {history : ClaimHistory} {i j : Nat}
    (source : launcher.RetirementRoute initial journal original) (started : launcher.start h c = .ok .started d)
    (opened : openExecution config resolve protect a = .ok adapter b)
    (route : worker.RetirementRoute launches journal adapter) (empty : Taskless worker h s)
    (returned : worker.complete h (fun reply => do
      let .ok output := reply | return none
      let receipt ← NativeResult.capture nix h echo output
      return receipt.map fun attested => .succeeded attested.encode) s =
        .ok (.proposed (.succeeded bytes) (.ok result)) t)
    (cuts : history.Reflects journal h launcher c d original worker s i j) :
    i < j ∧ original.identity h = adapter.identity h ∧ history.Fresh i (original.identity h) ∧
      ∃ p output z y x r, history.row j = some p ∧ p.identity = adapter.identity h ∧
        worker.AtSample h s z y ∧ journal.read h.key h.dispatch y = .ok (some p) x ∧
        Readback config resolve protect b journal h (adapter.identity h) output y r := by
  obtain ⟨u, v, claimed, posted⟩ := managed_handoff source started; have fresh := cuts.claim u v claimed posted
  obtain ⟨_, _, _, _, output, r, _, observed, _⟩ := Hydra.Agent.Grpc.Completion.fresh_proposal returned
  obtain ⟨z, y, sample, got⟩ := recovered empty observed
  obtain ⟨_, _, p, x, _, _, _, _, _, _, read, same, _⟩ := readback opened route got
  obtain ⟨lt, identity⟩ := fresh.before (cuts.read z y p x sample read)
  exact ⟨lt, identity.trans same, fresh, p, output, z, y, x, r, cuts.read z y p x sample read,
    same, sample, read, readback opened route got⟩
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
/-- The initial permission supplies a quiet reference. The later read
checks the same execution identity and recovers a checked bundle. -/
public theorem retired_readback {serving : Worker UInt64 UInt64 String Bundle}
    {winner : Key → IO (Option (GrantRecovery.Dispatch UInt64 UInt64 String))} {phase : WorkerExecution.Phase}
    (opened : openExecution config resolve protect a = .ok adapter b)
    (route : serving.RetirementRoute launches journal adapter) (fresh : FreshAttachment serving h)
    (observed : serving.observeRetired winner h s = .ok (some ⟨phase, some (.ok bundle)⟩) t) :
    phase = .quiescent ∧ ∃ v w x z ref y,
      FallbackSample serving h s v z y ∧ winner h.key v = .ok (some h.dispatch) w ∧
      launches.read h.key h.dispatch w = .ok .retiredClaimed x ∧
      journal.read h.key h.dispatch x = .ok (some ⟨adapter.identity h, some ref⟩) z ∧
      Readback config resolve protect b journal h (adapter.identity h) bundle y t := by
  obtain ⟨⟨j, m, l, v, w, x, z, claim, entries, u, managed, launch, verify, won, retired,
    read, matched, quiet, created, obs⟩, _⟩ := Worker.observeRetired_source observed
  cases launch.symm.trans route.1; cases managed.symm.trans route.2
  obtain ⟨k, y, row, check, seen, same, why⟩ := Worker.recover_or_local obs
  have actual := congrArg ST.Out.val seen; obtain ⟨rows, i, entry, arr, found, _⟩ := Worker.local_read actual
  have mem := (Worker.member found).1; rw [← arr] at found
  rw [arr.symm.trans (fresh entries z u k created check)] at mem; simp at mem; subst entry; cases Worker.get_row found actual
  rcases why with ⟨impossible, _⟩ | ⟨_, saved⟩
  · simp only [Entry.observe, BaseIO.bind_eq, BaseIO.pure_eq] at impossible; cases impossible
  obtain ⟨id, _ | ref⟩ := claim; · contradiction
  dsimp only at matched; subst id; simp only [Entry.observe, BaseIO.bind_eq, BaseIO.pure_eq] at same
  exact ⟨same.symm, v, w, x, z, ref, y, ⟨verify, entries, u, _, created, k, check, rfl, congrArg ST.Out.state seen⟩,
    won, retired, read, readback opened route saved⟩
end
section
variable {worker : Native} {h : DispatchHandle} {echo : Evidence} {s t : World}
    {nix : System.FilePath} {read : Reader}
/-- A terminal read binds the replay reply to the full original dispatch,
the named evidence and the actual end of that read. This assumes a
successful round trip only for the one receipt under consideration. -/
public theorem replay_iff {receipt : NativeResult.Receipt h} {other : DispatchHandle} {finish : World}
    (decoded : NativeResult.read h receipt.encode = some receipt)
    (seen : read other.key s = .ok (.terminal (.succeeded receipt.encode)) t) :
    InterpretedCompletion worker read nix other echo .alreadyCommitted s finish ↔
      other = h ∧ echo = receipt.result.evidence ∧ finish = t := by
  constructor
  · intro returned; obtain ⟨got, same, branch⟩ := interpreted_completion returned (.inr rfl)
    rcases branch with ⟨_, historical, checked⟩ | ⟨_, _, observed, allowed, _⟩
    · have henc : receipt.encode = got.encode := Evidenced.Decision.succeeded.inj
        (Evidenced.Observation.terminal.inj (EST.Out.ok.inj (seen.symm.trans historical)).1)
      obtain ⟨binding, result⟩ := Hydra.Agent.Grpc.Completion.read_unique (henc ▸ checked) decoded
      exact ⟨binding, same.symm.trans (congrArg NativeResult.Result.evidence result),
        (EST.Out.ok.inj (seen.symm.trans historical)).2.symm⟩
    · rw [seen] at observed; cases observed; rcases allowed with h | h | h <;> cases h
  · rintro ⟨rfl, rfl, rfl⟩
    set_option experimental.vcgen true in (apply Triple.ok_of; unfold interpret completeEvidenced; vcgen) <;> simp_all
    exact False.elim (‹∀ r : NativeResult.Receipt other, ¬ _ = some r› _ ‹some _ = _›.symm)
/-- From the writer's interpreted request through a later historical
replay. The authority must explain this invocation's grant, guard and
later read in one history. The read immediately before the taskless
observation is supplied separately. Only the replay equivalence needs
the codec premise. A reply can be lost after the writer returns.
Physical origin, current store contents and settlement remain separate. -/
public theorem taskless_replay {config : Configuration} {resolve : String → IO NixSelection}
    {protect : Bool} {adapter : ManagedExecution UInt64 UInt64 String Store.Realization.Bundle}
    {launches : Recovery.Journal UInt64 UInt64 String} {journal : ManagedJournal UInt64 UInt64 String}
    {store : EvidenceStore UInt64 UInt64 String ByteArray} {cut : Ledger}
    {a b c d u e f : World} {answer : Evidenced.Observation ByteArray}
    (opened : openExecution config resolve protect a = .ok adapter b)
    (route : worker.RetirementRoute launches journal adapter) (uses : worker.UsesExecutionAt h store.execution)
    (issued : store.dispatch h.key c = .ok (some h.dispatch) d) (pending : store.read h.key s = .ok .pending u)
    (empty : Taskless worker h u) (committed : InterpretedCompletion worker store.read nix h echo .committed s t)
    (later : store.read h.key e = .ok answer f)
    (project : ∀ phase bundle v (receipt : NativeResult.Receipt h) w,
      worker.observe h u = .ok (some ⟨phase, some (.ok bundle)⟩) v →
      NativeResult.capture nix h echo bundle v = .ok (some receipt) w →
      Explains store h receipt.encode .committed answer c d w t e f cut) :
    ∃ (receipt : NativeResult.Receipt h), ∃ phase bundle z y v w,
      receipt.result.evidence = echo ∧ worker.observe h u = .ok (some ⟨phase, some (.ok bundle)⟩) v ∧
      worker.AtSample h u z y ∧ Readback config resolve protect b journal h (adapter.identity h) bundle y v ∧
      NativeResult.capture nix h echo bundle v = .ok (some receipt) w ∧
      store.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded receipt.encode) w = .ok .committed t ∧
      completed cut h.key = some (.completed h (.succeeded receipt.encode)) ∧
      answer = .terminal (.succeeded receipt.encode) ∧
      (NativeResult.read h receipt.encode = some receipt →
        ∀ (replacement : Native) bin (other : DispatchHandle) evidence finish, other.key = h.key →
          (InterpretedCompletion replacement store.read bin other evidence .alreadyCommitted e finish ↔
            other = h ∧ evidence = echo ∧ finish = f)) := by
  obtain ⟨receipt, same, branch⟩ := interpreted_completion committed (.inl rfl)
  rcases branch with ⟨impossible, _⟩ | ⟨_, _, seen, _, phase, bundle, v, w, obs, _, _, capture, guard⟩
  · cases impossible
  rw [pending] at seen; cases seen; obtain ⟨z, y, sample, got⟩ := recovered empty obs
  have resolved := guard.call_at uses
  obtain ⟨_, _, dispatch, steps, accepted, suffix, atRead⟩ := project phase bundle v receipt w obs capture issued resolved later
  obtain ⟨session, retained, _⟩ := CompletionHistory.confirmed dispatch steps (.inl accepted) suffix
  refine ⟨receipt, phase, bundle, z, y, v, w, same, obs, sample, readback opened route got,
    capture, resolved, session, atRead.symm.trans retained, fun decoded _ _ _ _ _ key => ?_⟩
  subst answer; rw [retained, ← key] at later; exact same ▸ replay_iff decoded later
/-- The terminal reader alone cannot identify which grant wrote the
receipt. A successor can commit bytes that decode under the old grant.
Replaying through the reader then succeeds while the old guard is stale. -/
public theorem replay_after_takeover (descriptor : String)
    (receipt : NativeResult.Receipt ⟨⟨42, 1⟩, ⟨7, 8, 0, descriptor⟩⟩)
    (decoded : NativeResult.read _ receipt.encode = some receipt)
    (replacement : Native) (bin : System.FilePath) (start : World) :
    let h : DispatchHandle := ⟨⟨42, 1⟩, ⟨7, 8, 0, descriptor⟩⟩
    let issued := (((Evidenced.State.empty : Ledger).reserve h.key).grant h.key 7 ⟨8, none, descriptor⟩).2
    let next := (issued.grant h.key 9 ⟨8, some 0, descriptor⟩).2
    let written := next.resolve h.key 8 1 (.succeeded receipt.encode)
    issued.authority.pendingDispatch h.key = some h.dispatch ∧ written.1 = .committed ∧
      (written.2.resolve h.key 8 0 (.succeeded receipt.encode)).1 = .stale ∧
      InterpretedCompletion replacement (fun k => pure (written.2.read k)) bin h
        receipt.result.evidence .alreadyCommitted start start := by
  intro h issued next written
  exact ⟨rfl, rfl, rfl, (replay_iff decoded (Triple.ok_of (Triple.pure _ fun _ hs => hs ▸ ⟨rfl, rfl⟩))).mpr ⟨rfl, rfl, rfl⟩⟩
/-- A managed Observe served after an ordinary miss returns the named
output of the retained transcript. The configured winner and journal
callbacks must still account for these reads in one protected history. -/
public theorem retired_observation {serving : Worker UInt64 UInt64 String Store.Realization.Bundle}
    {config : Configuration} {resolve : String → IO NixSelection} {protect : Bool}
    {adapter : ManagedExecution UInt64 UInt64 String Store.Realization.Bundle}
    {launches : Recovery.Journal UInt64 UInt64 String} {journal : ManagedJournal UInt64 UInt64 String}
    {winner : String → Key → IO (Option (GrantRecovery.Dispatch UInt64 UInt64 String))}
    {a b u : World} {scope : String} {snap : Control.Snapshot}
    (opened : openExecution config resolve protect a = .ok adapter b)
    (route : serving.RetirementRoute launches journal adapter) (fresh : FreshAttachment serving h)
    (miss : Hydra.Agent.Grpc.ordinaryControl serving ⟨h, .observe⟩ s = .ok (.observation none) u)
    (hit : Hydra.Agent.Grpc.managedControl serving winner scope ⟨h, .observe⟩ s = .ok (.observation (some snap)) t) :
    ∃ ev bundle v w x z ref y,
      snap = ⟨.quiescent, some (.ok ev)⟩ ∧
      serving.observeRetired (winner scope) h u = .ok (some ⟨.quiescent, some (.ok bundle)⟩) t ∧
      FallbackSample serving h u v z y ∧ winner scope h.key v = .ok (some h.dispatch) w ∧
      launches.read h.key h.dispatch w = .ok .retiredClaimed x ∧
      journal.read h.key h.dispatch x = .ok (some ⟨adapter.identity h, some ref⟩) z ∧
      Readback config resolve protect b journal h (adapter.identity h) bundle y t ∧
      bundle.derivationPath = ev.derivationPath ∧ bundle.outputs.toList = [(ev.outputName, ev.outputPath)] := by
  obtain ⟨⟨_, _⟩, bundle, ev, observed, same, evidence, rfl⟩ := Hydra.Agent.Grpc.managed_after_miss miss hit
  dsimp only at same; subst same
  obtain ⟨rfl, v, w, x, z, ref, y, sample, won, retired, permission, checked⟩ := retired_readback opened route fresh observed
  exact ⟨ev, bundle, v, w, x, z, ref, y, rfl, observed, sample, won, retired, permission, checked, NativeResult.evidenceOf_exact evidence⟩
end
end Hydra.Agent.NixExecutionBoundary
