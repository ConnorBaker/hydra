module

public import HydraNixExecutionRecovery.Boundary
public import HydraNixExecution.NixExecutionBoundary.Result
import HydraNixExecutionLaws.NativeResult
public import HydraWorkerLaws.ExecutionAuthority.Origin
public import HydraWorkerLaws.ExecutionAuthority.Retirement
public import HydraWorkerServer.Grpc.Completion
import HydraFoundationProof.WP
import HydraFoundationProof.Mutex
import all HydraNixExecutionRecovery.Boundary
import all HydraNixExecution.NixExecutionBoundary.Core
import all HydraNixExecution.NixExecutionBoundary.Result
import all HydraWorkerFilesystem.ExecutionBoundary
import all HydraWorker.ExecutionAuthority.Core
import all HydraWorkerLaws.ExecutionAuthority.Origin
import all HydraWorkerLaws.ExecutionAuthority.Retirement
import all HydraWorker.ExecutionAuthority.Observation
public import HydraWorkerLaws.ExecutionAuthority.Observation
public import HydraWorkerServerLaws.Grpc.Completion

/-! Attribution of the cold success branch. The launch and read share a
managed journal and the full grant. A submitted task, the retained record
and a later guarded receipt are separate observations. The deployment
still owes their chronology, writer provenance and physical accounting. -/

namespace Hydra.Agent.NixExecutionBoundary

open Lean Hydra.Completion Hydra.Agent.ExecutionAuthority Hydra.Agent.ExecutionBoundary
open Hydra.Agent.Recovery
open Hydra.Agent.Control (DispatchHandle Evidence)
open Hydra.Protocol.WorkerControl.ColdResult (Request)
open Hydra.Store.Realization (Bundle)
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Adapter" => ManagedExecution UInt64 UInt64 String Bundle
local notation "Native" => Worker UInt64 UInt64 String Bundle (Evidenced.Decision ByteArray)

private theorem eio_bind_ok {α β : Type} {x : IO α} {f : α → IO β}
    {b : β} {s t : Token} (ok : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok ok
  refine Triple.bind x f (fun a u => x s = .ok a u) ?_ ?_
  · refine Triple.intro fun u hu => ?_
    rw [EIO.wp_apply_eq]
    cases hxs : x u with
    | ok a u' => subst hu; exact hxs
    | error => trivial
  · intro a
    refine Triple.intro fun u ha => ?_
    rw [EIO.wp_apply_eq]
    cases hfa : f a u with
    | ok r v => intro hr hv; subst hr hv; exact ⟨a, u, ha, hfa⟩
    | error => trivial

private theorem eio_pure_ok {α : Type} {a b : α} {s t : Token}
    (ok : (pure a : IO α) s = .ok b t) : a = b ∧ s = t :=
  Triple.of_ok ok (Triple.pure a fun _ hs hr ht => ⟨hr, hs.symm.trans ht⟩)

private theorem st_pure {α : Type} (a : α) (s : Token) :
    (pure a : BaseIO α) s = .mk a s :=
  Triple.BaseIO_of (Triple.pure a fun _ hs => by subst hs; exact ⟨rfl, rfl⟩)

private theorem st_bind {α β : Type} (x : BaseIO α) (f : α → BaseIO β) (s : Token) :
    (x >>= f) s = f (x s).val (x s).state := by
  cases hx : x s with
  | mk a u =>
    cases hf : f a u with
    | mk b v =>
      apply Triple.BaseIO_of
      refine Triple.bind x f (fun a' u' => a' = a ∧ u' = u) ?_ ?_
      · refine Triple.intro fun s' hs' => ?_
        subst hs'; rw [BaseIO.wp_apply_eq, hx]; exact ⟨rfl, rfl⟩
      · intro a'
        refine Triple.intro fun u' ⟨ha, hu⟩ => ?_
        subst ha hu; rw [BaseIO.wp_apply_eq, hf]; exact ⟨rfl, rfl⟩

/-- The occurrence alone cannot distinguish two different dispatches. -/
public theorem occurrence_alias (dir : Boundary) :
    let one : Binding := ⟨⟨17, 2⟩, ⟨1, 8, 3, "a"⟩⟩
    let other : Binding := ⟨one.key, ⟨2, 9, 3, "b"⟩⟩
    dir.identity one = dir.identity other ∧
      one.dispatch.operation ≠ other.dispatch.operation ∧
      one.dispatch.claimant ≠ other.dispatch.claimant ∧
      one.dispatch.descriptor ≠ other.dispatch.descriptor :=
  ⟨rfl, by decide, by decide, by decide⟩

/-- A directory observation checks the full admission, not just the numeric
occurrence shared by grants with the same key and assignment. Both record
versions carry the scope and grant. A bare legacy marker has no result. -/
public def Recorded (dir : Boundary) (grant : Binding) (encoded : String)
    (s t : Token) : Prop :=
  ∃ path a admission b bytes text record,
    dir.decisionFile grant s = .ok path a ∧ readIfPresent path a = .ok (some admission) b ∧
    readIfPresent (path.withExtension "quiescence") b = .ok (some bytes) t ∧
    String.fromUTF8? bytes = some text ∧ ((Json.parse text).bind fromJson?) = .ok (record : JoinedRecord) ∧
    ((admission = (grant.record "admitted").toUTF8 ∧ record.version = 1) ∨
      (admission = grant.admission.toUTF8 ∧ record.version = 2)) ∧
    record.scope = dir.name ∧ record.admission.toUTF8 = admission ∧ record.result = some encoded

/-- The terminal bytes were read alongside an admission for this exact
dispatch. No promise about the writer or the truth of its report follows. -/
public theorem recorded {dir : Boundary} {grant : Binding} {encoded : String}
    (ok : dir.recoverResult grant s = .ok (some encoded) t) :
    Recorded dir grant encoded s t := by
  unfold Boundary.recoverResult at ok
  obtain ⟨path, u, file, rest⟩ := eio_bind_ok ok
  obtain ⟨admission, v, admitted, after⟩ := eio_bind_ok rest
  cases admission
  case none => have h := (eio_pure_ok after).1; cases h
  rename_i admission
  obtain ⟨retained, w, joined, done⟩ := eio_bind_ok after
  cases retained with
  | none => have h := (eio_pure_ok done).1; cases h
  | some retained =>
    obtain ⟨h1, rfl⟩ := eio_pure_ok done
    cases h1
    unfold Boundary.readJoined at joined
    split at joined
    case isFalse => have h := (eio_pure_ok joined).1; cases h
    rename_i grantOk
    obtain ⟨bytes, z, read, answer⟩ := eio_bind_ok joined
    cases bytes
    case none => have h := (eio_pure_ok answer).1; cases h
    rename_i bytes
    dsimp only at answer
    split at answer
    case isTrue => have h := (eio_pure_ok answer).1; cases h
    obtain ⟨result, rfl⟩ := eio_pure_ok answer
    obtain ⟨text, utf, parsed⟩ := Option.bind_eq_some_iff.mp result
    obtain ⟨record, data, branch⟩ := Option.bind_eq_some_iff.mp parsed
    have parsedOk : (Json.parse text).bind fromJson? = .ok record := by
      cases h : (Json.parse text).bind (fromJson? (α := JoinedRecord)) <;> rw [h] at data <;>
        cases data
      rfl
    simp only [Bool.or_eq_true, beq_iff_eq] at grantOk
    split at branch
    all_goals
      rename_i legacy
      split at branch
      case isFalse => cases branch
      rename_i checked
      simp only [Bool.and_eq_true, beq_iff_eq] at checked
      simp only [beq_iff_eq] at legacy
      refine ⟨path, u, admission, v, bytes, text, record, file, admitted, read, utf, parsedOk,
        ?_, checked.1.2, checked.2, Option.some.inj branch⟩
    · exact .inl ⟨legacy, checked.1.1⟩
    · exact .inr ⟨grantOk.resolve_left legacy, checked.1.1⟩

/-- The inner success bytes identify the work projection and payload.
The full grant comes from the outer lookup. -/
public def successRecord (selected : NixSelection) (payload : Result.Payload) (protect : Bool) : String :=
  Transcript.encode ⟨.ofSelection selected, payload.derivation, payload.report⟩ protect

private theorem decoded_success {encoded : String} {protect : Bool} {transcript : Transcript}
    (ok : decodeRetained encoded protect = some (.succeeded transcript)) :
    transcript.encode protect = encoded := by
  unfold decodeRetained at ok
  obtain ⟨json, _, rest⟩ := Option.bind_eq_some_iff.mp ok
  split at rest
  case' h_1 =>
    split at rest
    case isTrue =>
      rename_i same
      cases rest
      exact beq_iff_eq.mp same
  all_goals
    obtain ⟨_, _, branch⟩ := Option.bind_eq_some_iff.mp rest
    split at branch <;> cases branch

variable {config : Configuration} {resolve : String → IO NixSelection} {protect : Bool}
  {adapter : Adapter} {a b s t : Token} {h : DispatchHandle} {bundle : Bundle}

private theorem optionT_bind_some {α β : Type} {x : OptionT IO α} {k : α → OptionT IO β}
    {v : β} {s t : Token}
    (ok : (x >>= k).run s = .ok (some v) t) :
    ∃ a m, x.run s = .ok (some a) m ∧ (k a).run m = .ok (some v) t := by
  obtain ⟨res, m, hx, hk⟩ := eio_bind_ok ok
  cases res with
  | none => have h := (eio_pure_ok hk).1; cases h
  | some a => exact ⟨a, m, hx, hk⟩

private theorem optionT_lift_some {α : Type} {x : IO α} {a : α} {s t : Token}
    (ok : (OptionT.lift x).run s = .ok (some a) t) : x s = .ok a t := by
  obtain ⟨val, m, hx, hp⟩ := eio_bind_ok ok
  obtain ⟨hval, rfl⟩ := eio_pure_ok hp
  cases hval
  exact hx

private theorem optionT_guard_some {p : Prop} [Decidable p] {s t : Token}
    (ok : (guard p : OptionT IO Unit).run s = .ok (some ()) t) : p ∧ s = t := by
  by_cases hp : p
  · simp only [guard, hp, ↓reduceIte, pure, OptionT.pure, OptionT.mk, OptionT.run] at ok
    exact ⟨hp, (eio_pure_ok ok).2⟩
  · simp only [guard, hp, ↓reduceIte, failure, OptionT.fail, OptionT.mk, OptionT.run] at ok
    have hnone := (eio_pure_ok ok).1
    cases hnone

private theorem optionT_pure_some {α : Type} {o : Option α} {a : α} {s t : Token}
    (ok : (OptionT.mk (pure o) : OptionT IO α).run s = .ok (some a) t) :
    o = some a ∧ s = t := by
  obtain ⟨h1, rfl⟩ := eio_pure_ok ok
  exact ⟨h1, rfl⟩

private theorem recovered_join {dir : Boundary} {id : ExecutionIdentity}
    (ok : recoverJoined dir resolve protect id h s = .ok (some bundle) t) :
    ∃ origin w x selected payload,
      id = dir.identity ⟨h.key, h.dispatch⟩ ∧
      dir.ledger s = .ok origin w ∧
      dir.recoverResult ⟨h.key, h.dispatch⟩ w = .ok (some (successRecord selected payload protect)) x ∧
      resolve h.dispatch.descriptor x = .ok selected t ∧ supports selected = true ∧
      Agent.interpretRealization selected.target selected.storeDir selected.job selected.output
        payload.derivation payload.report = .ok bundle := by
  unfold recoverJoined at ok
  obtain ⟨_, s', g1, ok⟩ := optionT_bind_some ok
  obtain ⟨same, rfl⟩ := optionT_guard_some g1
  obtain ⟨_, w, hDiscard, ok⟩ := optionT_bind_some ok
  have checked := optionT_lift_some hDiscard
  obtain ⟨encoded, x, found, rest⟩ := optionT_bind_some ok
  obtain ⟨decodedVal, x', hDec, rest⟩ := optionT_bind_some rest
  obtain ⟨decoded, rfl⟩ := optionT_pure_some hDec
  cases decodedVal with
  | joinedFailure => have h := (eio_pure_ok rest).1; cases h
  | succeeded transcript =>
    obtain ⟨selected, y, hResolve, rest⟩ := optionT_bind_some rest
    have resolved := optionT_lift_some hResolve
    obtain ⟨_, y', g2, returned⟩ := optionT_bind_some rest
    obtain ⟨supported, rfl⟩ := optionT_guard_some g2
    obtain ⟨check, rfl⟩ := eio_pure_ok returned
    obtain ⟨_, work, interpreted⟩ := (Request.checkTranscript_exact ..).mp check
    obtain ⟨origin, z, ledger, ignored⟩ := eio_bind_ok checked
    obtain ⟨_, rfl⟩ := eio_pure_ok ignored
    refine ⟨origin, _, x, selected, ⟨transcript.derivation, transcript.report⟩,
      same, ledger, ?_, resolved, supported, ?_⟩
    · rw [← decoded_success decoded] at found
      change transcript.work = Work.ofSelection selected at work
      cases transcript
      simp only at work
      subst_vars
      exact found
    · unfold Result.Payload.interpret at interpreted
      cases accepted : Agent.interpretRealization selected.target selected.storeDir selected.job
          selected.output transcript.derivation transcript.report with
      | error => simp [accepted, Except.toOption] at interpreted
      | ok => simpa [accepted, Except.toOption] using interpreted

/-- Positive read by the callback installed by openExecution. -/
public theorem success_of_open {id : ExecutionIdentity} {recover}
    (opened : openExecution config resolve protect a = .ok adapter b)
    (installed : adapter.recoverResult = some recover)
    (ok : recover id h s = .ok (some bundle) t) :
    ∃ dir u origin w x selected payload,
      Boundary.reopen config.directory u = .ok dir b ∧
      id = dir.identity ⟨h.key, h.dispatch⟩ ∧
      dir.ledger s = .ok origin w ∧
      dir.recoverResult ⟨h.key, h.dispatch⟩ w = .ok (some (successRecord selected payload protect)) x ∧
      resolve h.dispatch.descriptor x = .ok selected t ∧ supports selected = true ∧
      Agent.interpretRealization selected.target selected.storeDir selected.job selected.output
        payload.derivation payload.report = .ok bundle := by
  unfold openExecution at opened
  obtain ⟨_, u, _, rest⟩ := eio_bind_ok opened
  obtain ⟨dir, v, reopened, done⟩ := eio_bind_ok rest
  obtain ⟨hd, rfl⟩ := eio_pure_ok done
  cases hd
  cases installed
  obtain ⟨origin, w, x, selected, payload, trace⟩ := recovered_join ok
  exact ⟨dir, u, origin, w, x, selected, payload, reopened, trace⟩

/-- A protected result uses the same transcript check as the worker's
recovery callback after requiring the original ledger on the directory. -/
public theorem success_of_readProtected {directory expected} {id : ExecutionIdentity}
    (ok : readProtected directory expected resolve id h s = .ok (some bundle) t) :
    ∃ dir u v origin w x selected payload,
      Boundary.reopen directory s = .ok dir u ∧
      dir.requireLedger (some expected) u = .ok () v ∧
      id = dir.identity ⟨h.key, h.dispatch⟩ ∧
      dir.ledger v = .ok origin w ∧
      dir.recoverResult ⟨h.key, h.dispatch⟩ w = .ok (some (successRecord selected payload true)) x ∧
      resolve h.dispatch.descriptor x = .ok selected t ∧ supports selected = true ∧
      Agent.interpretRealization selected.target selected.storeDir selected.job selected.output
        payload.derivation payload.report = .ok bundle := by
  unfold readProtected at ok
  obtain ⟨dir, u, reopened, ok⟩ := eio_bind_ok ok
  obtain ⟨⟨⟩, v, verified, ok⟩ := eio_bind_ok ok
  obtain ⟨origin, w, x, selected, payload, trace⟩ := recovered_join ok
  exact ⟨dir, u, v, origin, w, x, selected, payload, reopened, verified, trace⟩

variable {worker : Native} {launches : Recovery.Journal UInt64 UInt64 String}
    {journal : ManagedJournal UInt64 UInt64 String}

/-- The exact entry read by the completion's observation holds no local
task. This can occur when a worker recovers a managed binding. -/
public def Taskless (worker : Native) (h : DispatchHandle) (s : Token) : Prop :=
  ∃ x i row, worker.verify s = .ok () x ∧
    findExact (((Hydra.WP.Mutex.ref worker.entries).get : BaseIO _) (worker.entries.mutex.lock x).state).val h =
      some (i, row) ∧ row.action = none

private theorem recovered {phase : WorkerExecution.Phase}
    (empty : Taskless worker h s)
    (observed : worker.observe h s = .ok (some ⟨phase, some (.ok bundle)⟩) t) :
    ∃ z y, worker.AtSample h s z y ∧ worker.Recovered h bundle y t := by
  obtain ⟨x, y, localRow, checked, seen, _, why⟩ := Worker.recover_or_local observed
  rcases why with ⟨localSuccess, _⟩ | ⟨_, saved⟩
  · obtain ⟨_, _, row, verify, found, missing⟩ := empty
    rw [checked] at verify
    cases verify
    have same := Worker.get_row found (congrArg ST.Out.val seen)
    subst localRow
    simp [Entry.observe, missing, st_pure] at localSuccess
  · exact ⟨_, y, ⟨x, checked, rfl, congrArg ST.Out.state seen⟩, saved⟩

/-- A positive recovered result at the exact execution boundary.
The permission and lookup are observations, not a guarantee of the
physical origin or continued availability of the retained bytes. -/
@[expose] public def Readback (config : Configuration) (resolve : String → IO NixSelection)
    (protect : Bool) (b : Token) (journal : ManagedJournal UInt64 UInt64 String)
    (h : DispatchHandle) (id : ExecutionIdentity) (bundle : Bundle) (s t : Token) : Prop :=
  ∃ dir u permission v origin w x selected payload,
    Boundary.reopen config.directory u = .ok dir b ∧
    journal.read h.key h.dispatch s = .ok (some permission) v ∧
    permission.identity = id ∧ id = dir.identity ⟨h.key, h.dispatch⟩ ∧
    dir.ledger v = .ok origin w ∧
    dir.recoverResult ⟨h.key, h.dispatch⟩ w = .ok (some (successRecord selected payload protect)) x ∧
    Recorded dir ⟨h.key, h.dispatch⟩ (successRecord selected payload protect) w x ∧
    resolve h.dispatch.descriptor x = .ok selected t ∧ supports selected = true ∧
    Agent.interpretRealization selected.target selected.storeDir selected.job selected.output
      payload.derivation payload.report = .ok bundle

private theorem readback {Decision : Type} {worker : Worker UInt64 UInt64 String Bundle Decision}
    {u v : Token}
    (opened : openExecution config resolve protect a = .ok adapter b)
    (route : worker.RetirementRoute launches journal adapter)
    (saved : worker.Recovered h bundle u v) :
    Readback config resolve protect b journal h (adapter.identity h) bundle u v := by
  obtain ⟨j, m, recover, p, x, managed, configured, read, same, got⟩ := saved
  rw [route.2] at managed
  cases managed
  obtain ⟨dir, y, origin, w, z, selected, payload, reopened, identity, ledger, found, rest⟩ :=
    success_of_open opened configured got
  exact ⟨dir, y, p, x, origin, w, z, selected, payload, reopened, read, same, identity,
    ledger, found, recorded found, rest⟩

/-- An observed task submission and a successful cold completion. The
worker instances and cache histories may differ. The caller supplies the
shared managed journal, matching boundary identity and both completed
calls. Neither a temporal order nor a successful physical join follows
from the IO tokens. -/
public theorem taskless_completion {launcher : Native} {original : Adapter}
    {initial : Recovery.Journal UInt64 UInt64 String} {c d : Token}
    {nix : System.FilePath} {echo : Evidence} {bytes : ByteArray}
    {result : Authorized.ResolveResult}
    (source : launcher.RetirementRoute initial journal original)
    (started : launcher.start h c = .ok .started d)
    (opened : openExecution config resolve protect a = .ok adapter b)
    (route : worker.RetirementRoute launches journal adapter)
    (preserved : original.identity h = adapter.identity h)
    (empty : Taskless worker h s)
    (returned : worker.complete h (fun reply => do
      let .ok output := reply | return none
      let receipt ← NativeResult.capture nix h echo output
      return receipt.map fun attested => .succeeded attested.encode) s =
        .ok (.proposed (.succeeded bytes) (.ok result)) t)
    (accepted : result = .committed ∨ result = .alreadyCommitted) :
    (∃ u v, journal.claim h.key h.dispatch (adapter.identity h) u = .ok .acquired v ∧
      launcher.Handoff h c u v d) ∧
    ∃ (receipt : NativeResult.Receipt h), ∃ phase output z y i j,
      receipt.result.evidence = echo ∧ bytes = receipt.encode ∧
      worker.observe h s = .ok (some ⟨phase, some (.ok output)⟩) i ∧
      worker.AtSample h s z y ∧
      Readback config resolve protect b journal h (adapter.identity h) output y i ∧
      output.derivationPath = echo.derivationPath ∧
      output.outputs.toList = [(echo.outputName, echo.outputPath)] ∧
      NativeResult.capture nix h echo output i = .ok (some receipt) j ∧
      worker.Guard h (.succeeded bytes) result j t ∧
      (result = .committed ∨ result = .alreadyCommitted) := by
  constructor
  · have logged : launcher.Journaled := by rw [Worker.Journaled, source.1]; rfl
    obtain ⟨u, v, claimed, posted⟩ := Worker.start_handoff started logged
    unfold Worker.Acquired at claimed
    rw [source.2] at claimed
    exact ⟨u, v, preserved ▸ claimed, posted⟩
  obtain ⟨receipt, echoOk, decision, phase, output, i, j, observed, _, evidence, capture, guard⟩ :=
    Hydra.Agent.Grpc.Completion.fresh_proposal returned
  obtain ⟨z, y, sample, got⟩ := recovered empty observed
  obtain ⟨derivation, path⟩ := NativeResult.evidenceOf_exact evidence
  obtain rfl := Evidenced.Decision.succeeded.inj decision
  exact ⟨receipt, phase, output, z, y, i, j, echoOk, rfl, observed, sample, readback opened route got,
    derivation, path, capture, guard, accepted⟩

/-- Snapshots of one managed permission for the exact dispatch in one
authority history. Once present, the execution identity persists. A later
row can differ in quiescence evidence. Other transactions may intervene. -/
public structure ClaimHistory where
  /-- Permission for the exact dispatch at each authority transaction cut. -/
  row : Nat → Option ManagedPermission
  /-- A later cut retains a permission with the same execution identity. -/
  retains : ∀ n p, row n = some p →
    ∃ q, row (n + 1) = some q ∧ q.identity = p.identity

/-- A successful acquisition fills an empty slot in one transition. -/
public def ClaimHistory.Fresh (history : ClaimHistory) (i : Nat) (id : ExecutionIdentity) : Prop :=
  history.row i = none ∧ ∃ p, history.row (i + 1) = some p ∧ p.identity = id

private theorem ClaimHistory.later (history : ClaimHistory) {i j : Nat} {p : ManagedPermission}
    (present : history.row i = some p) (le : i ≤ j) :
    ∃ q, history.row j = some q ∧ q.identity = p.identity := by
  induction le with
  | refl => exact ⟨p, present, rfl⟩
  | step _ ih =>
    obtain ⟨q, row, same⟩ := ih
    obtain ⟨r, next, kept⟩ := history.retains _ q row
    exact ⟨r, next, kept.trans same⟩

/-- Any positive sample follows the fresh claim, including a sample with
retirement evidence. No initial emptiness assumption is needed. -/
public theorem ClaimHistory.Fresh.before {history : ClaimHistory} {i j : Nat}
    {id : ExecutionIdentity} {p : ManagedPermission}
    (fresh : history.Fresh i id) (present : history.row j = some p) :
    i < j ∧ id = p.identity := by
  obtain ⟨empty, q, row, same⟩ := fresh
  rcases Nat.lt_or_ge i j with lt | ge
  · obtain ⟨r, read, kept⟩ := history.later row lt
    rw [present] at read
    cases read
    exact ⟨lt, (kept.trans same).symm⟩
  · obtain ⟨_, conflict, _⟩ := history.later present ge
    rw [empty] at conflict
    cases conflict

/-- Uniqueness of the transaction position. Counting invocations also
requires that distinct committing calls have distinct positions. -/
public theorem ClaimHistory.Fresh.unique {history : ClaimHistory} {i k : Nat}
    {id other : ExecutionIdentity}
    (fresh : history.Fresh i id) (another : history.Fresh k other) :
    i = k ∧ id = other := by
  obtain ⟨a, ar, _⟩ := fresh.2
  obtain ⟨b, br, bi⟩ := another.2
  obtain ⟨less, same⟩ := fresh.before br
  have back := (another.before ar).1
  exact ⟨Nat.le_antisymm (Nat.le_of_lt_succ less) (Nat.le_of_lt_succ back), same.trans bi⟩

/-- Losing the row makes a positive read before a fresh claim possible,
even if the two observations agree on the full execution identity. -/
public theorem reset_reacquires (p : ManagedPermission) :
    ∃ row : Nat → Option ManagedPermission,
      row 0 = some p ∧ row 1 = none ∧ row 2 = some p ∧
      ¬ ∃ history : ClaimHistory, history.row = row := by
  refine ⟨fun n => if n = 1 then none else some p, rfl, rfl, rfl, ?_⟩
  rintro ⟨history, row⟩
  obtain ⟨q, next, _⟩ := history.retains 0 p (by rw [row]; rfl)
  rw [row] at next
  cases next

/-- The deployment places the actual claim and permission read at cuts
of one history for this journal and full grant. These positions refer
to transactions inside the invocations, not to replies or IO tokens. -/
public structure ClaimHistory.Reflects (history : ClaimHistory)
    (journal : ManagedJournal UInt64 UInt64 String) (h : DispatchHandle)
    (launcher : Native) (c d : Token) (original : Adapter)
    (worker : Native) (s : Token) (i j : Nat) : Prop where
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
    {initial : Recovery.Journal UInt64 UInt64 String} {c d : Token}
    {nix : System.FilePath} {echo : Evidence} {bytes : ByteArray}
    {result : Authorized.ResolveResult} {history : ClaimHistory} {i j : Nat}
    (source : launcher.RetirementRoute initial journal original)
    (started : launcher.start h c = .ok .started d)
    (opened : openExecution config resolve protect a = .ok adapter b)
    (route : worker.RetirementRoute launches journal adapter)
    (empty : Taskless worker h s)
    (returned : worker.complete h (fun reply => do
      let .ok output := reply | return none
      let receipt ← NativeResult.capture nix h echo output
      return receipt.map fun attested => .succeeded attested.encode) s =
        .ok (.proposed (.succeeded bytes) (.ok result)) t)
    (cuts : history.Reflects journal h launcher c d original worker s i j) :
    i < j ∧ original.identity h = adapter.identity h ∧
      history.Fresh i (original.identity h) ∧
      ∃ p output z y x r, history.row j = some p ∧ p.identity = adapter.identity h ∧
        worker.AtSample h s z y ∧ journal.read h.key h.dispatch y = .ok (some p) x ∧
        Readback config resolve protect b journal h (adapter.identity h) output y r := by
  have logged : launcher.Journaled := by rw [Worker.Journaled, source.1]; rfl
  obtain ⟨u, v, claimed, posted⟩ := Worker.start_handoff started logged
  unfold Worker.Acquired at claimed
  rw [source.2] at claimed
  have fresh := cuts.claim u v claimed posted
  obtain ⟨_, _, _, _, output, r, _, observed, _⟩ := Hydra.Agent.Grpc.Completion.fresh_proposal returned
  obtain ⟨z, y, sample, got⟩ := recovered empty observed
  have saved := readback opened route got
  obtain ⟨_, _, p, x, _, _, _, _, _, _, read, same, _⟩ := saved
  have present := cuts.read z y p x sample read
  obtain ⟨lt, identity⟩ := fresh.before present
  exact ⟨lt, identity.trans same, fresh, p, output, z, y, x, r, present, same, sample, read,
    readback opened route got⟩

/-- The first locked read of this private attachment sees its initialized
row after worker verification. This requires fresh and isolated storage. -/
public def FreshAttachment (serving : Worker UInt64 UInt64 String Bundle)
    (h : DispatchHandle) : Prop :=
  ∀ (entries : Std.Mutex (Array (Entry UInt64 UInt64 String Bundle))) d u x,
    (Std.Mutex.new #[⟨h, .quiescent, none⟩] : IO _) d = .ok entries u →
    serving.verify u = .ok () x →
    (((Hydra.WP.Mutex.ref entries).get : BaseIO _) (entries.mutex.lock x).state).val = #[⟨h, .quiescent, none⟩]

/-- The fallback verifies its worker before the winner lookup and samples
a new private attachment between the two managed permission reads. -/
public def FallbackSample (serving : Worker UInt64 UInt64 String Bundle)
    (h : DispatchHandle) (s v z y : Token) : Prop :=
  serving.verify s = .ok () v ∧
  ∃ entries u point,
    (Std.Mutex.new #[⟨h, .quiescent, none⟩] : IO _) z = .ok entries u ∧
    ({ serving with entries } : Worker UInt64 UInt64 String Bundle).AtSample h u point y

/-- The initial permission supplies a quiet reference. The later read
checks the same execution identity and recovers a checked bundle. -/
public theorem retired_readback {serving : Worker UInt64 UInt64 String Bundle}
    {winner : Key → IO (Option (GrantRecovery.Dispatch UInt64 UInt64 String))}
    {phase : WorkerExecution.Phase}
    (opened : openExecution config resolve protect a = .ok adapter b)
    (route : serving.RetirementRoute launches journal adapter)
    (fresh : FreshAttachment serving h)
    (observed : serving.observeRetired winner h s = .ok (some ⟨phase, some (.ok bundle)⟩) t) :
    phase = .quiescent ∧ ∃ v w x z ref y,
      FallbackSample serving h s v z y ∧
      winner h.key v = .ok (some h.dispatch) w ∧
      launches.read h.key h.dispatch w = .ok .retiredClaimed x ∧
      journal.read h.key h.dispatch x = .ok (some ⟨adapter.identity h, some ref⟩) z ∧
      Readback config resolve protect b journal h (adapter.identity h) bundle y t := by
  obtain ⟨⟨j, m, l, v, w, x, z, claim, entries, u, managed, launch, verify, won, retired,
    read, matched, quiet, created, obs⟩, _⟩ := Worker.observeRetired_source observed
  rw [route.1] at launch
  cases launch
  rw [route.2] at managed
  cases managed
  obtain ⟨k, y, row, check, seen, same, why⟩ := Worker.recover_or_local obs
  have actual := congrArg ST.Out.val seen
  obtain ⟨rows, i, entry, arr, found, _⟩ := Worker.local_read actual
  have mem := (Worker.member found).1
  rw [← arr] at found
  have eq : rows = #[⟨h, .quiescent, none⟩] := arr.symm.trans (fresh entries z u k created check)
  rw [eq] at mem
  simp at mem
  subst entry
  have localRow := Worker.get_row found actual
  subst row
  rcases why with ⟨impossible, _⟩ | ⟨_, saved⟩
  · simp only [Entry.observe, st_bind, st_pure] at impossible
    cases impossible
  obtain ⟨id, _ | ref⟩ := claim
  · contradiction
  dsimp only at matched
  subst id
  simp only [Entry.observe, st_bind, st_pure] at same
  refine ⟨same.symm, v, w, x, z, ref, y, ?_, won, retired, read, readback opened route saved⟩
  exact ⟨verify, entries, u, _, created, k, check, rfl, congrArg ST.Out.state seen⟩

end Hydra.Agent.NixExecutionBoundary
