module

public import HydraElasticityPostgres.Managed.Worker
public import HydraWorkerLaws.ExecutionAuthority.Retirement
public import HydraWorkerLaws.ExecutionAuthority.Settlement
public import HydraWorkerLaws.ExecutionAuthority.Prelaunch
public import HydraWorker.ExecutionAuthority.Completion
public import HydraWorkerLaws.ExecutionAuthority.CompletionSession
public import HydraWorker.WorkerDispatch.Grant
public import HydraFoundationProof.WP
public import HydraWorkerLaws.ExecutionAuthority.Completion
public import HydraWorkerLaws.WorkerDispatch.Grant
import all HydraElasticityPostgres.Managed.Worker
import all HydraElasticityPostgres.Managed
import all HydraWorkerLaws.ExecutionAuthority.Launch
import all HydraWorkerLaws.ExecutionAuthority.Settlement
import all HydraWorker.ExecutionAuthority.Core
import all HydraWorker.ExecutionAuthority.Completion
import all HydraWorkerLaws.ExecutionAuthority.CompletionSession
import all HydraCompletionApi.EvidencedCompletion
import all HydraWorkerLaws.ExecutionAuthority.Prelaunch

/-! Opening, execution, settlement, and unanswered-completion laws for
Postgres-backed managed warm-pool supervisors. -/

namespace Hydra.Controller.WarmPool.Postgres.Managed

open Hydra.Agent Hydra.Agent.ExecutionAuthority Hydra.Completion
open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.NamedAuthority (Route)
open Hydra.Agent.ExecutionAuthority.CompletionHistory (completed)
open Hydra.WP Std.WP

set_option experimental.vcgen true

local notation "Decision" => Evidenced.Decision ByteArray

section Supervisor

variable {Output : Type} {route : Route} {actor : WorkerInstance} {opened : ScopedPool route}
    {boundary : ManagedExecution UInt64 UInt64 String Output}
    {supervisor : Supervisor route Output} {s t : World}

/-- The actor-specific maintenance port of this opening. Admission has a
different port, even when both are routed to the same writer. -/
public def ScopedPool.Backs (opened : ScopedPool route) (actor : WorkerInstance) (pool : Pool) : Prop :=
  opened.supervisorPool actor = pool

/-- Exact protected permission read immediately followed by the ledger call. -/
public def Resolved (pool : Pool) (h : DispatchHandle) (decision : Decision)
    (receipt : Authorized.ResolveResult) (p : Recovery.ManagedPermission) (s t : World) : Prop :=
  ∃ original u, pool.journal.managed = some original ∧
    original.read h.key h.dispatch s = .ok (some p) u ∧
    pool.store.resolve h.key h.dispatch.claimant h.dispatch.assignment decision u = .ok receipt t

/-- Both retirement cases permit invoking release. Neither establishes a
fresh physical attestation. -/
public def RetiredRelease (pool : Pool) (h : DispatchHandle) (s t : World) : Prop :=
  ∃ u, (pool.journal.read h.key h.dispatch s = .ok .retiredClaimed u ∨
        pool.journal.read h.key h.dispatch s = .ok .retiredUnused u) ∧
       pool.store.release h.key h.dispatch.assignment u = .ok true t

private theorem validated {dispatch : GrantRecovery.Dispatch UInt64 UInt64 String} {answer : Unit}
    (ok : requireClaimant route dispatch s = .ok answer t) :
    dispatch.claimant = route.claimant ∧ s = t := by
  apply Triple.of_ok ok; unfold requireClaimant; vcgen <;> simp_all

private theorem guarded_call {pool : Pool} {h : DispatchHandle} {d : Decision}
    {r : Authorized.ResolveResult} {managed original : Recovery.ManagedJournal UInt64 UInt64 String}
    (journal : pool.journal.managed = some original)
    (routed : managed.read = fun key dispatch => do
      requireClaimant route dispatch
      original.read key dispatch)
    (ok : (executionFor route pool managed h).resolve h.key h.dispatch.claimant
      h.dispatch.assignment d s = .ok r t) :
    h.dispatch.claimant = route.claimant ∧ ∃ p, Resolved pool h d r p s t := by
  apply Triple.of_ok ok; unfold executionFor; dsimp only; vcgen; all_goals try grind
  subst_vars
  obtain ⟨_, rfl⟩ := validated ‹requireClaimant _ _ _ = _›
  have read := ‹managed.read _ _ _ = _›; rw [routed] at read
  obtain ⟨_, _, c2, read⟩ := EIO.bind_ok read; obtain ⟨_, rfl⟩ := validated c2
  cases ‹Option Recovery.ManagedPermission›
  · simp at *
  · exact ⟨_, original, _, journal, read, ‹_›⟩

private theorem installed {lineage execution release launches}
    {worker : Agent.ExecutionAuthority.Worker UInt64 UInt64 String Output Decision}
    (ok : openManagedWorkerAt lineage execution release launches boundary s = .ok worker t)
    {managed} (someJournal : launches.managed = some managed) :
    worker.lineage = lineage ∧ worker.launches = some launches ∧
    worker.managed = some (managed, boundary) ∧ worker.release = release ∧
    worker.execute = fun h => boundary.execute (boundary.identity h) h := by
  apply Triple.of_ok ok; unfold openManagedWorkerAt; rw [someJournal]
  vcgen <;> subst_vars <;> rfl

/-- The full-handle execution guard with its underlying journal read,
including the path that returns an exception instead of a receipt. -/
public def InstalledGuard (route : Route) (pool : Pool) (h : DispatchHandle)
    (authority : Execution UInt64 UInt64 String Decision) : Prop :=
  ∃ original, ∃ managed : Recovery.ManagedJournal UInt64 UInt64 String, pool.journal.managed = some original ∧
    managed.read = (fun key dispatch => do
      requireClaimant route dispatch
      original.read key dispatch) ∧
    authority = executionFor route pool managed h

/-- Concrete callbacks of the installed worker, including its optional
preflight wrapper. The two ledger observations need no process-local cache. -/
public structure Effects (opened : ScopedPool route) (actor : WorkerInstance)
    (boundary : ManagedExecution UInt64 UInt64 String Output) (supervisor : Supervisor route Output)
    (pool : Pool) (release : DispatchHandle → IO Bool) : Prop where
  /-- Use this instance’s maintenance port. -/
  port : opened.Backs actor pool
  /-- Completion reads come from its store. -/
  read : supervisor.read = pool.store.read
  /-- Retain the native verifier behind the advertised history. -/
  verify : ∃ native, pool.store.lineage = some native ∧ supervisor.verify = native.verify
  /-- Expose the wire history to the control protocol. -/
  history : supervisor.worker.ledgerIdentity = some route.history
  /-- Only fresh starts require an acquired admission and a handoff. -/
  started : ∀ check h a b, (supervisor.worker.withLaunchCheck check).start h a = .ok .started b →
    ∃ u v, ∃ assigned : h.dispatch.claimant = route.claimant,
      opened.admission.claim actor ⟨h, assigned⟩ (boundary.identity h) u = .ok .acquired v ∧
      (supervisor.worker.withLaunchCheck check).Handoff h a u v b
  /-- A quiescent reply may reuse an already quiescent cache entry. -/
  confirmed : ∀ check h a b,
    (supervisor.worker.withLaunchCheck check).confirmQuiescence h a = .ok (some .quiescent) b →
    ∃ v phase, supervisor.worker.ConfirmationRead h a v phase ∧
      (phase = .quiescent ∨
       (h.dispatch.claimant = route.claimant ∧
        ∃ original p u, pool.journal.managed = some original ∧
          original.read h.key h.dispatch v = .ok (some p) u ∧ p.identity = boundary.identity h))
  /-- Identify the execution authority even for an unanswered attempt. -/
  installedGuard : ∀ check h, ∃ authority,
    (supervisor.worker.withLaunchCheck check).UsesExecutionAt h authority ∧
    InstalledGuard route pool h authority
  /-- A successful guard reads some permission before resolving. -/
  guarded : ∀ check h d r u v, (supervisor.worker.withLaunchCheck check).Guard h d r u v →
    h.dispatch.claimant = route.claimant ∧ ∃ p, Resolved pool h d r p u v
  /-- Recover the callback installed by the worker opening. -/
  callback : ∀ check h u v, (supervisor.worker.withLaunchCheck check).Released h u v →
    release h u = .ok true v
  /-- A positive callback result requires the exact retirement reread. -/
  released : ∀ h u v, release h u = .ok true v →
    h.dispatch.claimant = route.claimant ∧ RetiredRelease pool h u v

/-- Recover the actual opening, so generic managed-worker results apply to
these very callbacks. A successful Start goes through the admission port,
whereas completion and release use the actor's maintenance port. -/
public theorem ScopedPool.worker_opened
    (ok : opened.openWorker actor boundary s = .ok supervisor t) :
    ∃ pool lineage execution release launches,
      openManagedWorkerAt lineage execution release launches boundary s = .ok supervisor.worker t ∧
      Effects opened actor boundary supervisor pool release := by
  unfold ScopedPool.openWorker at ok
  cases trace : (opened.supervisorPool actor).store.lineage with
  | none => rw [trace] at ok; apply Triple.of_ok ok; vcgen
  | some native =>
    rw [trace] at ok
    cases journal : (opened.supervisorPool actor).journal.managed with
    | none => rw [journal] at ok; apply Triple.of_ok ok; vcgen
    | some original =>
      rw [journal] at ok; dsimp only at ok
      obtain ⟨worker, _, started, done⟩ := EIO.bind_ok ok
      obtain ⟨eqS, rfl⟩ := EIO.pure_ok done; cases eqS
      refine ⟨opened.supervisorPool actor, _, _, _, _, started, rfl, rfl,
        ⟨native, trace, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact congrArg (Option.map LedgerLineage.identity) (installed started rfl).1
      · intro check h a b start
        obtain ⟨_, log, owner, _, action⟩ := installed started rfl
        have launch : worker.ManagedLaunch _ _ boundary := ⟨log, owner, fun h => congrFun action h⟩
        obtain ⟨u, v, claim, posted⟩ := (launch.withLaunchCheck check).start start
        dsimp only at claim; split at claim
        · exact ⟨u, v, by assumption, claim, posted⟩
        · cases (EIO.pure_ok claim).1
      · intro check h a b confirm
        obtain ⟨_, log, owner, _, _⟩ := installed started rfl
        have retirement : (worker.withLaunchCheck check).RetirementRoute _ _ boundary := ⟨log, owner⟩
        obtain ⟨v, phase, seen, cached | ⟨p, u, read, same, _⟩⟩ := retirement.confirmed confirm
        · exact ⟨v, phase, seen, .inl cached⟩
        obtain ⟨_, _, checked, read⟩ := EIO.bind_ok read
        obtain ⟨assigned, rfl⟩ := validated checked
        exact ⟨v, phase, seen, .inr ⟨assigned, original, p, u, journal, read, same⟩⟩
      · intro check h
        exact ⟨_, (Worker.managed_uses_execution_at started h).withLaunchCheck check,
          original, _, journal, rfl, rfl⟩
      · intro check h d r u v guard
        exact guarded_call journal rfl (guard.call_at ((Worker.managed_uses_execution_at started h).withLaunchCheck check))
      · intro check h u v call
        obtain ⟨_, _, _, rel, _⟩ := installed started rfl
        simpa [Worker.Released, Worker.withLaunchCheck, rel] using call
      · intro h u v call
        apply Triple.of_ok call; vcgen; all_goals try grind
        all_goals
          subst_vars
          obtain ⟨assigned, rfl⟩ := validated ‹requireClaimant route h.dispatch u = _›
          first | exact assigned | exact ⟨_, .inl ‹_›, ‹_›⟩ | exact ⟨_, .inr ‹_›, ‹_›⟩

variable {pool : Pool} {release check : DispatchHandle → IO Bool} {h : DispatchHandle}
    {a b : World}

/-- Settlement with a positive release cannot bypass the retirement reread. -/
public theorem Effects.settled (effects : Effects opened actor boundary supervisor pool release)
    (ok : (supervisor.worker.withLaunchCheck check).settle h s = .ok (.settled true) t) :
    h.dispatch.claimant = route.claimant ∧ ∃ u v, RetiredRelease pool h u v := by
  obtain ⟨u, v, call, _⟩ := (Worker.settlement_effect ok).released_now (Confirmed := True)
  obtain ⟨assigned, released⟩ := effects.released h u v (effects.callback check h u v call)
  exact ⟨assigned, u, v, released⟩

/-- A different claimant cannot get a fresh action, even if a local cache
entry for the full handle exists. -/
public theorem Effects.wrong_claimant (effects : Effects opened actor boundary supervisor pool release)
    (other : h.dispatch.claimant ≠ route.claimant) :
    (supervisor.worker.withLaunchCheck check).start h s ≠ .ok .started t := by
  intro start; obtain ⟨_, _, assigned, _⟩ := effects.started check h s t start; exact other assigned

/-- Required continuity between two ports. For this full dispatch an
acquired occurrence is immutable across successful permission reads.
Neither equal route strings nor an affirmative presence test imply this. -/
public def ScopedPool.Retains (opened : ScopedPool route) (actor : WorkerInstance)
    (h : DispatchHandle) (replacement : Pool) : Prop :=
  ∀ (assigned : h.dispatch.claimant = route.claimant) id u v original p x y,
    opened.admission.claim actor ⟨h, assigned⟩ id u = .ok .acquired v →
    replacement.journal.managed = some original →
    original.read h.key h.dispatch x = .ok (some p) y → p.identity = id

variable {replacement : Pool} {nextRelease preflight : DispatchHandle → IO Bool}
    {reopened : ScopedPool route} {successor : WorkerInstance}
    {nextBoundary : ManagedExecution UInt64 UInt64 String Output}
    {next : Supervisor route Output}

/-- Two openings can have different actors, checks and caches. Outside
the cached case a positive confirmation ties the replacement boundary to
the exact occurrence used at the original, preflighted Start. -/
public theorem Effects.after_replacement
    (first : Effects opened actor boundary supervisor pool release)
    (second : Effects reopened successor nextBoundary next replacement nextRelease)
    (retained : opened.Retains actor h replacement)
    (start : (supervisor.worker.withLaunchCheck check).start h s = .ok .started t)
    (confirm : (next.worker.withLaunchCheck preflight).confirmQuiescence h a =
      .ok (some .quiescent) b) :
    ∃ l m n u v, ∃ assigned : h.dispatch.claimant = route.claimant,
      supervisor.worker.Probed h s l m ∧ check h m = .ok true n ∧ supervisor.worker.Rechecked h n u ∧
      opened.admission.claim actor ⟨h, assigned⟩ (boundary.identity h) u = .ok .acquired v ∧
      (supervisor.worker.withLaunchCheck check).Handoff h s u v t ∧
      ∃ x phase, next.worker.ConfirmationRead h a x phase ∧
        (phase = .quiescent ∨ (nextBoundary.identity h = boundary.identity h ∧
          ∃ original p y, replacement.journal.managed = some original ∧
            original.read h.key h.dispatch x = .ok (some p) y ∧ p.identity = boundary.identity h)) := by
  obtain ⟨u, v, assigned, claim, posted⟩ := first.started check h s t start
  obtain ⟨l, m, n, probe, checked, again⟩ := posted.checked
  obtain ⟨x, phase, seen, outcome⟩ := second.confirmed preflight h a b confirm
  refine ⟨l, m, n, u, v, assigned, probe, checked, again, claim, posted, x, phase, seen, ?_⟩
  rcases outcome with cached | ⟨_, original, p, y, journal, read, same⟩
  · exact .inl cached
  · have id := retained assigned _ u v original p x y claim journal read
    exact .inr ⟨same.symm.trans id, original, p, y, journal, read, id⟩

/-- A shifted occurrence rules out a fresh confirmation. A cached reply
alone gives no permission read for this invocation. -/
public theorem Effects.shifted_occurrence
    (first : Effects opened actor boundary supervisor pool release)
    (second : Effects reopened successor nextBoundary next replacement nextRelease)
    (retained : opened.Retains actor h replacement)
    (start : (supervisor.worker.withLaunchCheck check).start h s = .ok .started t)
    (different : nextBoundary.identity h ≠ boundary.identity h)
    (confirm : (next.worker.withLaunchCheck preflight).confirmQuiescence h a =
      .ok (some .quiescent) b) :
    ∃ x, next.worker.ConfirmationRead h a x .quiescent := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, x, phase, seen, cached | ⟨same, _⟩⟩ :=
    first.after_replacement second retained start confirm
  · exact ⟨x, cached ▸ seen⟩
  · exact (different same).elim

/-- A successful proposal reports the exact resolve receipt, even when
the receipt does not denote a new commit. -/
public theorem Effects.proposed (effects : Effects opened actor boundary supervisor pool release)
    {classify : Except IO.Error Output → IO (Option Decision)} {decision receipt}
    (ok : (supervisor.worker.withLaunchCheck check).complete h classify s =
      .ok (.proposed decision (.ok receipt)) t) :
    h.dispatch.claimant = route.claimant ∧ ∃ reply u v p,
      classify reply u = .ok (some decision) v ∧ Resolved pool h decision receipt p v t := by
  obtain ⟨_, reply, u, v, _, _, _, classified, guard⟩ := Worker.complete_proposed ok
  obtain ⟨assigned, p, result⟩ := effects.guarded check h decision receipt v t guard
  exact ⟨assigned, reply, u, v, p, classified, result⟩

end Supervisor

section Completion

variable {Output : Type} {route : Route} {actor : WorkerInstance} {opened : ScopedPool route}
    {boundary : ManagedExecution UInt64 UInt64 String Output}
    {supervisor : Supervisor route Output} {pool : Pool} {release check : DispatchHandle → IO Bool}
    {h : DispatchHandle} {s t : World} {cause : IO.Error} {bytes : ByteArray}

/-- The error came from the store itself, immediately after the protected
permission read. This allows a failure before the writer sees any SQL. -/
public def Interrupted (pool : Pool) (h : DispatchHandle) (bytes : ByteArray)
    (cause : IO.Error) (s u t : World) : Prop :=
  ∃ journal p, pool.journal.managed = some journal ∧
    journal.read h.key h.dispatch s = .ok (some p) u ∧
    pool.store.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded bytes) u =
      .error cause t

/-- An unanswered guard need not reach the resolution callback at all. -/
public def BeforeResolve (pool : Pool) (h : DispatchHandle) (cause : IO.Error) (s t : World) : Prop :=
  ∃ journal, pool.journal.managed = some journal ∧
    (journal.read h.key h.dispatch s = .error cause t ∨
     journal.read h.key h.dispatch s = .ok none t ∧
       cause = IO.userError "missing managed claim for completion")

private theorem interrupted {authority} (installed : InstalledGuard route pool h authority)
    (assigned : h.dispatch.claimant = route.claimant)
    (call : authority.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded bytes) s =
      .error cause t) :
    BeforeResolve pool h cause s t ∨ ∃ u, Interrupted pool h bytes cause s u t := by
  obtain ⟨original, managed, journal, routed, rfl⟩ := installed
  apply Triple.of_error call
  simp only [executionFor, requireClaimant, assigned, ↓reduceIte, decide_true, BEq.rfl,
    Bool.and_self, routed, pure_bind]
  vcgen
  all_goals
    subst_vars
    try (cases ‹Option Recovery.ManagedPermission› <;> simp at *)
    first
    | exact .inl ⟨original, journal, .inl ‹_›⟩
    | exact .inl ⟨original, journal, .inr ⟨‹_›, rfl⟩⟩
    | exact .inr ⟨_, original, _, journal, ‹original.read _ _ _ = _›, by rwa [assigned]⟩

/-- A fresh Start actually read this dispatch from the maintenance store
before checking the launch policy and claiming the occurrence. -/
public theorem Effects.freshDispatch
    (effects : Effects opened actor boundary supervisor pool release)
    (start : (supervisor.worker.withLaunchCheck check).start h s = .ok .started t) :
    h.dispatch.claimant = route.claimant ∧ ∃ a b c,
      pool.store.dispatch h.key a = .ok (some h.dispatch) b ∧ check h b = .ok true c := by
  obtain ⟨_, _, assigned, _, posted⟩ := effects.started check h s t start
  obtain ⟨a, b, c, ⟨_, _, _, observed⟩, checked, _⟩ := posted.checked
  obtain ⟨_, uses, _, _, _, _, rfl⟩ := effects.installedGuard check h
  unfold Worker.UsesExecutionAt at uses; simp only [Worker.withLaunchCheck] at uses
  rw [uses] at observed
  have ⟨seen, read, found⟩ : ∃ seen, pool.store.dispatch h.key a = .ok seen b ∧
      seen.filter (· == h.dispatch) = some h.dispatch := by
    apply Triple.of_ok observed; unfold executionFor; dsimp only; vcgen
    obtain ⟨u, w, seen, hreq, read, found, hw⟩ : ∃ (u w : World), ∃ seen,
        requireClaimant route h.dispatch a = .ok () u ∧
        pool.store.dispatch h.key u = .ok seen w ∧
        seen.filter (· == h.dispatch) = some h.dispatch ∧ w = b :=
      ⟨_, _, _, by assumption, by assumption, by assumption, by assumption⟩
    obtain ⟨_, rfl⟩ := validated hreq; subst hw; exact ⟨seen, read, found⟩
  exact ⟨assigned, a, b, c, (Option.filter_eq_some_iff.mp found).1 ▸ read, checked⟩

variable {classify : Except IO.Error Output → IO (Option Decision)}

/-- Identify which callback produced the worker-visible error. The
permission read starts at the exact world returned by classification. -/
public theorem Effects.unanswered
    (effects : Effects opened actor boundary supervisor pool release)
    (assigned : h.dispatch.claimant = route.claimant)
    (call : (supervisor.worker.withLaunchCheck check).complete h classify s =
      .ok (.proposed (.succeeded bytes) (.error cause)) t) :
    ∃ reply x y, classify reply x = .ok (some (.succeeded bytes)) y ∧
      (BeforeResolve pool h cause y t ∨ ∃ u, Interrupted pool h bytes cause y u t) := by
  obtain ⟨authority, uses, installed⟩ := effects.installedGuard check h
  obtain ⟨_, reply, x, y, _, _, _, classified, failed⟩ := Worker.complete_attempt call
  exact ⟨reply, x, y, classified, interrupted installed assigned (failed authority uses)⟩

local notation "Cut" => CompletionHistory.Ledger
local notation "Steps" => Relation.ReflTransGen CompletionHistory.Step

/-- Adapter premise for this particular unanswered attempt. Attribute
the dispatch, failed resolve and subsequent replacement read to one
protected history. The writer independently establishes that this very
resolve committed, even though its callback returned an error. -/
public def CommittedCut (pool replacement : Pool) (h : DispatchHandle) (bytes : ByteArray)
    (cause : IO.Error) (answer : Evidenced.Observation ByteArray)
    (t e f : World) (after : Cut) : Prop :=
  ∀ a b u, pool.store.dispatch h.key a = .ok (some h.dispatch) b →
    pool.store.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded bytes) u =
      .error cause t →
    replacement.store.read h.key e = .ok answer f →
    ∃ first before : Cut, first.authority.pendingDispatch h.key = some h.dispatch ∧
      Steps first before ∧
      (before.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded bytes)).1 =
        .committed ∧
      Steps (before.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded bytes)).2 after ∧
      after.read h.key = answer

private theorem disagreement {after : Cut}
    (replay : after.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded bytes) =
      (.alreadyCommitted, after))
    (seen : after.read h.key = .terminal (.succeeded bytes))
    {other : ByteArray} (different : other ≠ bytes) :
    after.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded other) =
      (.conflict, after) := by
  apply after.resolve_conflicting_evidence _ _ _ _ seen different
  unfold Evidenced.State.resolve at replay
  dsimp only [Evidenced.Decision.status] at replay
  split at replay; · cases replay
  split at replay; · cases replay
  exact (Prod.mk.inj replay).1

variable {next : Supervisor route Output} {replacement : Pool} {successor : WorkerInstance}
    {reopened : ScopedPool route} {nextBoundary : ManagedExecution UInt64 UInt64 String Output}
    {nextRelease : DispatchHandle → IO Bool} {after : Cut} {e f l m : World}
    {answer : Evidenced.Observation ByteArray}

/-- Even a witnessed commit at the store cannot explain a prior journal
failure. Excluding that branch, the replacement recovers the entire
dispatch and decision. The same bytes replay, and every other success
conflicts at this cut without changing the history. -/
public theorem Effects.committed_unanswered
    (first : Effects opened actor boundary supervisor pool release)
    (second : Effects reopened successor nextBoundary next replacement nextRelease)
    (start : (supervisor.worker.withLaunchCheck check).start h l = .ok .started m)
    (call : (supervisor.worker.withLaunchCheck check).complete h classify s =
      .ok (.proposed (.succeeded bytes) (.error cause)) t)
    (read : next.read h.key e = .ok answer f)
    (ordered : CommittedCut pool replacement h bytes cause answer t e f after) :
    ∃ reply x y, classify reply x = .ok (some (.succeeded bytes)) y ∧
      (BeforeResolve pool h cause y t ∨
        ((∃ u, Interrupted pool h bytes cause y u t) ∧
         answer = .terminal (.succeeded bytes) ∧
         completed after h.key = some (.completed h (.succeeded bytes)) ∧
         after.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded bytes) =
           (.alreadyCommitted, after) ∧
         ∀ other, other ≠ bytes →
           after.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded other) =
             (.conflict, after))) := by
  obtain ⟨assigned, a, b, _, issued, _⟩ := first.freshDispatch start
  obtain ⟨reply, x, y, classified, result⟩ := first.unanswered assigned call
  refine ⟨reply, x, y, classified, result.imp_right ?_⟩
  rintro ⟨u, failed⟩
  refine ⟨⟨u, failed⟩, ?_⟩
  obtain ⟨_, _, _, _, lost⟩ := failed
  rw [second.read] at read
  obtain ⟨_, _, pending, prior, commit, suffix, observed⟩ := ordered a b u issued lost read
  obtain ⟨phase, seen, retry⟩ := CompletionHistory.confirmed pending prior (.inl commit) suffix
  exact ⟨observed.symm.trans seen, phase, retry, fun _ => disagreement retry seen⟩

/-- The completed projection identifies the original successful grant.
Its request also contains the prior assignment expectation, which is
absent from the dispatch. Reusing that request at the same protected
cut recovers the very same grant through the replacement's lookup. -/
public theorem recovered_at_cut {g : WorkerDispatch.Grant}
    (phase : completed after g.handle.key = some (.completed g.handle (.succeeded bytes)))
    (replacement : Pool) :
    ∃ request : GrantRecovery.Request UInt64 String,
      request.claimant = g.handle.dispatch.claimant ∧ request.descriptor = g.handle.dispatch.descriptor ∧
      after.authority.lookupGrantReceipt g.handle.key g.handle.dispatch.operation request =
        some (.recorded (.granted g.handle.dispatch.assignment)) ∧
      ∀ a b, replacement.store.lookupGrantReceipt g.handle.key g.handle.dispatch.operation request a =
        .ok (after.authority.lookupGrantReceipt g.handle.key g.handle.dispatch.operation request) b →
        WorkerDispatch.recover replacement.store
          ⟨g.handle.key, g.handle.dispatch.operation, request⟩ a = .ok (.granted g) b := by
  unfold completed at phase
  cases seen : after.read g.handle.key <;> simp only [seen] at phase <;> try contradiction
  cases latest : after.authority.latest g.handle.key with
  | none => simp [latest] at phase
  | some op =>
    rw [latest] at phase
    cases record : after.authority.records (g.handle.key, op) with
    | none => simp [record] at phase
    | some row =>
      cases result : row.receipt <;> simp [record, result, guard] at phase
      rename_i assignment; split at phase; case isFalse => contradiction
      have same := (Protocol.CompletionSession.Phase.completed.inj (Option.some.inj phase)).1
      have dispatch := congrArg (fun h : DispatchHandle => h.dispatch) same
      have retained := after.authority.lookupGrantReceipt_recorded _ _ _ _ record
      rw [result] at retained
      refine ⟨row.request, by rw [← dispatch], by rw [← dispatch], by rw [← dispatch]; exact retained,
        fun a b lookup => ?_⟩
      rw [← dispatch, retained] at lookup; rw [← dispatch]
      exact (WorkerDispatch.recover_iff ..).mpr ⟨assignment, lookup, same.symm⟩

end Completion

end Hydra.Controller.WarmPool.Postgres.Managed
