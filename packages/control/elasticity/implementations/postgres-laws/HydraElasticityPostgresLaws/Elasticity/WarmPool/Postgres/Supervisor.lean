module

public import HydraElasticityPostgres.Managed.Worker
public import HydraWorkerLaws.ExecutionAuthority.Retirement
public import HydraWorkerLaws.ExecutionAuthority.Settlement
public import HydraWorkerLaws.ExecutionAuthority.Prelaunch
public import HydraWorker.ExecutionAuthority.Completion
import all HydraElasticityPostgres.Managed.Worker
import all HydraElasticityPostgres.Managed
import all HydraWorkerLaws.ExecutionAuthority.Launch
import all HydraWorkerLaws.ExecutionAuthority.Settlement
import all HydraWorker.ExecutionAuthority.Core
import all HydraWorker.ExecutionAuthority.Completion
import HydraFoundationProof.WP
public import HydraWorkerLaws.ExecutionAuthority.Completion

namespace Hydra.Controller.WarmPool.Postgres.Managed

open Hydra.Agent Hydra.Agent.ExecutionAuthority Hydra.Completion
open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.NamedAuthority (Route)
open Hydra.WP Std.WP

set_option experimental.vcgen true

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Decision" => Evidenced.Decision ByteArray

private theorem eioBindOk {α β : Type} {x : IO α} {f : α → IO β} {b : β} {s t : Token}
    (h : (x >>= f) s = .ok b t) : ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok h
  vcgen
  rename_i a u hx _ _ hf hb ht
  subst hb ht
  exact ⟨a, u, hx, hf⟩

private theorem eioPureEq {α : Type} {a b : α} {s t : Token}
    (h : (pure a : IO α) s = .ok b t) : a = b ∧ s = t := by
  apply Triple.of_ok h
  vcgen
  · assumption
  · assumption

variable {Output : Type} {route : Route} {actor : WorkerInstance} {opened : ScopedPool route}
    {boundary : ManagedExecution UInt64 UInt64 String Output}
    {supervisor : Supervisor route Output} {s t : Token}

/-- The actor-specific maintenance port of this opening. Admission has a
different port, even when both are routed to the same writer. -/
public def ScopedPool.Backs (opened : ScopedPool route) (actor : WorkerInstance) (pool : Pool) : Prop :=
  opened.supervisorPool actor = pool

/-- Exact protected permission read immediately followed by the ledger call. -/
public def Resolved (pool : Pool) (h : DispatchHandle) (decision : Decision)
    (receipt : Authorized.ResolveResult) (p : Recovery.ManagedPermission) (s t : Token) : Prop :=
  ∃ original u, pool.journal.managed = some original ∧
    original.read h.key h.dispatch s = .ok (some p) u ∧
    pool.store.resolve h.key h.dispatch.claimant h.dispatch.assignment decision u = .ok receipt t

/-- Both retirement cases permit invoking release. Neither establishes a
fresh physical attestation. -/
public def RetiredRelease (pool : Pool) (h : DispatchHandle) (s t : Token) : Prop :=
  ∃ u, (pool.journal.read h.key h.dispatch s = .ok .retiredClaimed u ∨
        pool.journal.read h.key h.dispatch s = .ok .retiredUnused u) ∧
       pool.store.release h.key h.dispatch.assignment u = .ok true t

private theorem validated {dispatch : GrantRecovery.Dispatch UInt64 UInt64 String} {answer : Unit}
    (ok : requireClaimant route dispatch s = .ok answer t) :
    dispatch.claimant = route.claimant ∧ s = t := by
  unfold requireClaimant at ok
  split at ok
  · obtain ⟨_, rfl⟩ := eioPureEq ok
    exact ⟨by assumption, rfl⟩
  · apply Triple.of_ok ok; vcgen

private theorem guarded_call {pool : Pool} {h : DispatchHandle} {d : Decision}
    {r : Authorized.ResolveResult} {managed original : Recovery.ManagedJournal UInt64 UInt64 String}
    (journal : pool.journal.managed = some original)
    (routed : managed.read = fun key dispatch => do
      requireClaimant route dispatch
      original.read key dispatch)
    (ok : (executionFor route pool managed h).resolve h.key h.dispatch.claimant
      h.dispatch.assignment d s = .ok r t) :
    h.dispatch.claimant = route.claimant ∧ ∃ p, Resolved pool h d r p s t := by
  unfold executionFor at ok
  dsimp only at ok
  obtain ⟨_, _, checked, ok⟩ := eioBindOk ok
  obtain ⟨assigned, rfl⟩ := validated checked
  split at ok
  case isFalse => apply Triple.of_ok ok; vcgen
  obtain ⟨_ | permission, u, read, saved⟩ := eioBindOk ok
  · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at saved
    apply Triple.of_ok saved
    vcgen
  rw [routed] at read
  obtain ⟨_, _, checked, read⟩ := eioBindOk read
  obtain ⟨_, rfl⟩ := validated checked
  exact ⟨assigned, permission, original, u, journal, read, saved⟩

private theorem installed {lineage execution release launches}
    {worker : Agent.ExecutionAuthority.Worker UInt64 UInt64 String Output Decision}
    (ok : openManagedWorkerAt lineage execution release launches boundary s = .ok worker t)
    {managed} (someJournal : launches.managed = some managed) :
    worker.lineage = lineage ∧ worker.launches = some launches ∧
    worker.managed = some (managed, boundary) ∧ worker.release = release ∧
    worker.execute = fun h => boundary.execute (boundary.identity h) h := by
  unfold openManagedWorkerAt at ok
  obtain ⟨_, _, _, rest⟩ := eioBindOk ok
  rw [someJournal] at rest
  obtain ⟨_, _, _, next⟩ := eioBindOk rest
  obtain ⟨_, _, _, ret⟩ := eioBindOk next
  obtain ⟨eqW, rfl⟩ := eioPureEq ret
  cases eqW
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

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
      rw [journal] at ok
      dsimp only at ok
      obtain ⟨worker, _, started, done⟩ := eioBindOk ok
      obtain ⟨eqS, rfl⟩ := eioPureEq done
      cases eqS
      refine ⟨opened.supervisorPool actor, _, _, _, _, started, rfl, rfl,
        ⟨native, trace, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨line, _⟩ := installed started rfl
        exact congrArg (Option.map LedgerLineage.identity) line
      · intro check h a b start
        obtain ⟨_, log, owner, _, action⟩ := installed started rfl
        have launch : worker.ManagedLaunch _ _ boundary :=
          ⟨log, owner, fun h => congrFun action h⟩
        obtain ⟨u, v, claim, posted⟩ := (launch.withLaunchCheck check).start start
        dsimp only at claim
        split at claim
        · exact ⟨u, v, by assumption, claim, posted⟩
        · cases (eioPureEq claim).1
      · intro check h a b confirm
        obtain ⟨_, log, owner, _, _⟩ := installed started rfl
        have retirement : (worker.withLaunchCheck check).RetirementRoute _ _ boundary := ⟨log, owner⟩
        obtain ⟨v, phase, seen, cached | ⟨p, u, read, same, _⟩⟩ := retirement.confirmed confirm
        · exact ⟨v, phase, seen, .inl cached⟩
        obtain ⟨_, _, checked, read⟩ := eioBindOk read
        obtain ⟨assigned, rfl⟩ := validated checked
        exact ⟨v, phase, seen, .inr ⟨assigned, original, p, u, journal, read, same⟩⟩
      · intro check h
        exact ⟨_, (Worker.managed_uses_execution_at started h).withLaunchCheck check,
          original, _, journal, rfl, rfl⟩
      · intro check h d r u v guard
        have uses := (Worker.managed_uses_execution_at started h).withLaunchCheck check
        exact guarded_call journal rfl (guard.call_at uses)
      · intro check h u v call
        obtain ⟨_, _, _, rel, _⟩ := installed started rfl
        simp only [Worker.Released, Worker.withLaunchCheck, rel] at call
        exact call
      · intro h u v call
        obtain ⟨state, _, row, result⟩ := eioBindOk call
        obtain ⟨_, _, checked, read⟩ := eioBindOk row
        obtain ⟨assigned, rfl⟩ := validated checked
        cases state <;> first
          | exact ⟨assigned, _, .inl read, result⟩
          | exact ⟨assigned, _, .inr read, result⟩
          | (dsimp only at result; apply Triple.of_ok result; vcgen)

variable {pool : Pool} {release check : DispatchHandle → IO Bool} {h : DispatchHandle}
    {a b : Token}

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
  intro start
  obtain ⟨_, _, assigned, _⟩ := effects.started check h s t start
  exact other assigned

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
  have id := retained assigned _ u v original p x y claim journal read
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

end Hydra.Controller.WarmPool.Postgres.Managed
