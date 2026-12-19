module

public import HydraElasticityPostgresLaws.Elasticity.WarmPool.Postgres.Supervisor
public import HydraWorkerLaws.ExecutionAuthority.CompletionSession
public import HydraWorker.WorkerDispatch.Grant
import all HydraWorkerLaws.ExecutionAuthority.CompletionSession
import all HydraCompletionApi.EvidencedCompletion
import all HydraElasticityPostgresLaws.Elasticity.WarmPool.Postgres.Supervisor
import all HydraElasticityPostgres.Managed.Worker
import all HydraWorkerLaws.ExecutionAuthority.Prelaunch
import all HydraWorker.ExecutionAuthority.Completion
import all HydraWorker.ExecutionAuthority.Core
import HydraFoundationProof.WP
public import HydraWorkerLaws.WorkerDispatch.Grant

/-! Locate an unanswered call in the managed worker's actual callback chain.
Only the protected writer can establish whether the operation took effect. -/

namespace Hydra.Controller.WarmPool.Postgres.Managed

open Hydra.Agent Hydra.Agent.ExecutionAuthority Hydra.Completion
open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.NamedAuthority (Route)
open Hydra.Agent.ExecutionAuthority.CompletionHistory (completed)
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

private theorem eioBindError {α β : Type} {x : IO α} {f : α → IO β} {e : IO.Error} {s t : Token}
    (h : (x >>= f) s = .error e t) :
    x s = .error e t ∨ ∃ a u, x s = .ok a u ∧ f a u = .error e t := by
  apply Triple.of_error h
  vcgen
  · rename_i a u hx _ _ hf he ht; subst he ht; exact .inr ⟨a, u, hx, hf⟩
  · rename_i e' u hx he ht; subst he ht; exact .inl hx

private theorem eioPureEq {α : Type} {a b : α} {s t : Token}
    (h : (pure a : IO α) s = .ok b t) : a = b ∧ s = t := by
  apply Triple.of_ok h
  vcgen
  · assumption
  · assumption

variable {Output : Type} {route : Route} {actor : WorkerInstance} {opened : ScopedPool route}
    {boundary : ManagedExecution UInt64 UInt64 String Output}
    {supervisor : Supervisor route Output} {pool : Pool} {release check : DispatchHandle → IO Bool}
    {h : DispatchHandle} {s t : Token} {cause : IO.Error} {bytes : ByteArray}

/-- The error came from the store itself, immediately after the protected
permission read. This allows a failure before the writer sees any SQL. -/
public def Interrupted (pool : Pool) (h : DispatchHandle) (bytes : ByteArray)
    (cause : IO.Error) (s u t : Token) : Prop :=
  ∃ journal p, pool.journal.managed = some journal ∧
    journal.read h.key h.dispatch s = .ok (some p) u ∧
    pool.store.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded bytes) u =
      .error cause t

/-- An unanswered guard need not reach the resolution callback at all. -/
public def BeforeResolve (pool : Pool) (h : DispatchHandle) (cause : IO.Error) (s t : Token) : Prop :=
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
  simp only [executionFor, requireClaimant, assigned, ↓reduceIte, decide_true, BEq.rfl,
    Bool.and_self, routed, pure_bind] at call
  obtain failed | ⟨seen, u, read, result⟩ := eioBindError call
  · exact .inl ⟨original, journal, .inl failed⟩
  cases seen with
  | none =>
    simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte] at result
    have hErr : u = t ∧ cause = IO.userError "missing managed claim for completion" := by
      apply Triple.of_error result
      vcgen
      · assumption
      · exact Eq.symm (by assumption)
    obtain ⟨rfl, hErr⟩ := hErr
    exact .inl ⟨original, journal, .inr ⟨read, hErr⟩⟩
  | some p =>
    simp only [Option.isSome, ↓reduceIte] at result
    exact .inr ⟨u, original, p, journal, read, by rw [assigned]; exact result⟩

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
  unfold Worker.UsesExecutionAt at uses
  simp only [Worker.withLaunchCheck] at uses
  rw [uses] at observed
  unfold executionFor at observed
  dsimp only at observed
  obtain ⟨_, _, verified, rest⟩ := eioBindOk observed
  obtain ⟨_, rfl⟩ := validated verified
  split at rest
  case isFalse => apply Triple.of_ok rest; vcgen
  obtain ⟨seen, u, read, kept⟩ := eioBindOk rest
  obtain ⟨found, rfl⟩ := eioPureEq kept
  exact ⟨assigned, a, u, c, (Option.filter_eq_some_iff.mp found).1 ▸ read, checked⟩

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
    (t e f : Token) (after : Cut) : Prop :=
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
  split at replay
  · cases replay
  split at replay
  · cases replay
  exact (Prod.mk.inj replay).1

variable {next : Supervisor route Output} {replacement : Pool} {successor : WorkerInstance}
    {reopened : ScopedPool route} {nextBoundary : ManagedExecution UInt64 UInt64 String Output}
    {nextRelease : DispatchHandle → IO Bool} {after : Cut} {e f l m : Token}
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
  | none => rw [latest] at phase; contradiction
  | some op =>
    rw [latest] at phase
    cases record : after.authority.records (g.handle.key, op) with
    | none => simp [record] at phase
    | some row =>
      cases result : row.receipt <;> simp [record, result, guard] at phase
      rename_i assignment
      split at phase
      case isFalse => contradiction
      have same := (Protocol.CompletionSession.Phase.completed.inj (Option.some.inj phase)).1
      have dispatch := congrArg (fun h : DispatchHandle => h.dispatch) same
      have retained := after.authority.lookupGrantReceipt_recorded _ _ _ _ record
      rw [result] at retained
      refine ⟨row.request, ?_, ?_, ?_, ?_⟩
      · rw [← dispatch]
      · rw [← dispatch]
      · rw [← dispatch]
        exact retained
      · intro a b lookup
        rw [← dispatch] at lookup
        rw [retained] at lookup
        rw [← dispatch]
        apply (WorkerDispatch.recover_iff ..).mpr
        refine ⟨assignment, lookup, ?_⟩
        exact same.symm

end Hydra.Controller.WarmPool.Postgres.Managed
