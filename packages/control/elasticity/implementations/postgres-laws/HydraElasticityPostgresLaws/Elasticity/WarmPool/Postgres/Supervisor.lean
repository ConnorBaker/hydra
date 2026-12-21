module

public import HydraElasticityPostgres.Managed
public import HydraWorkerLaws.ExecutionAuthority.Settlement
public import HydraWorkerLaws.ExecutionAuthority.Launch
public import HydraWorker.ExecutionAuthority.Completion
public import HydraWorkerLaws.ExecutionAuthority.CompletionSession
public import HydraWorker.WorkerDispatch.Grant
public import HydraFoundationProof.WP
public import HydraWorkerLaws.ExecutionAuthority.Observation
public import HydraWorkerLaws.WorkerDispatch.Observation
import all HydraElasticityPostgres.Managed
import all HydraWorkerLaws.ExecutionAuthority.Launch
import all HydraWorkerLaws.ExecutionAuthority.Settlement
import all HydraWorker.ExecutionAuthority.Core
import all HydraWorker.ExecutionAuthority.Completion
import all HydraWorkerLaws.ExecutionAuthority.CompletionSession
import all HydraCompletionApi.EvidencedCompletion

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

variable {pool : Pool} {release check : DispatchHandle → IO Bool} {h : DispatchHandle}
    {a b : World}

/-- Settlement with a positive release cannot bypass the retirement reread. -/
public theorem Effects.settled (effects : Effects opened actor boundary supervisor pool release)
    (ok : (supervisor.worker.withLaunchCheck check).settle h s = .ok (.settled true) t) :
    h.dispatch.claimant = route.claimant ∧ ∃ u v, RetiredRelease pool h u v := by
  obtain ⟨u, v, call, _⟩ := (Worker.settlement_effect ok).released_now (Confirmed := True)
  obtain ⟨assigned, released⟩ := effects.released h u v (effects.callback check h u v call)
  exact ⟨assigned, u, v, released⟩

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

variable {next : Supervisor route Output} {replacement : Pool} {successor : WorkerInstance}
    {reopened : ScopedPool route} {nextBoundary : ManagedExecution UInt64 UInt64 String Output}
    {nextRelease : DispatchHandle → IO Bool} {after : Cut} {e f l m : World}
    {answer : Evidenced.Observation ByteArray}

end Completion

end Hydra.Controller.WarmPool.Postgres.Managed
