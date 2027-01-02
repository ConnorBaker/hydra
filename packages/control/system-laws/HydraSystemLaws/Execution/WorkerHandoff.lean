module

public import HydraElasticityPostgres.Managed
public import HydraWorkerLaws.RemoteExecution
public import HydraWorkerRpcLaws.WorkerDispatch.Grpc.Completion
import all HydraElasticityPostgres.Managed
import all HydraWorkerRpcLaws.WorkerDispatch.Grpc.Completion
import all HydraWorker.ExecutionAuthority.Core
import all HydraWorkerLaws.ExecutionAuthority.Observation
import all HydraWorkerLaws.ExecutionAuthority.Settlement
import all HydraWorkerSession.Protocol.WorkerControl.Exchange

/-! A lost Start reply is not evidence of an unused dispatch. Attribute the
permission to one ledger, dispatch and boundary occurrence. Project the
subsequent recovery history, not just its last phase. The synchronous
exchange reports effects, not delivery of the missing reply. -/

namespace Hydra.Agent.ExecutionAuthority.WorkerHandoff
open Hydra.Agent.Control (DispatchHandle)
open Hydra.Protocol.WorkerControl
open Hydra.WP Std.WP
open Hydra.Agent.Recovery (ManagedJournal Journal ExecutionIdentity)
open Hydra.Controller.WorkerDispatch.Client.Completion (Listener MonitoredStart StartCuts)
open Hydra.Controller.WarmPool.Postgres.Managed (ScopedPool Supervisor)

variable {Output Decision : Type} {w : Worker UInt64 UInt64 String Output Decision}
  {j : Journal UInt64 UInt64 String} {claims : ManagedJournal UInt64 UInt64 String}
  {boundary : ManagedExecution UInt64 UInt64 String Output} {check : DispatchHandle → IO Bool}
  {h : DispatchHandle} {s a b c u v : World}

/-- Even a current dispatch, successful preflight and a second pending read
cannot turn another caller's claim or a gate refusal into a local Start. -/
public theorem lost_race (route : w.ManagedLaunch j claims boundary)
    (probe : w.Probed h s a b) (ready : check h b = .ok true c)
    (pending : w.Rechecked h c u) {result : Recovery.Claim}
    (called : claims.claim h (boundary.identity h) u = .ok result v) (spent : result ≠ .acquired) :
    ∃ t, (w.withLaunchCheck check).start h s = .ok .unavailable t := by
  obtain ⟨z, verified, initial, current⟩ := probe
  have pass : (w.withLaunchCheck check).checkFreshLaunch h z = .ok true c := by
    simp only [Worker.checkFreshLaunch, Worker.withLaunchCheck, EIO.bind_of_ok _ initial, ↓reduceIte,
      EIO.bind_of_ok _ current]; exact ready
  have ver : (w.withLaunchCheck check).verify s = .ok () z := verified
  obtain ⟨rows, i, row, cached, found, phase⟩ := pending
  refine ⟨(w.entries.mutex.unlock v).state, ?_⟩
  apply Triple.ok_of
  unfold Worker.start
  set_option experimental.vcgen true in vcgen
  all_goals subst_vars; simp_all [Worker.withLaunchCheck, WorkerExecution.Phase.start, route.2.1]

local notation "Quiet" => Managed.Quiescence Scoped.Origin ExecutionIdentity
local notation "Binding" => Managed.Binding Scoped.Origin ExecutionIdentity

variable {binding : Binding} {required : Set ExecutionIdentity} {closed : Quiet → Prop}
  {after : Managed.State Scoped.Origin ExecutionIdentity} {labels : List (Managed.Label Scoped.Origin ExecutionIdentity)}

/-- A successful reattachment anywhere in a recovery prefix, even before a
second supervisor loss, cannot substitute another dispatch, occurrence or epoch. -/
public theorem reattached {before requested}
    (recovery : (Managed.session binding required closed).MTr before labels after)
    (heard : .binding requested true ∈ labels) : requested = binding := by
  obtain ⟨_, _, rfl⟩ := List.append_of_mem heard
  obtain ⟨_, _, _ | ⟨attached, _⟩⟩ := recovery.split
  exact (Managed.attachment_preserves_execution attached).1

/-- Start was masked at the caller but observed at the named listener. Its
actual cache transition heads a projected exchange for any recovery prefix
on that occurrence. The suffix starts *active*, even if another cache still
reads pending. A released hold needs the retained whole-attempt evidence. -/
public theorem masked_start {listener : Listener} {scope history : String} {t : World}
    {call why captured} {epoch : Nat}
    {initial : Grpc.NixWorker (Completion.Evidenced.Decision ByteArray)}
    {execution : ManagedExecution UInt64 UInt64 String Store.Realization.Bundle}
    (configured : listener.worker = initial.withLaunchCheck check)
    (route : initial.ManagedLaunch j claims execution)
    (pin : listener.worker.ledgerIdentity = some history)
    (hidden : MonitoredStart listener call h scope why captured a c s t)
    (live : scope.isEmpty = false)
    (recovery : (Managed.session ⟨(history, h), execution.identity h, epoch⟩ required closed).MTr
      .initial labels after) :
    let origin : Scoped.Origin := (history, h)
    let binding : Binding := ⟨origin, execution.identity h, epoch⟩
    let verified := fun o : Scoped.Origin => ∃ e : Quiet, e.Exact {binding with attempt := o} required (closed e)
    let commands := labels.flatMap Managed.Label.commands
    StartCuts call h scope why captured a c ∧
    (∃ x y z k u v, listener.route.read s = .ok (history, some scope) x ∧
      initial.Probed h x y z ∧ check h z = .ok true k ∧ initial.Rechecked h k u ∧
      claims.claim h binding.occurrence u = .ok .acquired v ∧ listener.worker.Handoff h x u v t) ∧
    (∃ log finish, log.map Prod.fst = commands ∧
      Exchange.network.MTr (Exchange.initial verified origin origin .pending (.start :: commands))
        (Exchange.labels origin .pending ((Command.start, WorkerExecution.Phase.active) :: log)) finish ∧
      Exchange.completed origin after.retained.phase finish) ∧
    .start .started ∉ labels ∧
    (¬ after.retained.phase.holds → ∃ e, after.retained.evidence = some e ∧ e.Exact binding required (closed e)) := by
  intro origin binding verified commands
  obtain ⟨cuts, x, ⟨id, read, pinned, _⟩, started⟩ := hidden.started live
  cases pin.symm.trans pinned
  rw [configured] at pin started ⊢
  have installed := route.withLaunchCheck check
  obtain ⟨u, v, claim, posted⟩ := installed.start started
  obtain ⟨y, z, k, probe, ready, pending⟩ := posted.checked
  refine ⟨cuts, ⟨x, y, z, k, u, v, read, probe, ready, pending, claim, posted⟩, ?_,
    (Managed.consumed_never_rearms recovery).2, Managed.settlement_requires_exact_evidence recovery⟩
  have first := Caches.Event.step (worker := initial.withLaunchCheck check) (o := origin)
    (e := ⟨.start .pending .started, false, x, t⟩)
    ⟨pin, by simp [Worker.Journaled, installed.1], started, posted.pending⟩ (verified origin)
  obtain ⟨log, same, last, chain⟩ := Exchange.trace_log (verified := verified) (o := origin) (p := .active)
    (Managed.project_trace recovery)
  refine ⟨log, ?_⟩
  simpa only [commands, List.map_cons, same, List.getLastD_cons, last, true_and] using
    Exchange.realizes_log (o := origin) (p := .pending) (log := (.start, .active) :: log) verified
      (List.isChain_cons_cons.mpr ⟨first, List.isChain_cons.mpr (List.isChain_cons.mp chain)⟩)

variable {route : NamedAuthority.Route} {pool : ScopedPool route}

/-- The supervisor uses the opened route's wire history, boundary and
actor-indexed claim port, refusing a different claimant locally. -/
public def SupervisorWiring (pool : ScopedPool route) (actor : WorkerInstance)
    (execution : ManagedExecution UInt64 UInt64 String Output) : Prop :=
  ∀ s t supervisor, pool.openWorker actor execution s = .ok supervisor t →
    supervisor.worker.ledgerIdentity = some route.history ∧
    ∃ j claims, supervisor.worker.ManagedLaunch j claims execution ∧
      ∀ h occurrence, claims.claim h occurrence =
        if assigned : h.claimant = route.claimant then
          pool.admission.claim actor ⟨h, assigned⟩ occurrence else pure .refused

/-- The scoped constructor supplies the wiring. Authentication of the supplied
actor and physical correspondence of the ledger remain external. -/
public theorem supervisor_wiring {actor : WorkerInstance} : SupervisorWiring pool actor boundary := by
  intro s t supervisor opened
  change id _; apply Triple.of_ok opened; unfold ScopedPool.openWorker
  set_option experimental.vcgen true in vcgen
  subst_vars
  obtain ⟨_, _, ⟨⟩, rfl⟩ := Worker.openManagedWorkerAt_eq ‹openManagedWorkerAt _ _ _ _ _ _ = _›
  exact ⟨rfl, _, _, ⟨rfl, rfl, fun _ => rfl⟩, fun _ _ => rfl⟩

/-- A reissued Start cannot be attributed to another claimant or to a
readback. The *invocation* of the actor-indexed claim must itself succeed. -/
public theorem admitted {actor : WorkerInstance} {supervisor : Supervisor route Output} {t : World}
    (opened : pool.openWorker actor boundary a = .ok supervisor b)
    (started : (supervisor.worker.withLaunchCheck check).start h s = .ok .started t) :
    ∃ assigned u v, pool.admission.claim actor ⟨h, assigned⟩ (boundary.identity h) u = .ok .acquired v ∧
      (supervisor.worker.withLaunchCheck check).Handoff h s u v t := by
  obtain ⟨_, _, _, installed, port⟩ := supervisor_wiring _ _ _ opened
  obtain ⟨u, v, receipt, posted⟩ := (installed.withLaunchCheck check).start started
  rw [port] at receipt
  split at receipt
  · exact ⟨_, u, v, receipt, posted⟩
  · cases (EIO.pure_ok receipt).1

-- One protected ledger and assignment. The first field identifies the
-- invoking handler (not the operation, which retries may share).
local notation "Owner" => Nat × Scoped.Origin × WorkerInstance × ExecutionIdentity
local notation "Rows" => Nat → Option Owner

/-- OPEN: an independent writer history retains the original insertion
through retirement. The caller supplies one cut per serialized effect. -/
public def ClaimHistory (rows : Rows) : Prop :=
  ∀ i k, i ≤ k → ∀ owner, rows i = some owner → rows k = some owner

/-- OPEN: interpret the managed port's normal results at the comparison
inside this invocation. Only INSERT RETURNING witnesses a fresh receipt;
the original row can also be observed after losing a reply. The preflight
and locked read delimit the actual subcall, not the result of Start. -/
public def ClaimLift (w : Worker UInt64 UInt64 String Output Decision)
    (claims : ManagedJournal UInt64 UInt64 String) (boundary : ManagedExecution UInt64 UInt64 String Output)
    (check : DispatchHandle → IO Bool) (o : Scoped.Origin) (actor : WorkerInstance)
    (rows : Rows) (answers : Nat → Option (Nat × Recovery.Admission)) (id first cut : Nat) (s : World) : Prop :=
  w.ledgerIdentity = some o.1 ∧
  ∀ a b c u v result, w.Probed o.2 s a b → check o.2 b = .ok true c → w.Rechecked o.2 c u →
    claims.claim o.2 (boundary.identity o.2) u = .ok result v →
    ∃ i answer, first ≤ i ∧ i < cut ∧ answers i = some (id, answer) ∧
      result = Recovery.Admission.decideClaim actor answer ∧
      (∀ who, answer = .inserted who → rows i = none ∧
        rows (i+1) = some (id, o, who, boundary.identity o.2))

/-- A retry cannot hand off again, including under a new worker instance
and occurrence, once the original assignment’s claim has committed. No
phase or recovery-session premise and no original reply are required. -/
public theorem replay_excluded {rows answers id first cut actor history original who occurrence t}
    (route : w.ManagedLaunch j claims boundary) (kept : ClaimHistory rows)
    (prior : rows first = some (original, (history, h), who, occurrence))
    (lift : ClaimLift w claims boundary check (history, h) actor rows answers id first cut s) :
    (w.withLaunchCheck check).start h s ≠ .ok .started t := by
  intro started
  obtain ⟨u, v, claim, posted⟩ := (route.withLaunchCheck check).start started
  obtain ⟨a, b, c, probe, pass, read⟩ := posted.checked
  obtain ⟨i, answer, later, _, _, reply, fresh⟩ := lift.2 a b c u v _ probe pass read claim
  have empty := (fresh actor ((Recovery.Admission.acquired_iff actor answer).mp reply.symm)).1
  cases empty.symm.trans (kept _ _ later _ prior)

local notation "Physical" => RemoteExecution.History WorkerInstance ExecutionIdentity

/-- OPEN, separate from the phase projection. At every cut of the same
assignment, the writer supplies claim rows, first evidence commits, charge
samples and actual debits. The task runtime supplies submissions, even a
post before a cache write. Each effect carries its issuing invocation ID;
indices order effects, not replies. These must be *complete* independent
observations, including old routes and interrupted calls. No assumption
that a delayed task has entered the physical boundary. Count the
whole delegated attempt as one occurrence, not one per descendant. -/
public def RecoveryLift (binding : Binding) (required : Set ExecutionIdentity)
    (physical : Physical) (rows : Rows) (submitted : Nat → Option Owner)
    (recorded : Nat → Option (Nat × Quiet)) (released : Nat → Option (Nat × ExecutionIdentity))
    (held : Nat → Bool) (original : Nat) (actor : WorkerInstance) (first cut : Nat) : Prop :=
  first < cut ∧ rows first = none ∧
  rows (first+1) = some (original, binding.attempt, actor, binding.occurrence) ∧ ClaimHistory rows ∧
  held first = true ∧ ∀ i, first ≤ i → i < cut →
    (∀ owner, submitted i = some owner → rows i = some owner ∧
      ∀ k, first ≤ k → k < i → submitted k ≠ some owner) ∧
    (∀ id e, recorded i = some (id, e) → first < i ∧
      e.Exact binding required (physical.Drain i) ∧ e.observation.Interprets (physical.actual i)) ∧
    (∀ id occ, released i = some (id, occ) → held i = true ∧ occ = binding.occurrence ∧
      ∃ k writer e, first ≤ k ∧ k < i ∧ recorded k = some (writer, e)) ∧
    held (i+1) = (held i && (released i).isNone) ∧
    (i = first → (physical.actual i).outstanding = ∅) ∧
    (∀ x ∈ (physical.actual (i+1)).permissions, x ∉ (physical.actual i).permissions →
      i = first ∧ x = binding.occurrence) ∧
    (∀ x ∈ (physical.actual (i+1)).live, x ∉ (physical.actual i).live →
      x ∈ (physical.actual i).permissions ∧ x ∉ (physical.actual (i+1)).permissions ∧
      ∃ k, first ≤ k ∧ k ≤ i ∧
        submitted k = some (original, binding.attempt, actor, x))

variable {physical : Physical} {rows : Rows} {submitted recorded released held original actor first cut}

/-- Even with no Start reply a submission belongs to the original claimant
and invocation. A concurrent retry cannot use its insertion. -/
public theorem RecoveryLift.submission {i owner}
    (lift : RecoveryLift binding required physical rows submitted recorded released held original actor first cut)
    (lo : first ≤ i) (hi : i < cut) (post : submitted i = some owner) :
    owner = (original, binding.attempt, actor, binding.occurrence) := by
  obtain ⟨_, empty, fresh, kept, _, effects⟩ := lift
  have row := ((effects i lo hi).1 _ post).1
  rcases lo.eq_or_lt with rfl | lt
  · cases empty.symm.trans row
  exact Option.some.inj (row.symm.trans (kept _ _ lt _ fresh))

/-- Release, even without a reply, drains every later cut. -/
public theorem RecoveryLift.exclusion
    (lift : RecoveryLift binding required physical rows submitted recorded released held original actor first cut)
    (gone : held cut = false) : ∀ later ≥ cut, (physical.actual later).outstanding = ∅ := by
  obtain ⟨lt, _, _, _, charged, effects⟩ := lift
  -- The last charged cut must be followed by an actual debit.
  let i := Nat.findGreatest (fun k => held k) cut
  have lo : first ≤ i := Nat.le_findGreatest lt.le charged
  have last : held i := Nat.findGreatest_spec (P := fun k => held k) lt.le charged
  have hi : i < cut := lt_of_le_of_ne (Nat.findGreatest_le cut) fun same => by
    rw [same, gone] at last; cases last
  rcases paid : released i with _ | ⟨id, occ⟩
  · exfalso; apply Nat.findGreatest_is_greatest (Nat.lt_succ_self i) hi
    rw [(effects i lo hi).2.2.2.1, last, paid]; rfl
  obtain ⟨_, _, k, low, e, beginAt, before, read⟩ := (effects i lo hi).2.2.1 _ _ paid
  obtain ⟨_, ⟨_, _, _, _, _, drained⟩, _⟩ := (effects k beginAt (before.trans hi)).2.1 low e read
  exact fun later le => RemoteExecution.History.quiet drained later ((before.trans hi).le.trans le)

/-- OPEN: attribute a normal release callback to the invocation that
actually debited the slot. The ID is unique even for concurrent identical
requests. The debit is observed separately even if the callback never
returns. The interval is this invocation’s, not the entire history. -/
public def ReleaseLift (w : Worker UInt64 UInt64 String Output Decision) (binding : Binding)
    (released : Nat → Option (Nat × ExecutionIdentity)) (id first cut : Nat) (s : World) : Prop :=
  let h := binding.attempt.2
  w.ledgerIdentity = some binding.attempt.1 ∧
  ∀ a entries b i row u v paid,
    w.verify (w.entries.mutex.lock s).state = .ok () a →
    ((Mutex.ref w.entries).get : BaseIO _) a = ⟨entries, b⟩ →
    findExact entries h = some (i, row) → row.phase = .quiescent →
    w.SettlementGate h b u → w.release h u = .ok paid v →
    (paid = true ↔ ∃ k, first ≤ k ∧ k < cut ∧ released k = some (id, binding.occurrence))

/-- Positive settlement recovers the issuing debit and a strictly earlier
record of quiescence. A concurrent settler's debit cannot justify it. -/
public theorem RecoveryLift.settled {id invoked t}
    (lift : RecoveryLift binding required physical rows submitted recorded released held original actor first cut)
    (since : first ≤ invoked) (port : ReleaseLift w binding released id invoked cut s)
    (settled : w.settle binding.attempt.2 s = .ok (.settled true) t) :
    ∃ k i writer e, first ≤ k ∧ k < i ∧ invoked ≤ i ∧ i < cut ∧ recorded k = some (writer, e) ∧
      e.Exact binding required (physical.Drain k) ∧ released i = some (id, binding.occurrence) := by
  obtain ⟨a, entries, b, i, row, checked, read, found, cached | ⟨quiet, u, v, _, gate, paid, _⟩⟩ :=
    Worker.settlement_effect settled
  · cases cached.2.1
  obtain ⟨i, lo, hi, debit⟩ := (port.2 _ _ _ _ _ _ _ _ checked read found quiet gate paid).mp rfl
  obtain ⟨_, _, _, _, _, effects⟩ := lift
  obtain ⟨_, _, k, writer, e, atK, lt, record⟩ := (effects i (since.trans lo) hi).2.2.1 _ _ debit
  exact ⟨k, i, writer, e, atK, lt, lo, hi, record, ((effects k atK (lt.trans hi)).2.1 _ _ record).2.1, debit⟩

/-- Counterexample to treating even a completed same-origin exchange as a
release certificate. The second revoke can retire *unused* in the phase
view. For a stale cache of a consumed claim the identical commands have
exactly one outcome, even if closure is available but never consulted. -/
public theorem stale_retirement (binding : Binding) (required : Set ExecutionIdentity) (closed : Quiet → Prop) :
    let o := binding.attempt
    let cs := [Command.revoke, .revoke, .settle]
    (∃ events finish, Exchange.network.MTr (Exchange.initial (fun _ => False) o o .pending cs) events finish ∧
      Exchange.completed o .settled finish ∧ Exchange.reports (fun _ => False) o .pending cs events .settled) ∧
    ∀ q, (Managed.Stale.session binding required closed).MTr .consumed cs q ↔ q = .consumed := by
  intro o cs
  refine ⟨Exchange.realizes Managed.Stale.phase_only_ablation.2.1, fun q => ⟨?_, ?_⟩⟩
  · simp only [cs, Cslib.LTS.MTr.cons_iff, Cslib.LTS.MTr.nil_iff]
    rintro ⟨_, first, _, second, _, last, rfl⟩
    cases first; cases second; cases last; rfl
  · rintro rfl
    exact .stepL (.claimed _) (.stepL (.claimed _) (.stepL (.retained _) .refl))

end Hydra.Agent.ExecutionAuthority.WorkerHandoff
