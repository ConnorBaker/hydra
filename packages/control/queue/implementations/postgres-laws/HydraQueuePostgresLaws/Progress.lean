module

public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgres.Reconciler.Runtime
public import HydraQueueLaws.DurableQueue.EvaluationProgress
public import HydraWorkerLaws.ExecutionAuthority.Launch
public import HydraQueueLaws.GroupEvaluationBudget
import all HydraQueueLaws.GroupEvaluationBudget
import all HydraSqlApi.Contention
import all Lean.Data.Json.FromToJson.Basic
import all HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import all HydraQueuePostgres.GroupEvaluationBudget
import all HydraQueuePostgres.NamedEvaluationConsumer
import all HydraQueue.GroupEvaluationBudget
import all HydraQueue.DurableQueue.RegistrationAdmission
import all HydraQueue.DurableQueue.HeldRound

/-! What can an operator infer from an inspection, a comparison or a
completed visit? The persistence, transport and launch boundaries differ. -/

namespace Hydra.Controller

set_option experimental.vcgen true

open Hydra.Completion Hydra.Evaluator Hydra.WP Std.WP DurableQueue RemoteEvaluationWork

local notation "Tx" => Hydra.Sql.Postgres.Transaction

namespace GroupEvaluationBudget.Postgres

open Hydra.Completion.ResourceReservation (Limit)

local notation "Readers" => Array (LaneSpec × Tx × Option Tx)

attribute [local instance] laneHash

private local instance : LawfulBEq LaneSpec where
  eq_of_beq := by rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩; simp [BEq.beq, instBEqLaneSpec.beq]
  rfl := by rintro ⟨_, _, _, _, _, _⟩; simp [BEq.beq, instBEqLaneSpec.beq]

variable {lane : LaneSpec} {ledger registry : Tx} {readers : Readers} {s t : World}

/-- The operator's nullable count has a precise meaning: preserve the first
exact match, not just the project, jobset or ledger. Unknown is not zero. -/
private theorem lane_observation {lanes : Array LaneSpec} {limits : Array Limit} {usage : Accounting}
    {rows} {i : Nat} {row} (ok : observeLanes lanes limits usage readers s = .ok rows t)
    (input : lanes[i]? = some lane) (output : rows[i]? = some row) :
    let load := usage.lane lane.ledgerHistory
    row = ⟨lane.project, lane.jobset, lane.ledgerHistory, load.heldCount, load.usedUnits limits,
      row.queuedRegistrations⟩ ∧
    match readers.find? (fun r => r.1 == lane) with
    | none | some (_, _, none) => row.queuedRegistrations = none
    | some (_, led, some reg) => ∃ n u v, row.queuedRegistrations = some n ∧
        countQueuedForLane lane led (some reg) u = .ok (some n) v := by
  unfold observeLanes at ok
  obtain ⟨l, u, v, atLane, result⟩ := Array.mapM_EIO_getElem? ok output
  rw [input] at atLane; cases atLane
  rw [Array.getElem?_firstByKey] at result
  intro load
  split at result
  · rename_i spec led reg found; rw [found]
    cases reg with
    | none => apply Triple.of_ok result; unfold countQueuedForLane; vcgen <;> subst_vars <;> rfl
    | some reg =>
      obtain ⟨count, w, seen, done⟩ := EIO.bind_ok result
      obtain ⟨rfl, rfl⟩ := EIO.pure_ok done
      refine ⟨rfl, ?_⟩
      cases count with
      | none => apply Triple.of_ok seen; unfold countQueuedForLane; vcgen <;> grind
      | some n => exact ⟨n, _, _, rfl, seen⟩
  · rename_i found; rw [found]; apply Triple.of_ok result; vcgen <;> subst_vars <;> rfl

open Lean (Json toJson)

/-- Counts refer to a registry read and, only when nonempty, a later
ledger read, not an atomic snapshot of all lanes. -/
@[expose] public def Measured (registry ledger : Tx) (n : Nat) : Prop :=
  ∃ sql raw s u invs v, registry sql true s = .ok raw u ∧
    Hydra.Config.parseJsonIO (α := Array UInt64) raw u = .ok invs v ∧
    if invs.isEmpty then n = 0 else ∃ query answer w t,
      ledger query true v = .ok answer w ∧ Hydra.Sql.parseNatIO "invalid queued registrations count" answer w = .ok n t

private theorem measured {n : Nat} (ok : countQueuedForLane lane ledger (some registry) s = .ok (some n) t) :
    Measured registry ledger n := by
  apply Triple.of_ok ok; unfold countQueuedForLane; vcgen <;> subst_vars
  all_goals refine ⟨_, _, _, _, _, _, ‹_›, ‹_›, ?_⟩; split <;> grind

/-- Nullable backlog at an exact lane identity. -/
@[expose] public def Backlog (readers : Readers) (l : LaneSpec) (count : Option Nat) : Prop :=
  match readers.find? (fun r => r.1 == l) with
  | none | some (_, _, none) => count = none
  | some (_, led, some reg) => ∃ n, count = some n ∧ Measured reg led n

/-- Every lane in the managed reply has one output in the same position.
Only the first exact six-field reader can supply a number, including zero.
Missing peers and readers for different histories yield null. -/
public theorem inspected {managed : Tx} {json : Json} (ok : inspect managed readers s = .ok json t) :
    ∃ sql raw u obj lanes snapshot,
      managed sql true s = .ok raw u ∧ Json.parse raw = .ok obj ∧
      obj.getObjValAs? (Array LaneSpec) "lanes" = .ok lanes ∧
      json = toJson (snapshot : Snapshot) ∧ snapshot.enrolledLanes.size = lanes.size ∧
      ∀ (i : Nat) l, lanes[i]? = some l → ∃ row, snapshot.enrolledLanes[i]? = some row ∧
        row.project = l.project ∧ row.jobset = l.jobset ∧ row.ledgerHistory = l.ledgerHistory ∧
        Backlog readers l row.queuedRegistrations := by
  apply Triple.of_ok ok; unfold inspect; vcgen; subst_vars
  rename_i v done
  have size : laneObs.size = lanes.size := by
    unfold observeLanes at done
    have trace := (Array.mapM_ok_iff (f := _) (step := _) (fun _ _ _ _ => Iff.rfl)).mp done
    simpa using trace.length_eq.symm
  refine ⟨_, _, _, _, _, _, ‹_›, ‹_›, ‹_›, rfl, size, ?_⟩
  intro i l input
  have hi : i < laneObs.size := by rw [size]; exact (Array.getElem?_eq_some_iff.mp input).choose
  have output := Array.getElem?_eq_getElem hi
  obtain ⟨identity, count⟩ := lane_observation done input output
  refine ⟨_, output, congrArg LaneObservation.project identity, congrArg LaneObservation.jobset identity,
    congrArg LaneObservation.ledgerHistory identity, ?_⟩
  unfold Backlog; split at count <;> rename_i found <;> rw [found] <;> try exact count
  obtain ⟨n, u, w, same, ran⟩ := count
  exact ⟨_, same, measured ran⟩

/-- No reader for this lane, even if a different lane has a working one. -/
public theorem wrong_reader {other : LaneSpec} (wrong : other ≠ lane) (reg : Option Tx) (led : Tx) (count) :
    Backlog #[(other, led, reg)] lane count ↔ count = none := by
  simp [Backlog, wrong]

/-- Transport failure is neither zero nor an unavailable peer. A failed
matched registry prevents every successful inspection containing the lane. -/
public theorem registry_failure {count} (first : readers.find? (fun r => r.1 == lane) = some (lane, ledger, some registry))
    (lost : ∀ s sql, ∃ err t, registry sql true s = .error err t) :
    ¬ Backlog readers lane count := by
  unfold Backlog; rw [first]; rintro ⟨_, _, sql, _, s, _, _, _, read, _⟩
  obtain ⟨_, _, error⟩ := lost s sql
  rw [error] at read; contradiction

/-- The JSON field is present even when unknown, and measured zero is not null. -/
public theorem count_json (row : LaneObservation) :
    toJson row = Json.mkObj [("project", toJson row.project), ("jobset", toJson row.jobset),
      ("ledgerHistory", toJson row.ledgerHistory), ("heldCount", toJson row.heldCount),
      ("usedUnits", toJson row.usedUnits), ("queuedRegistrations", toJson row.queuedRegistrations)] ∧
    toJson (none : Option Nat) = Json.null ∧ toJson (some (0 : Nat)) ≠ Json.null := by
  exact ⟨rfl, rfl, by intro h; cases h⟩

/-- A measured zero is available, but an absent reader is not. -/
public theorem measured_zero (ledger registry : Tx) (lane : LaneSpec) :
    (Backlog #[(lane, ledger, some registry)] lane (some 0) ↔ Measured registry ledger 0) ∧
    ¬Backlog #[] lane (some 0) ∧ ¬Backlog #[(lane, ledger, none)] lane (some 0) := by
  simp [Backlog]

end GroupEvaluationBudget.Postgres

namespace NamedEvaluationMaterialization.Postgres.Reconciler

/-- A poll's verification is for the precise invocation and a delivered
child. No claim that the losing caller itself delivered the child. -/
public theorem verified_child {l : ManagedWarm.GroupLink} {render scope placement id mkRender invocation}
    {s t : World} {key}
    (ok : verifiedCommittedChild? l render scope placement id mkRender invocation s = .ok (some key) t) :
    let e := l.evaluator
    0 < invocation ∧ ∃ token run producer item u,
      PostgresJobsetRunRegistry.pageThroughUsing (PostgresAdmission.Identity.read e.source e.config)
        scope.toUTF8 (invocation - 1) invocation 1 e.config.allocation s = .ok #[(token, run)] u ∧
      run.attempt.invocation = invocation ∧
      Successor.Observation.inspectAnyGroup l render scope token placement id mkRender u =
        .ok (some (producer, some (item, key))) t := by
  apply Triple.of_ok ok; unfold verifiedCommittedChild?; vcgen <;> try (exfalso; grind)
  · assumption
  · rename_i arr u read token run list same _ _ seen _ _ _ _ _ _
    subst_vars; simp only [Option.some.injEq, beq_iff_eq] at *; subst_vars
    rw [show arr = #[(token, run)] from Array.toList_inj.mp list] at read
    exact ⟨_, _, _, _, _, read, rfl, seen⟩

/-- A one-shot scan never consults the checkpoint race classifier's
child verification callback, including after a lost comparison. -/
public theorem scan_independent (json verify poll scan exactVisit first second) :
    runVisit json .scan verify poll scan exactVisit first = runVisit json .scan verify poll scan exactVisit second := by
  simp [runVisit]

/-- A checkpoint race is reclassified only in the polling branch and
only when a recheck actually returns a key. Both outcomes remain errors:
the polling driver, not this visit, decides whether to continue. -/
public theorem poll_race (json verify) (scan : IO (Option Roster.Result)) (exactVisit)
    (check : UInt64 → IO (Option Key)) (interval : Nat)
    (parsed : Hydra.Config.decodeObj json (Hydra.Config.fieldD · "interval" 1000) = .ok interval)
    (invocation : UInt64) (advanced : Bool) (err : IO.Error) {s u v : World}
    (lost : scan s = .ok (some (⟨invocation, .error err, advanced⟩ : Roster.Result)) u)
    (printed : IO.println s!"invocation {invocation} {if advanced then "advanced" else "superseded"}" u = .ok () v) :
    let status := if advanced then "advanced" else "superseded"
    runVisit json .poll verify (fun _ _ pass => pass) scan exactVisit check s =
      if isCheckpointContention err then
        match check invocation v with
        | .ok (some key) w => .error (IO.userError
            s!"optimistic checkpoint contention ({status}; peer committed verified child {key.request}:{key.generation}): {err}") w
        | .ok none w | .error _ w => .error (IO.userError s!"visit failed ({status}): {err}") w
      else .error (IO.userError s!"visit failed ({status}): {err}") v := by
  intro status
  unfold runVisit; dsimp only
  erw [EIO.bind_of_ok _ (IO.ofExcept_ok_iff.mpr ⟨parsed, rfl⟩), EIO.bind_of_ok _ lost]
  dsimp only
  erw [EIO.bind_of_ok _ printed]
  cases kind : isCheckpointContention err
  · simp [EIO.throw_eq, status]
  · simp only [Bool.true_and, ↓reduceIte, EIO.bind_eq, EIO.lift_BaseIO_eq, EIO.toBaseIO_eq]
    cases h : check invocation v with
    | error => simp [EIO.throw_eq, status]
    | ok value _ => cases value <;> simp [EIO.bind_throw_eq, EIO.throw_eq, status]

/-- Classification cannot authenticate the source of an error: a copied
message and the original are indistinguishable to these checks. -/
public theorem same_diagnostic {a b : IO.Error} (same : a.toString = b.toString) :
    RegistrationAdmission.isOptimisticContention a = RegistrationAdmission.isOptimisticContention b ∧
    Hydra.Sql.isSerializationOrDeadlock a.toString = Hydra.Sql.isSerializationOrDeadlock b.toString ∧
    isCheckpointContention a = isCheckpointContention b := by
  simp only [RegistrationAdmission.isOptimisticContention, RegistrationAdmission.classifyContention,
    isCheckpointContention, same, and_self]

end NamedEvaluationMaterialization.Postgres.Reconciler

namespace NamedEvaluationMaterialization.Postgres.Reconcile

/-- Every ordinary pooled admission pass uses the whole local plan. This
includes a pass which only reported optimistic authorization contention.
No selection, grant or delivery follows from `stopped` alone. -/
@[expose] public def WholePass (e : ManagedWarm.Ledger) (policy : GroupEvaluationBudget.Policy)
    (session : Hydra.Sql.Session) (a b : World) : Prop :=
  let c := e.config
  let roster := PostgresAdmission.Identity.scope e.source e.writer c
  let tx := e.readTx
  let base := PostgresAdmission.Enrollment.port tx roster (PostgresAdmission.Identity.read e.source c) 8
  let guarded := PostgresAdmission.Enrollment.ledger tx roster
  ∃ port journal store observe cursor u v w x,
    roster.binding.verify a = .ok () u ∧ PostgresRegistration.Cursor.observe tx roster u = .ok cursor v ∧
    PostgresGrantProposalJournal.recoverWith guarded (PostgresAdmission.journalName roster) v = .ok journal w ∧
    ResourceReservedPostgres.reopen guarded c.pool c.limits c.pin.identity w = .ok store x ∧
    (port : RegistrationAdmission.Port).page = base.page ∧
    (∀ call, port.check call = do
      unless ← base.check call do return false
      let demand ← IO.ofExcept (GroupEvaluationBudget.Postgres.grantDemand call)
      GroupEvaluationBudget.Postgres.acquireHold session policy
        (GroupEvaluationBudget.Postgres.grantId c.pin.identity call) 0 call.request.claimant demand) ∧
    let action := RegistrationAdmission.runOnce port journal store "evaluation" (fun frame => pure frame.plan) observe
    action x = .ok .stopped b ∨ ∃ err, action x = .error err b ∧ RegistrationAdmission.isOptimisticContention err

private theorem pooled {l : ManagedWarm.GroupLink} {policy session} {a b : World}
    (ok : admitWithGroupBudget l policy session a = .ok .stopped b) :
    WholePass l.evaluator policy session a b := by
  apply Triple.of_ok ok; unfold admitWithGroupBudget; vcgen <;> subst_vars
  all_goals refine ⟨budgetPort, journal, store, throwUnavailable, _, _, _, _, _,
    ‹_›, ‹_›, ‹_›, ‹_›, rfl, fun _ => rfl, ?_⟩
  · exact .inl ‹_›
  · exact .inr ⟨_, ‹_›, ‹_›⟩

private theorem ordinary {l : ManagedWarm.GroupLink} {id : JournalAuthority.Id} {route : Protected ε id}
    {policy service trigger held grant} {a b : World}
    (ok : admitAndObserve l trigger route held (some policy) (some service) a = .ok grant b) :
    let sync := GroupEvaluationBudget.Postgres.reconcileLane service.session (fun sql _ => l.evaluator.writer sql true)
      l.evaluator.config.pin.identity
    ∃ call u v w x y m n, Scheduled.enroll l trigger route a = .ok call u ∧ sync u = .ok m v ∧
      WholePass l.evaluator policy service.session v w ∧ held w = .ok () x ∧
      Scheduled.observe l trigger route x = .ok grant y ∧ sync y = .ok n b := by
  apply Triple.of_ok ok; unfold admitAndObserve GroupEvaluationBudget.Postgres.requireService
  dsimp only; vcgen
  subst_vars; exact ⟨_, _, _, _, _, _, _, _, ‹_›, ‹_›, pooled ‹_›, ‹_›, ‹_›, ‹_›⟩

/-- A completed visit with no winner at the initial decision read enrolled
one trigger but planned the *entire* local page, then ran a held round.
The Boolean result does not certify a dispatch or a producer. -/
public theorem unfiltered {l link : ManagedWarm.GroupLink} {id : JournalAuthority.Id} {route : Protected ε id}
    {render scope token placement decode quiet mk policy service trigger call item view result k}
    {s t u v w x y : World}
    (ok : visitGroup l render scope token placement route decode quiet mk (some policy) (some service) s = .ok result t)
    (verified : verifiedGroup l s = .ok link u)
    (requested : triggerAt link.evaluator scope token placement u = .ok trigger v)
    (proposed : Scheduled.proposal link trigger route v = .ok (call, item) w)
    (synced : GroupEvaluationBudget.Postgres.reconcileLane service.session (fun sql _ => link.evaluator.writer sql true)
      link.evaluator.config.pin.identity false w = .ok k x)
    (read : ResourceReservedPostgres.Decision.read link.evaluator.readTx link.evaluator.config.pin
      link.evaluator.config.pool link.evaluator.config.limits call .ordinary x = .ok view y)
    (fresh : view.winner = none) :
    let e := l.evaluator
    let sync := GroupEvaluationBudget.Postgres.reconcileLane service.session (fun sql _ => link.evaluator.writer sql true)
      link.evaluator.config.pin.identity
    ∃ registered a b c d f g m n grant,
      Scheduled.enroll link trigger route y = .ok registered a ∧ sync a = .ok m b ∧
      WholePass link.evaluator policy service.session b c ∧
      NamedEvaluationConsumer.Postgres.runOnce e.source e.writer e.config #[Endpoint.bound route] decode quiet 8 c = .ok () d ∧
      Scheduled.observe link trigger route d = .ok grant f ∧ sync f = .ok n g := by
  unfold visitGroup at ok
  obtain ⟨_, z, first, _⟩ := EIO.bind_ok ok
  unfold visitOriginal at first
  erw [EIO.bind_of_ok _ verified, EIO.bind_of_ok _ requested, EIO.bind_of_ok _ proposed] at first
  have sync : syncGroupBudget link (some policy) (some service) w = .ok () x := by
    unfold syncGroupBudget GroupEvaluationBudget.Postgres.requireService readOnlyLedgerTx
    simp [EIO.bind_eq, EIO.pure_eq, EIO.discard_ok_iff]; exact ⟨_, synced⟩
  dsimp only at first
  erw [EIO.bind_of_ok _ sync, EIO.bind_of_ok _ read] at first
  rw [fresh] at first
  obtain ⟨grant, g, action, _⟩ := EIO.bind_ok first
  obtain ⟨_, _, _, _, _, _, _, _, enrolled, synced, pass, held, observed, done⟩ := ordinary action
  exact ⟨_, _, _, _, _, _, _, _, _, _, enrolled, synced, pass, held, observed, done⟩

end NamedEvaluationMaterialization.Postgres.Reconcile

namespace GroupEvaluationBudget

open Hydra.Completion.ResourceReservation (Charge Limit)

private theorem unit_fits (s : State) (name : String) (cap : Nat)
    (limits : s.policy.resourceLimits = #[⟨name, cap⟩]) (uncapped : s.policy.maxPerLane = none)
    (unit : ∀ e ∈ s.grants, e.swappingFrom = none ∧ chargeFor e.demand name = 1) :
    s.fitsPolicy = true ↔ s.grants.countP HoldEntry.held ≤ cap := by
  have sum : effectiveDemand s.grants name = s.grants.countP HoldEntry.held := by
    rw [effectiveDemand_eq_sum_of_no_swaps s.grants name (fun e h => (unit e (Array.mem_toList_iff.mp h)).1),
      ← Array.foldl_toList, ← Array.countP_toList]
    generalize h : s.grants.toList = xs
    have units : ∀ e ∈ xs, chargeFor e.demand name = 1 := by
      subst xs; exact fun e h => (unit e (Array.mem_toList_iff.mp h)).2
    clear h
    have eq (n : Nat) : xs.foldl (fun acc e => if e.held then acc + chargeFor e.demand name else acc) n =
        n + xs.countP HoldEntry.held := by
      induction xs generalizing n with
      | nil => simp
      | cons x xs ih =>
        rw [List.foldl_cons, ih (fun e h => units e (by simp [h])), units x (by simp)]
        cases h : x.held <;> simp [h]; omega
    simpa using eq 0
  simp only [fitsPolicy_iff, withinLimits, Policy.mem_canonicalLimits]
  simp [limits, uncapped, sum]

/-- With eight ordinary unit charges across any mixture of lanes, a
fresh ninth cannot acquire. Release one exact hold, then retry *before*
any competitor consumes the opening. No winner or Start follows without
that retry, live local capacity and service. -/
public theorem ninth_after_release (s : State) (next : HoldEntry) (released : GrantId) (name : String)
    (limits : s.policy.resourceLimits = #[⟨name, 8⟩]) (uncapped : s.policy.maxPerLane = none)
    (unit : ∀ e ∈ s.grants, e.swappingFrom = none ∧ chargeFor e.demand name = 1)
    (full : s.grants.countP HoldEntry.held = 8)
    (one : s.grants.countP (fun e => e.held && e.id == released) = 1)
    (enrolled : s.lanes.any (·.ledgerHistory == next.id.ledgerHistory))
    (fresh : ∀ e ∈ s.grants, e.id ≠ next.id)
    (request : next.swappingFrom = none ∧ chargeFor next.demand name = 1) :
    s.acquire next = .saturated ∧ (s.release released).grants.countP HoldEntry.held = 7 ∧
      (s.release released).acquire next = .granted
        { s with grants := (s.release released).grants.push { next with held := true } } false := by
  have acquire (r : State) (policy : r.policy = s.policy) (lanes : r.lanes = s.lanes)
      (rows : ∀ e ∈ r.grants, e.id ≠ next.id ∧ e.swappingFrom = none ∧ chargeFor e.demand name = 1) :
      r.acquire next = if r.grants.countP HoldEntry.held + 1 ≤ 8 then
        .granted { r with grants := r.grants.push { next with held := true } } false else .saturated := by
    have free : r.grants.findFinIdx? (·.id == next.id) = none := by
      simp only [Array.findFinIdx?_eq_none_iff, beq_iff_eq]; exact fun e h => (rows e h).1
    have fit := unit_fits {r with grants := r.grants.push {next with held := true}} name 8
      (by simp [policy, limits]) (by simp [policy, uncapped]) (by
        intro e he; rcases Array.mem_push.mp he with h|rfl
        · exact (rows _ h).2
        · exact request)
    simp only [Array.countP_push, ↓reduceIte] at fit
    have member : r.lanes.any (·.ledgerHistory == next.id.ledgerHistory) := by rw [lanes]; exact enrolled
    simp [State.acquire, member, free, fit]
  have left : (s.release released).grants.countP HoldEntry.held = 7 := by
    have split := s.grants.toList.countP_eq_countP_filter_add HoldEntry.held (fun e => e.id == released)
    rw [List.countP_filter, List.countP_filter, Array.countP_toList, Array.countP_toList, full, one] at split
    rw [State.release, Array.countP_map, ← Array.countP_toList]
    refine (List.countP_congr (q := fun e => e.held && !(e.id == released)) ?_).trans (by omega)
    intro e _; by_cases h : e.id = released <;> simp [h, HoldEntry.settle]
  refine ⟨?_, left, ?_⟩
  · rw [acquire s rfl rfl (fun e h => ⟨fresh e h, unit e h⟩), full]; rfl
  · rw [acquire (s.release released) rfl rfl, left]; rfl
    intro e he; obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp he
    split <;> simp [HoldEntry.settle, fresh g hg, unit g hg]

end GroupEvaluationBudget

namespace NamedEvaluationMaterialization.Postgres.Reconcile

open NamedEvaluationConsumer
open Hydra.Scheduler (Snapshot)

/-- Ready at the task actually supplied to the held-round consumer. The
reader and execution queue must furnish this opportunity for each chosen
call. No communication, Begin or process observation is assumed. -/
@[expose] public def HeldVisit (e : ManagedWarm.Ledger) {id : JournalAuthority.Id}
    (route : Protected ε id) (decode : ExecutionDecoder) (quiet : Seal → IO Bool)
    (store : ResourceReservation.Store) (call : GrantCall) (work : Descriptor) (s w : World) : Prop :=
  NamedEvaluationConsumer.Postgres.select #[.bound route] call 0 = .ok (.bound route) ∧
    ∃ a, NamedEvaluationConsumer.Postgres.policyAt e.source e.writer e.config call 0 .legacy s = .ok none a ∧
      Opportunity decode store route call work 0 quiet a w

/-- The complete comparison and attempt, not a count of cursor moves.
Neither packet delivery nor the physical launch follows from an RPC alone. -/
@[expose] public def Submitted (e : ManagedWarm.Ledger) {id : JournalAuthority.Id}
    (route : Protected ε id) (decode : ExecutionDecoder) (quiet : Seal → IO Bool)
    (store : ResourceReservation.Store) (call : GrantCall) (work : Descriptor) (s : World) : Prop :=
  ∃ a u t receipt,
    NamedEvaluationConsumer.Postgres.policyAt e.source e.writer e.config call 0 .legacy s = .ok none a ∧
    NamedCapacity.settleSupersededWithPolicy decode store (.bound route) call 0 quiet false none a =
      .ok (.ok .open) u ∧
    NamedCapacity.Sent store route call work 0 (.ok receipt) u t ∧
    NamedCapacity.begin store (.bound route) call u = .ok (.ok receipt.value) t ∧
    NamedEvaluationConsumer.Postgres.visit e.source e.writer e.config #[.bound route] decode quiet store
      ⟨call, 0⟩ s = .ok () t

/-- Conditional callback lemma only. Given both page opportunities,
exact offered identities, bounded delivery to an already dispatched
held callback and positive responses, recover the acknowledged send.
Not a claim about roster completeness, admission or physical progress. -/
public theorem submitted_within {e : ManagedWarm.Ledger} {id : JournalAuthority.Id}
    {route : Protected ε id} {decode quiet} (store : ResourceReservation.Store)
    (p : PagePosition) (last : UInt64) (width : p.after.size = 2) (valid : p.nextSource < 2)
    (offers : Nat → Planning.Offers UInt64 UInt64 String) (xs : Nat → List Snapshot.Selection)
    (calls : Nat → Array GrantCall) (bound : Nat) (service : Nat → World)
    (turn : ∀ i ≤ 1, (if i = 0 then p else p.advance last).nextSource = 0 →
      let frame := (offers i).snapshot
      frame.requests.toList = (xs i).map (fun x => ⟨x.requestId, x.kind, #[x.alternative]⟩) ∧
      ((xs i).map Snapshot.Selection.requestId).Nodup ∧ frame.bounded (xs i) ∧
      ∃ compare s, (Planning.candidates (offers i) (fun f => pure f.plan) none compare s).val = .ok (calls i))
    (call : GrantCall) (work : Descriptor)
    (waiting : ∀ i ≤ 1, (if i = 0 then p else p.advance last).nextSource = 0 →
      Planning.requestId call.key ∈ (xs i).map Snapshot.Selection.requestId)
    (exactCall : ∀ i ≤ 1, ∀ c ∈ calls i, Planning.requestId c.key = Planning.requestId call.key → c = call)
    (dispatch : ∀ i ≤ 1, call ∈ calls i →
      ∃ j ≤ bound, ∃ w, HeldVisit e route decode quiet store call work (service (i+j)) w)
    (communication : ∀ i ≤ 1 + bound, ∀ w, HeldVisit e route decode quiet store call work (service i) w →
      ∃ receipt t, route.start ⟨work.attempt, work.profile⟩ work.profileBinding.toUTF8 work.operation w =
        .ok (.ok receipt) t) :
    ∃ i ≤ 1 + bound, Submitted e route decode quiet store call work (service i) := by
  obtain ⟨i, le, page⟩ : ∃ i ≤ 1, (if i = 0 then p else p.advance last).nextSource = 0 := by
    rcases p.evaluation_turn width valid last with first | second
    · exact ⟨0, by decide, first⟩
    · exact ⟨1, by decide, second⟩
  obtain ⟨offered, unique, fits, _, _, planned⟩ := turn i le page
  have chosen := waiting i le page
  rw [← Planning.candidates_all_singletons _ offered unique fits planned] at chosen
  obtain ⟨c, mem, same⟩ := List.mem_map.mp chosen
  have found := Array.mem_toList_iff.mp mem
  obtain ⟨j, hj, w, held⟩ := dispatch i le (exactCall i le c found same ▸ found)
  have limit : i+j ≤ 1+bound := Nat.add_le_add le hj
  obtain ⟨receipt, t, response⟩ := communication _ limit _ held
  obtain ⟨selected, a, checked, ready⟩ := held
  obtain ⟨u, opened, sent, begin, callback⟩ := ready.start response
  refine ⟨_, limit, a, u, t, receipt, checked, opened, sent, begin, ?_⟩
  unfold NamedEvaluationConsumer.Postgres.visit NamedEvaluationConsumer.Postgres.visitWithPolicy
  dsimp only; erw [EIO.bind_of_ok _ (IO.ofExcept_ok_iff.mpr ⟨selected, rfl⟩), EIO.bind_of_ok _ checked]
  exact callback

end NamedEvaluationMaterialization.Postgres.Reconcile

namespace GroupEvaluationBudget.Postgres

open Lean (Json toJson)

/-- OPEN: compare a successful inspection with the independent registry
and ledger cuts for this exact enrolled lane. `registered` enumerates the
scope's unique invocations at the source query, `state` is the later
ledger cut. Reserved but unassigned is already pending, hence not queued.
The provider owes those cuts and authentication of both connections;
matching a reader label alone cannot establish them. -/
public def BacklogExact (managed : Tx) (readers : Array (LaneSpec × Tx × Option Tx)) (lane : LaneSpec)
    (registered : Finset UInt64) (state : Authorized.State) (s : World) : Prop :=
  let unseen := registered.filter fun n => lane.firstInvocation ≤ n ∧ n ≤ lane.lastInvocation ∧
    state ⟨n, 0⟩ = .unknown
  let count := ((readers.find? fun r => r.1 == lane).bind (·.2.2)).map fun _ => unseen.card
  ∃ snapshot : Snapshot, ∃ t row,
    inspect managed readers s = .ok (toJson snapshot) t ∧
    snapshot.enrolledLanes.filter (fun r => r.ledgerHistory == lane.ledgerHistory) = #[row] ∧
    row.project = lane.project ∧ row.jobset = lane.jobset ∧ row.queuedRegistrations = count

/-- A nonempty source requires a successful ledger read; losing that
reply is not a measurement of zero. An empty source is different. -/
public theorem ledger_failure {registry ledger : Tx} {n : Nat}
    (lost : ∀ s sql, ∃ err t, ledger sql true s = .error err t)
    (measured : Measured registry ledger n) :
    n = 0 ∧ ∃ sql raw u v w, registry sql true u = .ok raw v ∧
      Hydra.Config.parseJsonIO (α := Array UInt64) raw v = .ok #[] w := by
  obtain ⟨sql, raw, s, u, invs, v, read, parsed, outcome⟩ := measured
  split at outcome
  · rename_i empty; rw [Array.isEmpty_iff.mp empty] at parsed; exact ⟨outcome, _, _, _, _, _, read, parsed⟩
  · obtain ⟨query, _, _, _, ok, _⟩ := outcome
    obtain ⟨_, _, err⟩ := lost v query; rw [err] at ok; contradiction

/-- OPEN connection-trace obligation for a transient failure at an
executed source or ledger read. `issued` identifies actual subqueries of
this inspection (not arbitrary executions from unrelated IO worlds). -/
public def InspectionFailure (managed : Tx) (readers : Array (LaneSpec × Tx × Option Tx))
    (issued : World → Tx → String → World → Prop) (s : World) : Prop :=
  ∀ lane led reg reader sql u err v,
    readers.find? (fun r => r.1 == lane) = some (lane, led, some reg) →
    (reader = led ∨ reader = reg) → issued s reader sql u → reader sql true u = .error err v →
    inspect managed readers s = .error err v

end GroupEvaluationBudget.Postgres

namespace DurableQueue.HeldRound

/-- A successful consideration actually scheduled each input row's
callback, at its index in the same task batch. This does not say that
the task ran or that a Start was admitted. -/
public theorem scheduled {role pin} {rows : Array (Grant role pin)} {visit s t failed}
    (ok : consider visit rows s = .ok failed t) {i : Nat} {row} (atRow : rows[i]? = some row) :
    ∃ tasks finish task u v,
      ((rows.mapM fun g => IO.asTask (prio := .dedicated) (visit g)) : IO (Array (Task (Except IO.Error Unit))))
        s = .ok tasks finish ∧ tasks[i]? = some task ∧
      IO.asTask (prio := .dedicated) (visit row) u = ⟨task, v⟩ := by
  unfold consider at ok
  obtain ⟨tasks, finish, ran, _⟩ := EIO.bind_ok ok
  have trace := (Array.mapM_ok_iff (f := _) (step := _) (fun _ _ _ _ => Iff.rfl)).mp ran
  have len : rows.size = tasks.size := by simpa using trace.length_eq
  have hi : i < tasks.size := len ▸ (Array.getElem?_eq_some_iff.mp atRow).choose
  have atTask := Array.getElem?_eq_getElem hi
  obtain ⟨g, u, v, found, sent⟩ := Array.mapM_EIO_getElem? ran atTask
  rw [atRow] at found; cases found
  exact ⟨tasks, finish, _, u, v, ran, atTask, EIO.lift_BaseIO_ok sent⟩

end DurableQueue.HeldRound

namespace NamedEvaluationMaterialization.Postgres.Reconcile

open NamedEvaluationConsumer
open GroupEvaluationBudget (Policy HoldEntry LaneSpec)
open Hydra.Evaluator.PhaseTelemetry (Provider)

local notation "TaskHandle" => Task (Except IO.Error Unit)
local notation "Service" => Hydra.Sql.Postgres.Service
local notation "Renderer" => Option (Array ResourceReservation.Limit → Render)

/-- OPEN runtime correspondence. `execution` is the runtime's independent
record of child worlds keyed by batch cut, row index and task. Its result must
agree with the callback on that child, not on its parent's IO token. -/
public def TaskService (execution : World → Nat → TaskHandle → World × World)
    (e : ManagedWarm.Ledger) {id : JournalAuthority.Id} (route : Protected ε id)
    (decode : ExecutionDecoder) (quiet : Seal → IO Bool) (call : GrantCall) (work : Descriptor)
    (s t : World) : Prop :=
  let c := e.config
  let routes := #[Endpoint.bound route]
  let tx := PostgresAdmission.Identity.enrolledLedger e.source e.writer c
  let verify := (PostgresAdmission.Identity.scope e.source e.writer c).binding.verify
  NamedEvaluationConsumer.Postgres.runOnce e.source e.writer c routes decode quiet 8 s = .ok () t ∧
  ∃ a b source d store f cursor g rows marker h k,
    NamedEvaluationConsumer.Postgres.validate routes s = .ok () a ∧ verify a = .ok () b ∧
    HeldRound.Postgres.Cursor.openSource tx ⟨NamedEvaluationConsumer.Postgres.role routes, c.pin,
      c.pool, c.limits, .ordinary⟩ 8 b = .ok source d ∧
    ResourceReservedPostgres.openWith tx c.pool c.limits d = .ok store f ∧
    let visit := NamedEvaluationConsumer.Postgres.visit e.source e.writer c routes decode quiet store
    HeldRound.run source visit verify true f = .ok () t ∧
    source.observe f = .ok cursor g ∧ source.read cursor.after g = .ok (rows, marker) h ∧
    HeldRound.consider visit rows h = .ok false k ∧
    ∃ i : Nat, ∃ tasks finish task,
      rows[i]? = some ⟨call, 0⟩ ∧
      ((rows.mapM fun row => IO.asTask (prio := .dedicated) (visit row)) : IO (Array TaskHandle))
        h = .ok tasks finish ∧ tasks[i]? = some task ∧ task.get = .ok () ∧
      let child := execution h i task
      visit ⟨call, 0⟩ child.1 = .ok () child.2 ∧
      ∃ a u, ∃ receipt : JournalAuthority.Receipt id Profiles.Admission,
        NamedEvaluationConsumer.Postgres.policyAt e.source e.writer c call 0 .legacy child.1 = .ok none a ∧
        NamedCapacity.settleSupersededWithPolicy decode store (.bound route) call 0 quiet false none a =
          .ok (.ok .open) u ∧
        NamedCapacity.Sent store route call work 0 (.ok receipt) u child.2 ∧
        NamedCapacity.begin store (.bound route) call u = .ok (.ok receipt.value) child.2 ∧
        receipt.value = .admitted

/-- OPEN trace refinement of one winning roster turn. `inside` is actual
subcall inclusion supplied by the runtime trace, not equality of worlds.
The current roster token may differ from the waiting request on the page. -/
public def WinningTurn (inside : World → World → World → World → Prop)
    (c : Roster.Group.Config) {id : JournalAuthority.Id} (route : Protected ε id)
    (render : Render) (decode : ExecutionDecoder) (quiet : Seal → IO Bool)
    (mk : Renderer) (policy : Policy) (service : Service) (s t : World)
    (effect : Scheduled.Trigger → World → World → Prop) : Prop :=
  let visit := fun token => visitGroup c.link render c.scope token c.placement route decode quiet mk
    (some policy) (some service)
  ∃ turn : Roster.Turn, ∃ a b d value,
    c.traversal.runOnce visit s = .ok (some ⟨turn.trigger.run.attempt.invocation, .ok value, true⟩) t ∧
    c.traversal.next s = .ok (some (turn : Roster.Turn)) a ∧
    Scheduled.lookup c.traversal.evaluator turn.trigger a = .ok turn.trigger.run b ∧
    visit turn.trigger.token b = .ok value d ∧ inside s t b d ∧ effect turn.trigger b d

/-- OPEN: identify the watched call on the actual admission page and
its budget response. Neither selection nor saturation is tied to the
trigger whose visit ran the unfiltered planner. -/
public def PlannedCall (inside : World → World → World → World → Prop)
    (c : Roster.Group.Config) {id : JournalAuthority.Id} (route : Protected ε id)
    (policy : Policy) (service : Service) (call : GrantCall) (acquired : Bool)
    (current : Scheduled.Trigger) (s t : World) : Prop :=
  let e := c.link.evaluator
  let port := PostgresAdmission.Identity.port e.source e.writer e.config 8
  ∃ link a b d f g page u v candidate row placement,
    verifiedGroup c.link s = .ok link a ∧ link.evaluator = e ∧
    Scheduled.enroll link current route b = .ok candidate d ∧ inside s t b d ∧
    (∃ n, GroupEvaluationBudget.Postgres.reconcileLane service.session (fun sql _ => e.writer sql true)
      e.config.pin.identity false d = .ok n f) ∧ WholePass e policy service.session f g ∧ inside s t f g ∧
    port.page u = .ok page v ∧ inside f g u v ∧ page.position.nextSource = 0 ∧
    row ∈ page.work ∧ row.kind = .evaluation ∧ row.key = call.key ∧
    placement ∈ row.placements ∧ placement.firstCall row.key = call ∧
    (∃ journal, ∃ store : ResourceReservation.Store,
    ∃ recAt openedAt observedAt receivedAt pickedAt offers calls batch available refine,
      let cfg := e.config
      let scope := PostgresAdmission.Identity.scope e.source e.writer cfg
      let guarded := PostgresAdmission.Enrollment.ledger e.readTx scope
      PostgresGrantProposalJournal.recoverWith guarded (PostgresAdmission.journalName scope) recAt =
        .ok journal openedAt ∧ inside f g recAt openedAt ∧
      ResourceReservedPostgres.reopen guarded cfg.pool cfg.limits cfg.pin.identity openedAt = .ok store observedAt ∧
      inside f g openedAt observedAt ∧
      LiveAdmission.observeOffersUsing journal store.authority (Capacity.observeNamed store)
        ⟨batch, page.work⟩ available none (fun _ => true) receivedAt = .ok offers pickedAt ∧
      inside f g receivedAt pickedAt ∧
      let plan := Planning.candidates offers (fun frame => pure frame.plan) none (some refine) pickedAt
      plan.val = .ok calls ∧ call ∈ calls ∧ inside f g pickedAt plan.state) ∧
    ∃ demand x y,
      GroupEvaluationBudget.Postgres.grantDemand call = .ok demand ∧
      GroupEvaluationBudget.Postgres.acquireHold service.session policy
        (GroupEvaluationBudget.Postgres.grantId e.config.pin.identity call) 0 call.request.claimant demand x =
        .ok acquired y ∧ inside f g x y

local notation "Inside" => World → World → World → World → Prop
local notation "Audit" => World → List (String × Journal.Attempt × ByteArray)
open scoped List

/-- OPEN provenance obligation: the independent cumulative capture at a
cut contains exactly the provider's execution markers through that cut,
with unambiguous launch and execution identities. Clock and inventory
must cover the same two-lane fleet since creation, including late effects. -/
@[expose] public def LaunchCut {Launch : Type} (provider : Provider Launch)
    (starts : World → List Usage.Execution) (clock : World → Nat) (s : World) : Prop :=
  (starts s).Nodup ∧ (∀ x, x ∈ starts s ↔ ∃ launch stamp,
    provider.started launch x stamp ∧ stamp ≤ clock s) ∧
  ∀ x ∈ starts s, ∃! launch, ∃ stamp, provider.started launch x stamp ∧ stamp ≤ clock s

/-- A Start on an already recorded execution cannot witness fresh progress. -/
public theorem no_old_launch {Launch : Type} {provider : Provider Launch} {starts clock s x launch stamp}
    (auth : LaunchCut provider starts clock s) (absent : x ∉ starts s)
    (seen : provider.started launch x stamp) : clock s < stamp := by
  exact Nat.lt_of_not_ge fun le => absent ((auth.2.1 x).mpr ⟨launch, stamp, seen, le⟩)

/-- OPEN: from independently observed absence to a fresh admission in
an actual roster pass and a physical first start. `sends` and `begins`
are independent complete cumulative logs of protected requests and journal
creations (authority, attempt, operation-bound source). `inside` and
`execution` must come from the same authenticated runtime trace. -/
public def StartsBy {Launch : Type} (provider : Provider Launch) (starts : World → List Usage.Execution)
    (clock : World → Nat) (sends begins : Audit) (inside : Inside) (execution : World → Nat → TaskHandle → World × World)
    (c : Roster.Group.Config) {id : JournalAuthority.Id} (route : Protected ε id)
    (render : Render) (decode : ExecutionDecoder) (quiet : Seal → IO Bool)
    (mk : Renderer) (policy : Policy) (service : Service) (cut : Nat → World)
    (trigger : Scheduled.Trigger) (call : GrantCall) (bound : Nat) (post : World) : Prop :=
  let e := c.link.evaluator
  let turn := WinningTurn inside c route render decode quiet mk policy service
  let ours := fun x : Usage.Execution => x.attempt == trigger.run.attempt
  let matchesAttempt := fun q : String × Journal.Attempt × ByteArray => q.2.1 == trigger.run.attempt
  trigger.scope = c.scope ∧ c.link.destination.writer = service.transaction ∧
  (starts (cut 0)).filter ours = [] ∧ (sends (cut 0)).filter matchesAttempt = [] ∧
  (begins (cut 0)).filter matchesAttempt = [] ∧
  (∀ k ≤ bound, LaunchCut provider starts clock (cut k)) ∧
  (∀ k < bound, clock (cut k) ≤ clock (cut (k+1)) ∧ starts (cut k) <+: starts (cut (k+1)) ∧
    sends (cut k) <+: sends (cut (k+1)) ∧ begins (cut k) <+: begins (cut (k+1)) ∧
    ∃ r, c.traversal.runOnce (fun token => visitGroup c.link render c.scope token c.placement route decode quiet
      mk (some policy) (some service)) (cut k) = .ok (some r) (cut (k+1)) ∧ r.advanced ∧ r.outcome.isOk) ∧
  ∃ work planned i j x launch stamp page,
    PostgresEnrollment.evaluationWork call = .ok work ∧ work.attempt = trigger.run.attempt ∧
    planned ≤ i ∧ i ≤ j ∧ j < bound ∧
    (∃ a b expected, inside (cut planned) (cut (planned+1)) a b ∧
      PostgresAdmission.Identity.recover e.source e.writer e.config call a = .ok (some expected) b ∧
      expected.entry = .evaluation trigger.scope.toUTF8 trigger.run.request trigger.run.binding trigger.run.attempt) ∧
    turn (cut planned) (cut (planned+1)) (PlannedCall inside c route policy service call true) ∧
    turn (cut i) (cut (i+1)) (fun _ s t => ∃ g x,
      inside s t g x ∧ TaskService execution e route decode quiet call work g x) ∧
    (sends (cut i)).filter matchesAttempt = [] ∧ (begins (cut i)).filter matchesAttempt = [] ∧
    (sends (cut (i+1))).filter matchesAttempt = [(id.val, work.attempt, work.source)] ∧
    (begins (cut (i+1))).filter matchesAttempt = [(id.val, work.attempt, work.source)] ∧
    (begins (cut bound)).filter matchesAttempt = [(id.val, work.attempt, work.source)] ∧
    route.reader.reader.readPage work.attempt 0 1 (cut bound) = .ok (.page page) post ∧
    page.attempt = work.attempt ∧ page.source = work.source ∧ page.start = 0 ∧
    provider.started launch x stamp ∧ clock (cut j) < stamp ∧ stamp ≤ clock (cut (j+1)) ∧
    x.authority = id.val ∧ x.attempt = work.attempt ∧
    (∀ k ≤ bound, (starts (cut k)).filter ours = if k ≤ j then [] else [x])

/-- OPEN, isolated fixed cohort. Bind the exact registry inventory to
the fresh window. Each registration needs its own unknown read before
entry; independent prefix logs must still be empty at entry. -/
public def RosterCoverage {Launch : Type} (provider : Provider Launch) (starts : World → List Usage.Execution)
    (clock : World → Nat) (sends begins : Audit) (inside : Inside) (execution : World → Nat → TaskHandle → World × World)
    (c : Roster.Group.Config) {id : JournalAuthority.Id} (route : Protected ε id)
    (render : Render) (decode : ExecutionDecoder) (quiet : Seal → IO Bool)
    (mk : Renderer) (policy : Policy) (service : Service) (cut : Nat → World)
    (registered : List Scheduled.Trigger) (delay : Nat) : Prop :=
  let bound := registered.length + 2 + delay
  registered ≠ [] ∧ registered.length ≤ 8 ∧ (registered.map (·.run.attempt.invocation)).Nodup ∧
  (∃ source s u v, Scheduled.registry c.link.evaluator s = .ok source u ∧
    source.inventory c.scope.toUTF8 u = .ok (registered.map (fun r => (r.token, r.run))).toArray v ∧
    (registered.mapM fun r => route.reader.reader.readPage r.run.attempt 0 1) v =
      .ok (List.replicate registered.length .unknown) (cut 0)) ∧
  (∀ x ∈ starts (cut bound), ∃ trigger ∈ registered, x.attempt = trigger.run.attempt) ∧
  ∀ trigger ∈ registered,
    ∃ call, (∃ i < registered.length, WinningTurn inside c route render decode quiet mk policy service (cut i) (cut (i+1))
      (fun current s t => current = trigger ∧ ∃ link a b d,
        verifiedGroup c.link s = .ok link a ∧ link.evaluator = c.link.evaluator ∧
        Scheduled.enroll link trigger route b = .ok call d ∧ inside s t b d)) ∧
    ∃ post, StartsBy provider starts clock sends begins inside execution c route render decode quiet mk policy service
      cut trigger call bound post

/-- OPEN: same pinned managed reader, both exact lane records and the
entire policy, not merely a matching pool name or total. -/
public def PoolRead (l : ManagedWarm.GroupLink) (left right : LaneSpec)
    (state : GroupEvaluationBudget.State) (s t : World) : Prop :=
  let read : Tx := fun sql _ => l.destination.writer sql true
  let verify := GroupEvaluationBudget.Postgres.verifyEnrolledLane read l.route.history l.route.scope state.policy
  state.lanes = #[left, right] ∧ left.ledgerHistory = l.evaluator.config.pin.identity ∧
  left.evaluationOrigin = l.evaluator.config.origin.evaluation ∧ GroupEvaluationBudget.rangesDisjoint left right ∧
  left.ledgerHistory ≠ right.ledgerHistory ∧ ∃ a b, ∃ report : GroupEvaluationBudget.Snapshot,
    verify left s = .ok () a ∧ verify right a = .ok () b ∧
    GroupEvaluationBudget.Postgres.inspect read #[] b = .ok (Lean.toJson report) t ∧
    report.pool = state.policy.pool ∧ report.resourceLimits = state.policy.canonicalLimits ∧
    report.maxPerLane = state.policy.maxPerLane ∧ report.enrolledLanes.size = 2 ∧
    report.heldGrants.toList.Perm (state.grants.toList.filter HoldEntry.held)

/-- OPEN: local release for the exact quiescent assignment and an
acknowledged one-row group release on the same lane. The lane can be the
other jobset. Never infer release from the pure capacity calculation. -/
public def ConfirmedRelease (owner : ManagedWarm.Ledger) (service : Service)
    (prior : HoldEntry) (quiet : Seal → IO Bool) (s t : World) : Prop :=
  let c := owner.config
  ∃ evidence : Seal, ∃ store a b d e f view result,
    GroupEvaluationBudget.Postgres.grantId c.pin.identity evidence.call = prior.id ∧
    evidence.assignment = prior.assignment ∧ evidence.call.request.claimant = prior.claimant ∧
    PostgresEnrollment.evaluationWork evidence.call = .ok evidence.descriptor ∧
    quiet evidence s = .ok true a ∧
    ResourceReservedPostgres.reopen owner.readTx c.pool c.limits c.pin.identity a = .ok store b ∧
    store.authority.lookupGrantReceipt evidence.call.key evidence.call.operation evidence.call.request b =
      .ok (some (.recorded (.granted prior.assignment))) d ∧
    ResourceReservedPostgres.Decision.read owner.readTx c.pin c.pool c.limits evidence.call .ordinary d =
      .ok view f ∧ view.entry = .terminal prior.assignment result ∧ view.charged = some true ∧
    store.authority.release evidence.call.key prior.assignment f = .ok true e ∧
    GroupEvaluationBudget.Postgres.reconcileLane service.session (fun sql _ => owner.writer sql true)
      c.pin.identity false e = .ok 1 t

/-- OPEN: enroll the ninth on its own turn. Its exact budget refusal
can occur on that turn or on a later evaluation page during another
trigger's visit. Keep all eight holds and audit prefixes through both,
then witness release and an uncontested retry. `history` enumerates every
committed budget image, not sampled endpoints. -/
public def WaitingNinth {Launch : Type} (provider : Provider Launch) (starts : World → List Usage.Execution)
    (clock : World → Nat) (sends begins : Audit) (inside : Inside) (execution : World → Nat → TaskHandle → World × World)
    (c : Roster.Group.Config) {id : JournalAuthority.Id} (route : Protected ε id)
    (render : Render) (decode : ExecutionDecoder) (quiet releaseQuiet : Seal → IO Bool)
    (mk : Renderer) (service : Service) (cut : Nat → World) (owner : ManagedWarm.Ledger)
    (left right : LaneSpec) (trigger : Scheduled.Trigger) (s : GroupEvaluationBudget.State)
    (prior : HoldEntry) (history : World → World → List GroupEvaluationBudget.State)
    (before : World) (bound : Nat) : Prop :=
  let l := c.link
  let retry := s.release prior.id
  let watched := trigger.run.attempt
  let pool := PoolRead l left right
  l.destination.writer = service.transaction ∧
  c.scope = (Lean.toJson (left.project, left.jobset)).compress ∧
  (if prior.id.ledgerHistory = left.ledgerHistory then owner = l.evaluator else
    owner.config.pin.identity = right.ledgerHistory ∧ owner.config.origin.evaluation = right.evaluationOrigin) ∧
  s.policy.maxPerLane = none ∧ s.fitsPolicy ∧ s.grants.countP HoldEntry.held = 8 ∧
  (∃ name, s.policy.resourceLimits = #[⟨name, 8⟩] ∧ ∀ h ∈ s.grants, h.held →
    h.swappingFrom = none ∧ GroupEvaluationBudget.chargeFor h.demand name = 1) ∧
  s.findGrant? prior.id = some prior ∧ prior.held ∧ retry.grants.countP HoldEntry.held = 7 ∧
  (prior.id.ledgerHistory = left.ledgerHistory ∨ prior.id.ledgerHistory = right.ledgerHistory) ∧
  left.firstInvocation ≤ watched.invocation ∧ watched.invocation ≤ left.lastInvocation ∧
  ∃ window : Nat → World, ∃ last : Nat, ∃ d e f g h call demand next post z grant checked,
    let b := window (last+1)
    pool s before (window 0) ∧
    (∀ i ≤ last, WinningTurn inside c route render decode quiet mk s.policy service
      (window i) (window (i+1)) (fun current u v =>
        (i = 0 → current = trigger ∧ ∃ link x y w, verifiedGroup l u = .ok link x ∧
          link.evaluator = l.evaluator ∧ Scheduled.enroll link trigger route y = .ok call w ∧ inside u v y w) ∧
        (i = last → PlannedCall inside c route s.policy service call false current u v))) ∧
    (∀ i ≤ last, clock (window i) ≤ clock (window (i+1)) ∧
      sends (window i) <+: sends (window (i+1)) ∧ begins (window i) <+: begins (window (i+1)) ∧
      (history (window i) (window (i+1))).eraseReps = [s]) ∧
    (∀ i ≤ last+1, LaunchCut provider starts clock (window i) ∧ starts (window i) = starts before) ∧
    Scheduled.observe l trigger route b = .ok none d ∧
    route.reader.reader.readPage watched 0 1 d = .ok .unknown e ∧
    ConfirmedRelease owner service prior releaseQuiet e f ∧ pool retry f g ∧
    Scheduled.observe l trigger route g = .ok none h ∧
    route.reader.reader.readPage watched 0 1 h = .ok .unknown (cut 0) ∧
    clock before ≤ clock (window 0) ∧ clock b ≤ clock e ∧ clock e ≤ clock f ∧ clock f ≤ clock (cut 0) ∧
    LaunchCut provider starts clock before ∧ LaunchCut provider starts clock f ∧
    starts before = starts f ∧ starts f = starts (cut 0) ∧
    (starts before).length = 8 ∧ ((starts before).map (·.attempt.invocation)).Nodup ∧
    (∀ x ∈ starts before, (∃ r ∈ s.grants, r.held ∧ x.attempt = ⟨r.id.request, r.id.generation⟩ ∧
      ((r.id.ledgerHistory = left.ledgerHistory ∧ left.firstInvocation ≤ r.id.request ∧ r.id.request ≤ left.lastInvocation) ∨
       (r.id.ledgerHistory = right.ledgerHistory ∧ right.firstInvocation ≤ r.id.request ∧ r.id.request ≤ right.lastInvocation))) ∧
      ∃ source, (x.authority, x.attempt, source) ∈ sends before ∧ (x.authority, x.attempt, source) ∈ begins before) ∧
    (∀ r ∈ s.grants, r.held → ∃ x ∈ starts before, x.attempt = ⟨r.id.request, r.id.generation⟩) ∧
    sends before <+: sends (window 0) ∧ sends b <+: sends e ∧ sends e <+: sends f ∧ sends f <+: sends (cut 0) ∧
    begins before <+: begins (window 0) ∧ begins b <+: begins e ∧ begins e <+: begins f ∧ begins f <+: begins (cut 0) ∧
    StartsBy provider starts clock sends begins inside execution c route render decode quiet mk s.policy service
      cut trigger call bound checked ∧
    (∃ raw, GroupEvaluationBudget.Postgres.grantDemand call = .ok raw ∧
      GroupEvaluationBudget.Postgres.canonicalDemand raw = .ok demand) ∧
    let key := GroupEvaluationBudget.Postgres.grantId left.ledgerHistory call
    let entry : HoldEntry := ⟨key, 0, call.request.claimant, demand, true, none, #[]⟩
    s.findGrant? key = none ∧ s.acquire entry = .saturated ∧ retry.acquire entry = .granted next false ∧
    next.grants.countP HoldEntry.held = 8 ∧ next.findGrant? key = some entry ∧
    Scheduled.observe l trigger route checked = .ok (some grant) post ∧ grant.call = call ∧
    grant.assignment = 0 ∧ pool next post z ∧
    (starts (cut bound)).length = 9 ∧
    (∀ image ∈ history before z, image.policy = s.policy ∧ image.lanes = s.lanes ∧
      ∀ r ∈ s.grants, r.held → r.id ≠ prior.id → image.findGrant? r.id = some r) ∧
    (history before e).eraseReps = [s] ∧ (history e f).eraseReps = [s, retry] ∧
    (history f (cut 0)).eraseReps = [retry] ∧ (history (cut 0) z).eraseReps = [retry, next] ∧
    (history before z).eraseReps = [s, retry, next]

/-- A late send (or Begin) retained anywhere through release contradicts
freshness at retry. A single pre-release unknown read cannot do this. -/
public theorem late_effect {log : Audit} {late retry : World} {authority attempt source}
    (prior : (authority, attempt, source) ∈ log late) (retained : log late <+: log retry) :
    (log retry).filter (fun q => q.2.1 == attempt) ≠ [] := by
  have mem : (authority, attempt, source) ∈ (log retry).filter (fun q => q.2.1 == attempt) :=
    List.mem_filter.mpr ⟨retained.subset prior, by simp⟩
  exact List.ne_nil_of_mem mem

end NamedEvaluationMaterialization.Postgres.Reconcile

namespace NamedEvaluationMaterialization.Postgres.Reconciler

open NamedRealizationConsumer.Postgres
open Hydra.Agent

/-- OPEN: on a fresh fleet, correlate the registration, selected child,
placement and managed Start. The scaler value is *only* an uncorrelated
claimant-level sample; no child identity, continuously held slot or
activation cause follows from it. Demand, gates and probes have separate
cuts. `served` is the independently recorded cross-host request/handler
pairing, `spawn` a physical witness for the identified boundary action.
All times are ordered observation samples on the observer's clock. -/
public def ActivationEvidence {Output Decision : Type} (c : Roster.Group.Config) (render : Render)
    (trigger : Scheduled.Trigger) (id : JournalAuthority.Id) (sample : IO Lean.Json)
    (g : PostgresAdmission.ManagedWarm.Group) (owner : ManagedWarm.Owner)
    (worker : ExecutionAuthority.Worker UInt64 UInt64 String Output Decision)
    (boundary : ExecutionAuthority.ManagedExecution UInt64 UInt64 String Output)
    (served : Control.DispatchHandle → World → World → World → World → Prop)
    (spawn : Recovery.ExecutionIdentity → Control.DispatchHandle → IO Bool)
    (registered enrolled delivered placed inspected launched : Nat) (s t : World) : Prop :=
  let l := c.link
  let d := l.destination
  registered ≤ enrolled ∧ enrolled ≤ delivered ∧ delivered ≤ placed ∧ placed ≤ inspected ∧ inspected ≤ launched ∧
  trigger.scope = c.scope ∧ g.writer = d.writer ∧ g.config = d.config ∧
  g.history = l.route.history ∧ g.scope = l.route.scope ∧ owner ∈ g.owners ∧
  ∃ u v w x a b z producer item key enrollment saved registeredCall expected n m,
    Scheduled.lookup l.evaluator trigger s = .ok trigger.run u ∧ IO.monoMsNow u = ⟨registered, a⟩ ∧
    Scheduled.proposalAt l trigger id c.placement.claimant a = .ok (registeredCall, expected) enrollment ∧
    PostgresAdmission.Identity.checkedEnrollment l.evaluator.source l.evaluator.writer l.evaluator.config
      registeredCall enrollment = .ok (some saved) n ∧ saved = expected ∧ IO.monoMsNow n = ⟨enrolled, m⟩ ∧
    Successor.Observation.inspectAnyGroup l render c.scope trigger.token c.placement id none m =
      .ok (some (producer, some (item, key))) v ∧ IO.monoMsNow v = ⟨delivered, b⟩ ∧
    item.origin.attempt = trigger.run.attempt ∧ producer.attempt.invocation = trigger.run.attempt.invocation ∧
    ∃ o : ManagedObservation.Observation l.rule d.config.limits item key,
    ∃ i grant json members, ∃ member : Lean.Json,
      ManagedObservation.observe (d.writer · true) d.config l.route.history l.route.scope l.rule item key none b =
        .ok o w ∧ IO.monoMsNow w = ⟨placed, z⟩ ∧
      o.winner = some (i, grant) ∧ grant.held ∧ grant.row.call.key = key ∧
      o.entry = .pending (some grant.row.assignment) ∧ (o.inputs i).intent = item ∧
      grant.row.call.operation = (o.inputs i).call.operation ∧ owner.writer = d.writer ∧
      sample z = .ok json x ∧ json.getObjValAs? String "wireHistory" = .ok l.route.history ∧
      json.getObjValAs? String "scope" = .ok l.route.scope ∧
      json.getObjValAs? (Array Lean.Json) "members" = .ok members ∧ member ∈ members ∧
      member.getObjValAs? UInt64 "claimant" = .ok grant.row.call.request.claimant ∧
      member.getObjValAs? Bool "held" = .ok true ∧
      let handle := grant.row.call.handle grant.row.assignment
      ∃ y q r p journal claims observed,
        IO.monoMsNow x = ⟨inspected, y⟩ ∧
        g.Delivered owner grant.row handle .start (.start .started) y q ∧
        served handle y q r p ∧ worker.ManagedLaunch journal claims boundary ∧
        worker.start handle r = .ok .started p ∧
        spawn (boundary.identity handle) handle q = .ok true observed ∧
        IO.monoMsNow observed = ⟨launched, t⟩

end NamedEvaluationMaterialization.Postgres.Reconciler

end Hydra.Controller
