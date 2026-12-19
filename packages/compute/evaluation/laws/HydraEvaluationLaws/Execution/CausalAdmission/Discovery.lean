module

public import HydraEvaluationLaws.Execution.CausalAdmission
public import HydraEvaluationLaws.ReportReordering
import all HydraEvaluationLaws.Execution.CausalAdmission
import all HydraEvaluationLaws.ReportReordering
import all HydraIngestion.ReportDelivery
import all HydraIngestion.ReportStream
import all HydraIngestion.EvaluationIngestion
import all HydraStoreApi.Evaluation
import all HydraAuthorityLaws.Execution.GrantAuthorization
import all HydraCompletionApi.Reservation
import all HydraCompletionApi.ReservedGrant
import all HydraAuthority.GrantProposal
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.Capacity
import all HydraCompletionApi.AuthorizedCompletion
import all Batteries.Data.Except

/-!
One receiver follows one protected evaluator history. Page attribution,
journal continuity across replacement and the policy observations supplied
at a grant are premises at the adapter boundary. The shared authority
orders first dispatches, including attempts by different controllers.
-/

namespace Hydra.CausalAdmission.Discovery

open Hydra.Evaluator ReportDelivery ReportDelivery.State Hydra.Completion

public abbrev Delivery := Event (List String) Job String Bool
public abbrev Inbox := State (List String) Job String Bool

/-- The protected prefix can include a terminal marker. Its coverage and
outcome need independent evidence for this invocation and input. -/
public structure Producer where
  /-- Identity of this run, even for repeated evaluation of the same inputs. -/
  invocation : Nat
  /-- The observed inputs and their provenance. -/
  source : Evaluation.InputObservation Nat Nat Nat
  /-- Reports and any terminal marker from the protected history. -/
  journal : List Delivery
  /-- All entries agree by position and name and respect the declared bound. -/
  consistent : ∃ inbox, Witnesses inbox journal
  /-- Independent evidence rule for terminal results and coverage. -/
  certifies : Nat → Evaluation.InputObservation Nat Nat Nat →
    ReportStream.EndMarker (List String) Bool → Prop
  /-- The actual marker meets that rule for this invocation and source. -/
  verified : ∀ m, .ended m ∈ journal → certifies invocation source m

/-- A policy refresh changes permissions or input availability while
keeping the shared ledger and its charges. -/
public structure Policy where
  /-- Current permission for the key, worker and work. -/
  allowed : Key → Nat → Work → Bool
  /-- Current worker compatibility with this job. -/
  compatible : Nat → Job → Bool
  /-- Availability of the required inputs at the worker. -/
  usable : Nat → Work → Bool

/-- A page may repeat or omit entries, including the end marker. -/
public inductive Contact where
  /-- Read reports or a terminal marker with their attribution. -/
  | page (invocation : Nat) (source : Evaluation.InputObservation Nat Nat Nat)
      (events : List Delivery)
  /-- Lose contact and resume with the durable state unchanged. -/
  | cut
  /-- Observe a policy change at the authority. -/
  | refresh (policy : Policy)
  /-- Request first assignment under the current policy. -/
  | attempt (candidate : Candidate)

/-- Journal inclusion specifies an authenticated page independently of
the wire format. -/
public noncomputable def accepted (p : Producer) : Contact → List Delivery := by
  classical
  exact fun
    | .page inv src xs =>
      if inv = p.invocation ∧ src = p.source ∧ xs ⊆ p.journal then xs else []
    | _ => []

public abbrev Checkpoint (R : Type) := Inbox × Scope R

variable {R : Type}

/-- Use only the current inbox for the followed invocation, even if a
previous controller left a different report map in the context. -/
public noncomputable def current (p : Producer) (s : Checkpoint R) :
    Scope R :=
  let shared := s.2
  let context := shared.reservation.context
  { shared with reservation.context.reports :=
      Function.update context.reports p.invocation (s.1.project p.source) }

private def refresh (shared : Scope R) (policy : Policy) : Scope R :=
  { shared with reservation.context := { shared.reservation.context with
      allowed := policy.allowed
      compatible := policy.compatible
      usable := policy.usable } }

variable [Fintype R]

/-- A first dispatch is visible only at the transaction that allocates
its assignment. A retried operation is not another first dispatch. -/
public noncomputable def step (p : Producer) (s : Checkpoint R) (contact : Contact) :
    Option Candidate × Checkpoint R :=
  match contact with
  | .refresh policy => (none, s.1, refresh s.2 policy)
  | .attempt c =>
    let now := current p s
    if c.work.invocation = p.invocation ∧ enabled now c = true then
      (some c, s.1, (submit now c).2)
    else (none, s)
  | _ => (none, s.1.run (accepted p contact), s.2)

/-- Resume from the last checkpoint, including the shared ledger. -/
public noncomputable def run (p : Producer) (s : Checkpoint R) (xs : List Contact) :
    Checkpoint R :=
  xs.foldl (fun state contact => (step p state contact).2) s

public theorem resume (p : Producer) (s : Checkpoint R) (xs ys : List Contact) :
    run p s (xs ++ .cut :: ys) = run p (run p s xs) ys := by
  simp [run, step, accepted, State.run]

public theorem receive (p : Producer) (s : Checkpoint R) (xs : List Contact) :
    (run p s xs).1 = s.1.run (xs.flatMap (accepted p)) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    change (run p (step p s x).2 xs).1 = _
    rw [ih, List.flatMap_cons, State.run, State.run, List.foldl_append]
    cases x with
    | attempt c => simp [step, accepted]; split <;> rfl
    | _ => rfl

private theorem valid (p : Producer) (xs : List Contact) :
    xs.flatMap (accepted p) ⊆ p.journal := by
  intro e he
  obtain ⟨x, _, member⟩ := List.mem_flatMap.mp he
  cases x with
  | page inv src events =>
    simp only [accepted] at member
    split at member
    · rename_i h
      exact h.2.2 member
    · contradiction
  | _ => simp [accepted] at member

private theorem witnessed (p : Producer) (xs : List Contact) :
    ∃ w, Witnesses w (xs.flatMap (accepted p)) := by
  obtain ⟨w, retained, bound⟩ := p.consistent
  have sub := valid p xs
  exact ⟨w, fun e h => retained e (sub h), fun m i n a hm hr => bound m i n a (sub hm) (sub hr)⟩

/-- A suffix refines offers and seals from the actual checkpoint. -/
public theorem suffix (p : Producer) (s : Checkpoint R) (xs : List Contact) :
    (run p s xs).1.project p.source =
      (s.1.trace (xs.flatMap (accepted p))).foldl Action.apply (s.1.project p.source) := by
  rw [receive, State.run_refines]

/-- Replaying from the beginning permits different page boundaries,
reordering and repetitions. Intermediate decisions can still differ. -/
public theorem replay (p : Producer) (a b : Scope R) (xs ys : List Contact)
    (same : ∀ e, e ∈ xs.flatMap (accepted p) ↔ e ∈ ys.flatMap (accepted p)) :
    (run p (.initial, a) xs).1.project p.source =
      (run p (.initial, b) ys).1.project p.source := by
  obtain ⟨_, ok⟩ := witnessed p xs
  rw [receive, receive]
  exact project_eq_of_same_events ok same p.source

/-- The terminal observation carries the original certificate, and the
receiver needs every ordinal before using that certificate. -/
public theorem terminal (p : Producer) (a : Scope R) (xs : List Contact)
    (m : ReportStream.EndMarker (List String) Bool) :
    (run p (.initial, a) xs).1.ready = some m ↔
      p.certifies p.invocation p.source m ∧ .ended m ∈ xs.flatMap (accepted p) ∧
      ∀ i < m.reportCount, ∃ n answer, .report i n answer ∈ xs.flatMap (accepted p) := by
  obtain ⟨_, ok⟩ := witnessed p xs
  rw [receive]
  exact (ready_iff_all_positions ok m).trans
    ⟨fun h => ⟨p.verified m (valid p xs h.1), h⟩, And.right⟩

/-- Neither finish nor receipt of other jobs is a precondition. -/
public theorem dispatch_iff (p : Producer) (s : Checkpoint R) (c : Candidate) :
    (step p s (.attempt c)).1 = some c ↔
      c.work.invocation = p.invocation ∧ Ready (current p s) c := by
  rw [← enabled_iff]
  simp only [step]
  split <;> simp_all

/-- A first dispatch cites an actual delivered ordinal, the original
input observation and a selected output. The post-state installs both
the dispatch record and its charge in the shared authority. -/
public theorem dispatch (p : Producer) (a : Scope R) (xs : List Contact)
    (x : Contact) (c : Candidate)
    (sent : (step p (run p (.initial, a) xs) x).1 = some c) :
    let s := run p (.initial, a) xs
    let next := (step p s x).2.2
    x = .attempt c ∧
      c.work.invocation = p.invocation ∧
      c.work.source = (p.source.id, p.source.effectiveInputs, p.source.provenance) ∧
      (∃ i, .report i c.work.name (.ok c.work.job) ∈ xs.flatMap (accepted p)) ∧
      (∃ path, (c.work.output, path) ∈ c.work.job.outputs) ∧
      Ready (current p s) c ∧
      GrantAuthorization.Live (current p s).reservation.context c.call 0 next ∧
      next.reservation.held = insert (c.key, 0) s.2.reservation.held ∧
      Capacity.withinCapacity next.reservation.context.limit next.reservation.context.charge
        next.reservation.held := by
  intro s next
  cases x with
  | cut | page | refresh => cases sent
  | attempt proposal =>
    change (step p s (.attempt proposal)).1 = some c at sent
    simp only [step] at sent
    split at sent
    · rename_i ok
      cases sent
      have ready := (enabled_iff ..).mp ok.2
      have present := ready.2.2.2.2.2.2.1
      simp only [current, ok.1, Function.update_self] at present
      obtain ⟨_, paths⟩ := (Work.present_iff ..).mp present
      simp only [Work.present, decide_eq_true_eq] at present
      obtain ⟨source, report, _⟩ := present
      rw [State.project, ReportStream.Reports.project_report] at report
      obtain ⟨i, position⟩ := (ReportStream.Reports.report_eq_some_iff ..).mp report
      have retained : Retains s.1 (.report i c.work.name (.ok c.work.job)) := position
      unfold s at retained
      rw [receive] at retained
      obtain ⟨_, witness⟩ := witnessed p xs
      have same : next = (submit (current p s) c).2 := by
        simp [next, step, ok]
      rw [same]
      have grant := admit ready
      refine ⟨rfl, ok.1, ?_, ⟨i, (retains_iff_mem witness _).mp retained⟩, paths,
        ready, grant.2.1, grant.2.2.1, grant.2.2.2.1⟩
      rw [State.project_eq] at source
      exact source.symm
    · cases sent

/-- A prepared candidate does not carry the old worker directory into
the next decision. Even a matching prior discovery cannot reinstate it. -/
public theorem revoked (p : Producer) (s : Checkpoint R) (policy : Policy) (c : Candidate)
    (removed : policy.allowed c.key c.worker c.work = false) :
    let next := (step p s (.refresh policy)).2
    step p next (.attempt c) = (none, next) := by
  intro next
  have denied : ¬ Ready (current p next) c := by
    intro ready
    exact Bool.false_ne_true (removed.symm.trans ready.2.2.2.1)
  simp [← enabled_iff] at denied
  simp [step, denied]

private theorem held (p : Producer) (s : Checkpoint R) (xs : List Contact) :
    s.2.reservation.held ⊆ (run p s xs).2.reservation.held := by
  induction xs generalizing s with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    refine Finset.Subset.trans ?_ (ih (step p s x).2)
    cases x with
    | attempt c =>
      simp only [step]
      split
      · rename_i ok
        have grant := admit ((enabled_iff ..).mp ok.2)
        rw [grant.2.2.1]
        exact Finset.subset_insert ..
      · exact fun _ h => h
    | _ => exact fun _ h => h

/-- Across any intervening discovery contacts, including policy changes,
cuts and other controllers' transactions, the same generation cannot
obtain another first assignment. There are no releases in this session. -/
public theorem no_second_dispatch (p : Producer) (a : Scope R) (xs ys : List Contact)
    (x : Contact) (c rival : Candidate)
    (sent : (step p (run p (.initial, a) xs) x).1 = some c) (same : rival.key = c.key) :
    let next := run p (.initial, a) (xs ++ x :: ys)
    (step p next (.attempt rival)).1 ≠ some rival := by
  intro next again
  have fresh := ((dispatch_iff ..).mp again).2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, charged, _⟩ := dispatch p a xs x c sent
  apply fresh
  change (rival.key, 0) ∈ next.2.reservation.held
  unfold next run
  rw [List.foldl_append, List.foldl_cons]
  apply held p (step p (run p (.initial, a) xs) x).2 ys
  rw [charged, same]
  exact Finset.mem_insert_self ..

namespace Example

public def candidate : Candidate :=
  ⟨⟨1, 0⟩, 7, 1, ⟨4, (1, 2, 3), ["a"], ⟨"drv", [("dev", none)]⟩, "dev"⟩⟩

public def row : Delivery := .report 1 ["a"] (.ok candidate.work.job)

public def producer : Producer where
  invocation := 4
  source := ⟨1, 2, 3⟩
  journal := [row]
  consistent := by
    refine ⟨State.initial.deliver row, ?_, ?_⟩
    · intro e mem
      obtain rfl := List.mem_singleton.mp mem
      exact ReportStream.Reports.receive_fresh _ _ _ _ _ rfl
        (by simp [State.initial, ReportStream.Reports.empty])
        (by simp [State.initial, ReportStream.Reports.empty])
    · simp [row]
  certifies := fun _ _ _ => False
  verified := by simp [row]

public def authority : Scope Unit :=
  ⟨⟨∅, ⟨fun _ => .initial producer.source, fun _ _ _ => true, fun _ _ => true,
    fun _ _ => true, fun _ => 1, fun _ _ => 1⟩⟩, GrantRecovery.State.empty.reserve candidate.key⟩

/-- Reusing the source with the wrong invocation cannot authorize a job.
A matching page can dispatch after a cut, before position zero or a seal. -/
public theorem early_dispatch :
    let start : Checkpoint Unit := (.initial, authority)
    let wrong := run producer start [.page 5 producer.source [row]]
    let right := run producer wrong [.page 4 producer.source [row], .cut]
    (step producer wrong (.attempt candidate)).1 = none ∧ right.1.ready = none ∧
      (step producer right (.attempt candidate)).1 = some candidate := by
  intro start wrong right
  have skipped : wrong = start := by
    simp [wrong, run, step, accepted, producer, State.run]
  have delivered : right = (State.initial.deliver row, authority) := by
    simp [right, skipped, start, run, step, accepted, producer, State.run]
  rw [skipped, delivered, dispatch_iff]
  have absent : enabled (current producer start) candidate = false := by
    simp only [current, start, initial_project]
    decide +revert
  refine ⟨by simp [step, absent], rfl, rfl, ?_⟩
  have atOne : (State.initial.deliver row).reports.positions[1]? =
      some (["a"], .ok candidate.work.job) :=
    ReportStream.Reports.receive_fresh _ _ _ _ _ rfl
      (by simp [State.initial, ReportStream.Reports.empty])
      (by simp [State.initial, ReportStream.Reports.empty])
  have present : candidate.work.present ((State.initial.deliver row).project producer.source) = true := by
    rw [Work.present, decide_eq_true_eq]
    refine ⟨rfl, ?_, by decide⟩
    rw [State.project, ReportStream.Reports.project_report]
    exact (ReportStream.Reports.report_eq_some_iff ..).mpr ⟨1, atOne⟩
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · rfl
  · decide
  · exact Finset.notMem_empty _
  · exact present
  · unfold Capacity.withinCapacity; decide

end Example

end Hydra.CausalAdmission.Discovery
