module

public import HydraPlacementLaws.Admission.Dispatch
public import HydraSemantics.KeysetScan
import HydraPlacementLaws.Admission.FramedPolling
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.GrantRecovery
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraAuthorityLaws.Execution.AuthorizedCompletion

/-! Held pages and service of a remembered dispatch. The time index
counts winning scan calls. The supplied cuts and projected rows must
come from the same scan history. Worker service and report retention
are separate from the page algorithm.

The observation at a successful held poll is local to that step.
Follow its authority through later grant, reserve and resolution batches.
An adapter must supply one authentic order across recovery. -/

namespace Hydra.CausalAdmission.Held

open Cslib Scheduler SchedulerProgress Completion Filter
open GrantAuthorization (Live)
open Hydra.Semantics.KeysetScan (Sweep)

section Top

variable {K : Type} [LinearOrder K] {R : Type} {c : Candidate}
  {run : ωSequence (Scope R)} {available : ωSequence Bool}
  {report : ωSequence (Candidate → Option Outcome)} {accept : Work → Outcome → Bool}
  {pages : ωSequence (List (K × Candidate))} {key : K}

/-- Number of calls that can precede the target. An empty suffix
restarts on the same call. The target call itself needs service too. -/
@[expose] public def budget (key : K) (old fresh : Sweep K) : Nat :=
  (old.possible.filter (old.cursor 0 < ·)).card + (fresh.possible.filter (· < key)).card

/-- Winning page calls starting partway through a round. Keys come from
the actual old and new cuts. In the new round the watched tuple identifies
the exact dispatch. Faithfully decoding rows and retaining winning cursors
are adapter obligations. -/
public structure Window (pages : ωSequence (List (K × Candidate))) (key : K) (c : Candidate)
    (start : Nat) (old fresh : Sweep K) : Prop where
  low : fresh.cursor 0 < key
  visible : ∀ i, fresh.cursor i < key → key ∈ fresh.visible i
  prior : ∀ n, (∀ i < n, old.rows i ≠ []) → old.rows n ≠ [] →
    (pages (start + n)).map Prod.fst = old.rows n
  restart : ∀ n, old.rows n = [] → (∀ i < n, old.rows i ≠ []) →
    ∀ m, (∀ i < m, fresh.rows i ≠ []) → fresh.rows m ≠ [] → n + m ≤ budget key old fresh →
      (pages (start + (n + m))).map Prod.fst = fresh.rows m ∧
      ∀ other, (key, other) ∈ pages (start + (n + m)) → other = c

/-- Service of the watched worker when its exact row appears. -/
@[expose] public def contact (pages : ωSequence (List (K × Candidate))) (key : K)
    (c : Candidate) (available : ωSequence Bool) : ωSequence Bool :=
  ⟨fun t => decide ((key, c) ∈ pages t) && available t⟩

/-- The bound is local to this pair of rounds. Later rounds can grow. -/
public theorem Window.hit {start : Nat} {old fresh : Sweep K}
    (w : Window pages key c start old fresh)
    (ready : ∀ d ≤ budget key old fresh, available (start + d) = true) :
    ∃ d ≤ budget key old fresh, contact pages key c available (start + d) = true := by
  obtain ⟨n, m, empty, prior, prefixPages, found, bound⟩ :=
    Sweep.held_revisit old fresh key w.low w.visible
  obtain ⟨rows, unique⟩ := w.restart n empty prior m prefixPages (List.ne_nil_of_mem found) bound
  rw [← rows] at found
  obtain ⟨⟨_, other⟩, mem, rfl⟩ := List.mem_map.mp found
  have eq := unique other mem
  subst other
  exact ⟨n + m, bound, by simp [contact, mem, ready _ bound]⟩

/-- A perpetually pending dispatch has arbitrarily late intervals of
service covering a complete revisit and an acceptable result retained
after its first observation. -/
@[expose] public def Service (old fresh : Nat → Sweep K)
    (pages : ωSequence (List (K × Candidate))) (key : K)
    (c : Candidate) (available : ωSequence Bool) (run : ωSequence (Scope R))
    (report : ωSequence (Candidate → Option Outcome)) (accept : Work → Outcome → Bool) : Prop :=
  (∀ t, (run t).completion.pendingDispatch c.key =
    some ⟨c.operation, c.worker, 0, c.call.request.descriptor⟩) →
    (∀ start, Window pages key c start (old start) (fresh start)) ∧
    (∃ᶠ start in atTop,
      ∀ d ≤ budget key (old start) (fresh start), available (start + d) = true) ∧
    (∃ t o, report t c = some o ∧ accept c.work o = true) ∧
    (∀ t o, report t c = some o → accept c.work o = true → report (t+1) c = some o)

variable {old fresh : Nat → Sweep K}

/-- Derive joint polling fairness from page turnover and retained evidence. -/
public theorem Service.continuing (fair : Service old fresh pages key c available run report accept) :
    Continuing accept c run (contact pages key c available) report := by
  intro pending
  obtain ⟨windows, often, ⟨t, o, result, ok⟩, keep⟩ := fair pending
  constructor
  · apply frequently_atTop.mpr
    intro n
    obtain ⟨start, after, ready⟩ := frequently_atTop.mp often n
    obtain ⟨d, _, hit⟩ := (windows start).hit ready
    exact ⟨start + d, by omega, hit⟩
  · refine eventually_atTop.mpr ⟨t, fun i later => ⟨o, ?_, ok⟩⟩
    induction i, later using Nat.le_induction with
    | base => exact result
    | succ i _ ih => exact keep i o ih ok

variable [Fintype R] {states : ωSequence (Focus R)} {contacts : ωSequence Contact}

/-- The exact grant recovered through retries reaches a policy decision
without releasing the reservation. No physical execution or settlement
follows from this service assumption. -/
public theorem decision {s : Snapshot} {p : Snapshot.Plan} {x : Snapshot.Selection}
    {events intervening : ωSequence Batch} {resume service response : Nat}
    (retry : Retry s p x c states contacts resume service response)
    (planned : s.plan = .ok p) (chosen : x ∈ p.selected)
    (track : Tracked states contacts events c (resume + service + response))
    (handoff : run 0 = (states (resume + service + response + 1)).authority)
    (steps : Polls accept c run (contact pages key c available) report intervening)
    (fair : Service old fresh pages key c available run report accept) :
    (states (resume + service + response + 1)).caller = .settled c.call (.granted 0) ∧
    ∃ first, first ≤ resume + service ∧ Admitted (states first).authority c ∧
      Live (states first).authority.reservation.context c.call 0 (run 0) ∧
      ∃ t o, (key, c) ∈ pages t ∧ available t = true ∧
        report t c = some o ∧ accept c.work o = true ∧
        Live (states first).authority.reservation.context c.call 0 (run t) ∧
        attempt accept c (run t) true (report t) = some (.committed, run (t+1)) ∧
        (run (t+1)).completion.authority c.key = .terminal 0 o ∧
        (run (t+1)).reservation = (run t).reservation := by
  obtain ⟨known, first, early, admitted, held, t, o, hit, evidence, ok, live, commit, final⟩ :=
    retry.decision planned chosen track handoff steps fair.continuing
  rw [hit] at commit
  simp [contact] at hit
  exact ⟨known, first, early, admitted, held, t, o, hit.1, hit.2, evidence, ok, live, commit, final⟩

private def pair : Sweep Nat where
  possible := {1, 2}
  visible := fun _ => [1, 2]
  cursor := fun n => min n 2
  limit := fun _ => 1
  bounded := by simp
  ordered := by simp
  positive := by simp
  step := by rintro (_ | _ | n) h <;> first | rfl | exact absurd rfl (by simp at h; exact h)

private def remaining : Sweep Nat :=
  { pair with
    cursor := fun n => pair.cursor (n+1)
    step := fun n => pair.step (n+1) }

private def exhausted : Sweep Nat where
  possible := {1, 2}
  visible := fun _ => [1, 2]
  cursor := fun _ => 2
  limit := fun _ => 1
  bounded := by simp
  ordered := by simp
  positive := by simp
  step := fun _ h => (h rfl).elim

/-- With one key per call, even serving every call strictly before the
bound in arbitrarily late rounds can miss the exact dispatch forever.
The report remains acceptable and the same allocation stays live. -/
public theorem missed_page {scope : Scope R} {ctx : Context R}
    (live : Live ctx c.call 0 scope) (o : Outcome) (ok : accept c.work o = true)
    (other : Candidate) :
    ∃ (pages : ωSequence (List (Nat × Candidate))) (available : ωSequence Bool)
        (run : ωSequence (Scope R)) (report : ωSequence (Candidate → Option Outcome))
        (old : Nat → Sweep Nat) (fresh : Sweep Nat),
      Polls accept c run (contact pages 2 c available) report ⟨fun _ => []⟩ ∧
      (∀ start, Window pages 2 c start (old start) fresh) ∧
      (∀ i, pages (2*i) = [(1, other)] ∧ pages (2*i+1) = [(2, c)]) ∧
      (∃ᶠ start in atTop, budget 2 (old start) fresh = 1 ∧
        ∀ d < budget 2 (old start) fresh, available (start + d) = true) ∧
      ∀ t, Live ctx c.call 0 (run t) ∧ report t c = some o ∧ accept c.work o = true ∧
        attempt accept c (run t) (contact pages 2 c available t) (report t) = none := by
  let run : ωSequence (Scope R) := ⟨fun _ => scope⟩
  let pages : ωSequence (List (Nat × Candidate)) :=
    ⟨fun t => if t % 2 = 0 then [(1, other)] else [(2, c)]⟩
  let available : ωSequence Bool := ⟨fun t => decide (t % 2 = 0)⟩
  let report : ωSequence (Candidate → Option Outcome) :=
    ⟨fun _ target => if target = c then some o else none⟩
  have skip : ∀ t, attempt accept c (run t) (contact pages 2 c available t) (report t) = none := by
    intro t
    by_cases h : t % 2 = 0 <;> simp [attempt, contact, pages, available, h]
  have size : budget 2 exhausted pair = 1 := by decide
  let old := fun t : Nat => if t % 2 = 0 then exhausted else remaining
  refine ⟨pages, available, run, report, old, pair, ?_, ?_, ?_, ?_,
    fun t => ⟨live, by simp [report], ok, skip t⟩⟩
  · intro t _
    rw [skip]
    exact ⟨by simp, rfl⟩
  · intro start
    constructor
    · exact Nat.zero_lt_succ _
    · intro _ _
      exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
    · intro n prior nonempty
      by_cases h : start % 2 = 0
      · simp only [old, h] at nonempty; exact (nonempty rfl).elim
      · simp only [old, h] at prior nonempty ⊢
        have zero : n = 0 := by_contra fun hn => prior 1 (by
          have : n ≠ 1 := fun h1 => nonempty (h1 ▸ rfl)
          omega) rfl
        simp [pages, zero, h]; rfl
    · intro n empty prior m earlier nonempty _
      have reset : (start + n) % 2 = 0 := by
        by_cases h : start % 2 = 0
        · simp only [old, h] at prior
          have : n = 0 := by_contra fun hn => prior 0 (by omega) rfl
          omega
        · simp only [old, h] at prior empty
          have : n ≠ 0 := by rintro rfl; contradiction
          have : n ≤ 1 := by_contra fun hn => prior 1 (by omega) rfl
          omega
      have cases : m = 0 ∨ m = 1 := by
        by_contra h
        have : m ≠ 2 := by rintro rfl; exact nonempty rfl
        exact earlier 2 (by omega) rfl
      rcases cases with rfl | rfl <;> [simp [pages, reset]; simp [pages, ← Nat.add_assoc, reset, Nat.add_mod]] <;> rfl
  · intro i
    simp [pages]
  · apply frequently_atTop.mpr
    intro i
    refine ⟨2*i, by omega, ?_⟩
    simp [old, size, available]

end Top

/-! ### Persistence across recovery batches -/

section Persistence

variable {R : Type} {c : Candidate} {o : Outcome} {run : ωSequence (Scope R)}

/-- A terminal decision retains the operation and full grant request.
The reservation may subsequently change. -/
@[expose] public def Recorded (c : Candidate) (o : Outcome) (s : Scope R) : Prop :=
  s.completion.authority c.key = .terminal 0 o ∧
  s.completion.latest c.key = some c.operation ∧
  s.completion.records (c.key, c.operation) = some ⟨c.call.request, .granted 0⟩

/-- Require the next sampled completion to extend each terminal sample by
a finite batch of completion operations. Empty batches allow other activity. -/
@[expose] public def Ordered (c : Candidate) (run : ωSequence (Scope R)) : Prop :=
  ∀ t o, (run t).completion.authority c.key = .terminal 0 o →
    Relation.ReflTransGen GrantRecovery.State.Step (run t).completion (run (t+1)).completion

private theorem terminal_batch {Op Claim D : Type*} [DecidableEq Op] [DecidableEq Claim]
    [DecidableEq D] {a b : GrantRecovery.State Op Claim D} {k : Key}
    (steps : Relation.ReflTransGen GrantRecovery.State.Step a b)
    (closed : a.authority k = .terminal 0 o) :
    b.authority k = .terminal 0 o ∧ b.latest k = a.latest k := by
  induction steps with
  | refl => exact ⟨closed, rfl⟩
  | @tail before after _ step ih =>
    obtain ⟨done, same⟩ := ih
    cases step with
    | reserve key =>
      unfold GrantRecovery.State.reserve Authorized.State.reserve
      by_cases eq : k = key
      · subst key; simp [done, same]
      · split <;> simp [eq, done, same]
    | grant key op req =>
      unfold GrantRecovery.State.grant
      split <;> try exact ⟨done, same⟩
      by_cases eq : k = key
      · subst key; simp [GrantRecovery.State.remember, Authorized.State.assign, done, same]
      · simp only [GrantRecovery.State.remember, Authorized.State.assign, Prod.map, id_eq]
        split <;> [split <;> rename_i h <;> simp [eq, done, same, h]; exact ⟨done, same⟩]
    | resolve key claimant assignment outcome =>
      unfold GrantRecovery.State.resolve
      split <;> try exact ⟨done, same⟩
      split <;> try exact ⟨done, same⟩
      by_cases eq : k = key
      · subst key; simp [Authorized.State.resolve, done, same]; split <;> exact done
      · simp only [Authorized.State.resolve, Prod.map, id_eq]
        split <;> [exact ⟨done, same⟩; split <;> simp [eq, done, same]; split <;> exact ⟨done, same⟩]

/-- Both kinds of replay remain possible. Neither a late grant retry nor
the terminal receipt makes the assignment eligible for dispatch again. -/
public theorem Recorded.replay {s : Scope R} (known : Recorded c o s) :
    s.completion.pendingDispatch c.key = none ∧
    s.completion.grant c.key c.operation c.call.request = (.recorded (.granted 0), s.completion) ∧
    s.completion.resolve c.key c.worker 0 o = (.alreadyCommitted, s.completion) := by
  obtain ⟨done, latest, stored⟩ := known
  simp [GrantRecovery.State.pendingDispatch, GrantRecovery.State.grant, stored,
    GrantRecovery.Record.classify, GrantRecovery.State.resolve, GrantRecovery.State.currentRecord,
    Authorized.State.resolve, done, latest, Candidate.call] at *

public theorem Ordered.persistent {t : Nat} (order : Ordered c run)
    (recorded : Recorded c o (run t)) : ∀ i ≥ t, Recorded c o (run i) := by
  intro i after
  induction i, after using Nat.le_induction with
  | base => exact recorded
  | succ i _ prev =>
    have steps := order i o prev.1
    obtain ⟨done, same⟩ := terminal_batch steps prev.1
    exact ⟨done, same.trans prev.2.1, GrantRecovery.State.records_survive_steps steps prev.2.2⟩

private theorem recorded_of_attempt {ctx : Context R} {s next : Scope R}
    {accept : Work → Outcome → Bool} {report : Candidate → Option Outcome}
    (live : Live ctx c.call 0 s) (got : report c = some o)
    (commit : attempt accept c s true report = some (.committed, next)) :
    Recorded c o next := by
  have answer : decideJob accept s c o = some (.committed, next) := by simpa [attempt, got] using commit
  have pending := (decision_safe answer).2.1
  have done := (decision_safe answer).2.2.2.2
  have latest : s.completion.latest c.key = some c.operation := by
    unfold GrantRecovery.State.pendingDispatch at pending
    split at pending <;> try contradiction
    rename_i source
    split at pending <;> try contradiction
    unfold GrantRecovery.State.currentRecord at source
    cases h : s.completion.latest c.key <;> simp [h] at source
    obtain ⟨_, _, rfl, _⟩ := source
    exact congrArg (fun d => some d.operation) (Option.some.inj pending)
  unfold decideJob at answer
  split at answer <;> try contradiction
  obtain ⟨rfl⟩ := congrArg Prod.snd (Option.some.inj answer)
  refine ⟨done, ?_⟩
  unfold GrantRecovery.State.resolve; split <;> [exact ⟨latest, (live_binding live).1⟩;
    (split <;> exact ⟨latest, (live_binding live).1⟩)]

/-- One shared cut suffices for a fixed finite roster. Each candidate has
its own commit turn and accepted outcome. The same grant and decision
remain recorded at every sample from that cut, even if holds change. -/
public theorem stable_roster {ctx : Context R} {roster : Set Candidate}
    {accept : Work → Outcome → Bool} {report : ωSequence (Candidate → Option Outcome)}
    (finite : roster.Finite) (calls : Candidate → ωSequence Bool)
    (initial : ∀ c ∈ roster, Live ctx c.call 0 (run 0))
    (steps : ∀ c ∈ roster, FramedPolls accept c run (calls c) report)
    (fair : ∀ c ∈ roster, Continuing accept c run (calls c) report)
    (order : ∀ c ∈ roster, Ordered c run) :
    ∃ cut : Nat, ∀ c ∈ roster, ∃ t < cut, ∃ o,
      calls c t = true ∧ report t c = some o ∧ accept c.work o = true ∧
      Live ctx c.call 0 (run t) ∧
      attempt accept c (run t) true (report t) = some (.committed, run (t+1)) ∧
      (run (t+1)).reservation = (run t).reservation ∧
      ∀ n ≥ cut, Recorded c o (run n) := by
  obtain ⟨cut, past⟩ := (FramedPolls.finite_decisions finite calls initial steps fair).exists
  refine ⟨cut, fun c member => ?_⟩
  obtain ⟨t, before, o, hit, got, ok, live, commit, _, held⟩ := past c member
  rw [hit] at commit
  exact ⟨t, before, o, hit, got, ok, live, commit, held, fun n later =>
    (order c member).persistent (recorded_of_attempt live got commit) n (before.trans_le later)⟩

variable {K : Type} [LinearOrder K] [Fintype R]
  {old fresh : Nat → Sweep K} {pages : ωSequence (List (K × Candidate))} {key : K}
  {available : ωSequence Bool} {report : ωSequence (Candidate → Option Outcome)}
  {accept : Work → Outcome → Bool} {states : ωSequence (Focus R)} {contacts : ωSequence Contact}

/-- Once service reaches a decision, every later sampled completion keeps
the same operation, assignment and outcome. This concerns complete samples
of the supplied history, with no assertion about later physical holds. -/
public theorem stable_decision {s : Snapshot} {p : Snapshot.Plan} {x : Snapshot.Selection}
    {events intervening : ωSequence Batch} {resume service response : Nat}
    (retry : Retry s p x c states contacts resume service response)
    (planned : s.plan = .ok p) (chosen : x ∈ p.selected)
    (track : Tracked states contacts events c (resume + service + response))
    (handoff : run 0 = (states (resume + service + response + 1)).authority)
    (steps : Polls accept c run (contact pages key c available) report intervening)
    (fair : Service old fresh pages key c available run report accept)
    (order : Ordered c run) :
    ∃ t o, (key, c) ∈ pages t ∧ available t = true ∧
      report t c = some o ∧ accept c.work o = true ∧
      attempt accept c (run t) true (report t) = some (.committed, run (t+1)) ∧
      ∀ i > t, Recorded c o (run i) := by
  obtain ⟨_, _, _, _, _, t, outcome, row, ready, got, ok, live, commit, _⟩ :=
    decision retry planned chosen track handoff steps fair
  exact ⟨t, outcome, row, ready, got, ok, commit,
    order.persistent (recorded_of_attempt live got commit)⟩

private def single (cursor : Nat) : Sweep Nat where
  possible := {1}
  visible := fun _ => [1]
  cursor := fun n => min (cursor + n) 1
  limit := fun _ => 1
  bounded := by simp
  ordered := by simp
  positive := by simp
  step := by
    intro n _
    rw [Nat.min_eq_right (by omega : 1 ≤ cursor + (n+1))]
    rcases Nat.eq_zero_or_pos (cursor + n) with h | h <;> [rw [h]; rw [Nat.min_eq_right h]] <;> rfl

/-- Constant positive service and retained evidence allow a rollback at
every other sample when the polling law alone constrains the authority.
The same grant commits repeatedly, even with a zero-delay revisit. -/
public theorem rollback {scope : Scope R} {ctx : Context R}
    (live : Live ctx c.call 0 scope) (ok : accept c.work o = true) :
    ∃ (run : ωSequence (Scope R)) (pages : ωSequence (List (Nat × Candidate)))
        (report : ωSequence (Candidate → Option Outcome)) (old fresh : Sweep Nat),
      budget 1 old fresh = 0 ∧
      (∀ t, Window pages 1 c t old fresh ∧ (1, c) ∈ pages t ∧ report t c = some o) ∧
      Polls accept c run (contact pages 1 c ⟨fun _ => true⟩) report ⟨fun _ => []⟩ ∧
      ¬ Ordered c run ∧
      ∀ t, run (2*t) = scope ∧ Recorded c o (run (2*t+1)) ∧
        attempt accept c (run (2*t)) true (report (2*t)) = some (.committed, run (2*t+1)) := by
  let next := { scope with completion := (scope.completion.resolve c.key c.worker 0 o).2 }
  let run : ωSequence (Scope R) := ⟨fun i => if i % 2 = 0 then scope else next⟩
  let pages : ωSequence (List (Nat × Candidate)) := ⟨fun _ => [(1, c)]⟩
  let report : ωSequence (Candidate → Option Outcome) :=
    ⟨fun _ target => if target = c then some o else none⟩
  have hit : ∀ i, report i c = some o := by simp [report]
  have reply : decideJob accept scope c o =
      some ((scope.completion.resolve c.key c.worker 0 o).1, next) := by
    simp [decideJob, ok, (live_binding live).2, next]
  have committed := (decision_safe reply).2.2.1
  rw [committed] at reply
  have commit (i : Nat) : attempt accept c scope true (report i) = some (.committed, next) := by
    simpa [attempt, hit] using reply
  have stored := recorded_of_attempt live (hit 0) (commit 0)
  have pending := (live_binding live).2
  refine ⟨run, pages, report, single 1, single 0, by decide, ?_, ?_, ?_, ?_⟩
  · intro t
    refine ⟨⟨Nat.zero_lt_succ _, fun _ _ => List.mem_singleton_self _, fun n _ h => ?_,
        fun n _ _ m _ _ b => ?_⟩, by simp [pages], hit t⟩
    · have : (single 1).cursor n = 1 := Nat.min_eq_right (by omega)
      simp only [Sweep.rows, this] at h; exact (h rfl).elim
    · have : budget 1 (single 1) (single 0) = 0 := by decide
      have : m = 0 := by omega
      subst m; simp [pages]; rfl
  · intro t current
    by_cases even : t % 2 = 0
    · have odd : (t+1)%2 ≠ 0 := by omega
      simp [contact, pages, run, even, odd, commit]
    · simp [run, even, stored.replay.1] at current
  · intro order
    have seen : Recorded c o (run 1) := stored
    have closed := (order.persistent seen 2 (by decide)).replay.1
    cases pending.symm.trans closed
  · intro t
    simp [run, stored, commit]

end Persistence

end Hydra.CausalAdmission.Held
