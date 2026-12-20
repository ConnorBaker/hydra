module

public import HydraSystemLaws.Queue.DurableQueue.HeldService
public import HydraPlacementLaws.Admission.Dispatch
public import HydraAuthorityLaws.Execution.StandingObligation
import all HydraSystemLaws.Queue.DurableQueue.HeldService
import all HydraAuthorityLaws.Execution.GrantAuthorization
import all HydraAuthorityLaws.Execution.StandingObligation
import all HydraAuthority.WorkerExecution

/-! The realized planner choice, grant and caller observation occur in
one global execution. Finite traces have no contacts after termination. -/

namespace Hydra.Controller.HeldService.Admission

open Cslib Filter Hydra.CausalAdmission Hydra.Scheduler Hydra.SchedulerProgress
open Hydra.GrantAuthorization (Live)

variable {S L R : Type} [Fintype R] {ts : LTS S L} {states : ωSequence S} {labels : ωSequence L}

/-- A fixed interpretation of states and transitions for one watched call.
A global step unrelated to the call may give an unavailable contact. -/
public structure Projection (S L R : Type) where
  /-- Caller and shared authority on this cut. -/
  focus : S → Focus R
  /-- Exact retry or matching receipt observation on this transition. -/
  contact : L → Contact
  /-- Concurrent authority effects following the retry. -/
  events : L → Batch

/-- Read a trace from the preparation cut. -/
public def suffix {A B : Type} (f : A → B) (xs : ωSequence A) (start : Nat) : ωSequence B :=
  ⟨fun i => f (xs (start + i))⟩

variable (ts states labels)
variable (view : Projection S L R) (start : Nat) (c : Candidate)
local notation "cuts" => suffix view.focus states start
local notation "calls" => suffix view.contact labels start
local notation "effects" => suffix view.events labels start

/-- No joint opportunity has yet been followed by an observation.
An observed refusal before a lost grant cannot settle it. -/
public def Waiting (states : ωSequence (Focus R)) (contacts : ωSequence Contact)
    (c : Candidate) (n : Nat) : Prop :=
  ∀ g u, g ≤ u → u < n → Hydra.CausalAdmission.Opportunity (states g).authority c (contacts g) →
    contacts u ≠ .observed

/-- Local assumptions after actual preparation. Deadlock exclusion applies
only to reached pending states before recovery. Event histories are needed
only up to and including the first matching observation. -/
public structure Fair (s : Snapshot) (p : Snapshot.Plan) (x : Snapshot.Selection) : Prop where
  /-- The prepared caller has this exact worker, operation and request. -/
  pending : (cuts 0).caller = .pending c.call
  /-- No previous comparison of this operation. -/
  fresh : (cuts 0).record c.call = none
  /-- Neither refusal nor reply loss can strand the pending caller. -/
  enabled : ∀ n, Reached ts states labels (start+n) → Waiting cuts calls c n →
    (cuts n).caller = .pending c.call → ¬ ts.IsTerminal (states (start+n))
  /-- Preserve the watched projections and track all effects after grant.
  Protect the assignment comparison at genuine fresh opportunities. -/
  history : ∀ last, Reached ts states labels (start + (last+1)) → Waiting cuts calls c last →
    Reconciles cuts calls c 0 last ∧ Tracked cuts calls effects c last ∧
    ∀ t ≤ last, Hydra.CausalAdmission.Opportunity (cuts t).authority c (calls t) →
      (cuts t).record c.call = none → (cuts t).authority.completion.authority c.key = .pending none
  /-- Conditional joint service, including permission, compatibility,
  usable inputs and capacity when the authority handles the call. -/
  service : ts.OmegaExecution states labels →
    (∀ t, (cuts t).caller = .pending c.call ∧ (cuts t).record c.call = none) →
    ∃ᶠ b in atTop, ∃ last,
      (∀ t, b ≤ t → t ≤ last → Covered s p x (cuts t).authority c ∧
        (cuts t).authority.completion.authority c.key = .pending none) ∧
      ∃ t, b ≤ t ∧ t ≤ last ∧ calls t ≠ .unavailable
  /-- A caller waiting forever on a recorded grant gets repeated observations. -/
  observe : ts.OmegaExecution states labels →
    (∀ᶠ t in atTop, (cuts t).caller = .pending c.call ∧
      (cuts t).record c.call = some ⟨c.call.request, .granted 0⟩) →
    ∃ᶠ t in atTop, calls t = .observed

/-- A serviced grant followed by actual caller settlement. The original
receipt, pending dispatch, reservation context and allocations are live
at every intervening cut, including the one after observation. -/
public def Recovered : Prop :=
  ∃ g v, Reached ts states labels (start + (v+1)) ∧
    FirstSince 0 (fun t => Hydra.CausalAdmission.Opportunity (cuts t).authority c (calls t)) g ∧
    FirstSince g (fun t => calls t = .observed) v ∧ Admitted (cuts g).authority c ∧
    (cuts (v+1)).caller = .settled c.call (.granted 0) ∧
    ∀ k, g < k → k ≤ v+1 → Live (cuts g).authority.reservation.context c.call 0 (cuts k).authority

variable {ts states labels view start c}

/-- Settlement occurs before or at the terminal cut of a finite run.
On an infinite run, joint service and observation are conditional on
the corresponding stalled caller projections. -/
public theorem Fair.recovered {s : Snapshot} {p : Snapshot.Plan} {x : Snapshot.Selection}
    (fair : Fair ts states labels view start c s p x)
    (planned : s.plan = .ok p) (chosen : x ∈ p.selected)
    (prepared : Reached ts states labels start) (run : Maximal ts states labels) :
    Recovered ts states labels view start c := by
  rcases run with infinite | ⟨n, reached, terminal⟩
  · have joint (waiting : ∀ t, (cuts t).caller = .pending c.call ∧ (cuts t).record c.call = none) :
        ∃ᶠ t in atTop, Hydra.CausalAdmission.Opportunity (cuts t).authority c (calls t) := by
      apply frequently_atTop.mpr
      intro lower
      obtain ⟨b, later, last, budget, t, lo, hi, sent⟩ :=
        frequently_atTop.mp (fair.service infinite waiting) lower
      obtain ⟨cover, current⟩ := budget t lo hi
      have ready := cover.ready (s.plan_valid p planned) chosen (waiting t).2 current
      exact ⟨t, later.trans lo, sent, (Bool.and_eq_true_iff.mp ((enabled_iff ..).mpr ready)).2⟩
    have retry : RecurringRetry cuts calls effects c :=
      ⟨fair.pending, fair.fresh, fun last => fair.history last (fun i _ => infinite i),
        joint, fair.observe infinite⟩
    obtain ⟨g, v, grant, seen, admitted, known, live⟩ := retry.settles
    exact ⟨g, v, fun i _ => infinite i, grant, seen, admitted, known, live⟩
  · have lower : start ≤ n := le_of_not_gt fun lt => terminal _ _ (prepared n lt)
    by_contra missing
    have still (i : Nat) (le : start + i ≤ n) :
        (cuts i).caller = .pending c.call ∧ Waiting cuts calls c i := by
      induction i with
      | zero => exact ⟨fair.pending, fun _ _ _ h => by omega⟩
      | succ i ih =>
        have before := (ih (by omega)).2
        have here : Reached ts states labels (start + (i+1)) :=
          fun k lt => reached k (lt.trans_le le)
        obtain ⟨steps, tracked, current⟩ := fair.history i here before
        rcases steps.pending_or_granted fair.pending fair.fresh tracked current with
          ⟨waiting, unheard⟩ | ⟨g, v, grant, seen, hi, admitted, known, live⟩
        · exact ⟨waiting, fun g u a b => unheard g u a (Nat.le_of_lt_succ b)⟩
        have eq : v = i := le_antisymm hi (le_of_not_gt fun lt =>
          before g v seen.1 lt grant.2.1 seen.2.1)
        subst v
        exact (missing ⟨g, i, here, grant, seen, admitted, known, live⟩).elim
    obtain ⟨pending, unheard⟩ := still (n-start) (by omega)
    have stop := fair.enabled (n-start) (by rwa [Nat.add_sub_of_le lower]) unheard pending
    exact stop (by rwa [Nat.add_sub_of_le lower])

/-- The caller learns the exact receipt while the corresponding dispatch
and allocation still exist. This global contact precedes every terminal
cut of the execution. -/
public theorem Recovered.dispatch (done : Recovered ts states labels view start c) :
    ∃ j ≥ start, Reached ts states labels (j+1) ∧ view.contact (labels j) = .observed ∧
      (∀ n, ts.IsTerminal (states n) → j < n) ∧
      let final := view.focus (states (j+1))
      final.caller = .settled c.call (.granted 0) ∧
      final.authority.completion.records (c.key, c.operation) =
        some ⟨c.call.request, .granted 0⟩ ∧
      final.authority.completion.pendingDispatch c.key =
        some ⟨c.operation, c.worker, 0, c.call.request.descriptor⟩ ∧
      (c.key, 0) ∈ final.authority.reservation.held := by
  obtain ⟨g, v, reached, _, seen, _, known, live⟩ := done
  have held := live (v+1) (Nat.lt_succ_of_le seen.1) le_rfl
  obtain ⟨record, dispatch⟩ := live_binding held
  refine ⟨start+v, by omega, reached, seen.2.1, ?_, known, record, dispatch, ?_⟩
  · intro n terminal
    exact lt_of_not_ge fun le => terminal _ _ (reached n (by omega))
  · exact held.2.2.2 (by simp [Candidate.call])

variable {n : Nat} {i : Fin (n+1)} {snapshots : Nat → Snapshot}

/-- A visible row is eligible when it has room after the predecessor
allowance and is submitted in the declared order on a covering page. -/
public def registration (w : Visits.Watch i snapshots) (next : S → Nat) (pending : S → Prop) :
    Watch S :=
  ⟨next, pending, fun t => w.submitted t ∧
    Visits.Room (snapshots (Visits.slot i t)) (w.offers t) (w.allowance t)⟩

/-- The transition actually consumes the eligible source revision. -/
public def Wins (w : Visits.Watch i snapshots) (next : S → Nat) (pending : S → Prop)
    (states : ωSequence S) (j : Nat) :=
  (registration w next pending).Visit (fun t => (w.page t).visits w.rank)
    (states j) (states (j+1))

/-- The first eligible winning visit to a realization selects an actual
alternative. The adapter must retain this choice through preparation and
identify the exact candidate. Recovery then occurs on the same execution. -/
public theorem first_fit (run : Maximal ts states labels)
    (w : Visits.Watch i snapshots) (kind : w.kind = .realization)
    (next : S → Nat) (pending : S → Prop)
    (fair : (registration w next pending).Fair
      (fun t => (w.page t).visits w.rank) ts states labels)
    (window : ts.OmegaExecution states labels → (∀ j, pending (states j)) →
      ∃ start ≥ next (states 0), ∀ t, start ≤ t → t ≤ start + (w.page start).delay w.rank →
        Visits.Step w.rank (w.page t) (w.page (t+1)) ∧
        (registration w next pending).eligible t)
    (key : Completion.Key) (work : Work)
    (operation worker : Nat → Snapshot.Alternative → Nat)
    (prepare : ∀ j, Reached ts states labels (j+1) → FirstSince 0 (Wins w next pending states) j →
      let t := next (states j)
      ∀ p, (snapshots (Visits.slot i t)).plan = .ok p →
      ∀ a ∈ (w.offers t).toList, Snapshot.Selection.mk w.id .realization a ∈ p.selected →
        let c : Candidate := ⟨key, operation t a, worker t a, work⟩;
          Fair ts states labels view (j+1) c (snapshots (Visits.slot i t)) p
            ⟨w.id, .realization, a⟩) :
    ∃ j, Reached ts states labels (j+1) ∧ FirstSince 0 (Wins w next pending states) j ∧
      let t := next (states j)
      ∃ p, (snapshots (Visits.slot i t)).plan = .ok p ∧
      ∃ a ∈ (w.offers t).toList, Snapshot.Selection.mk w.id .realization a ∈ p.selected ∧
      let c : Candidate := ⟨key, operation t a, worker t a, work⟩;
        (view.focus (states (j+1))).caller = .pending c.call ∧
        Recovered ts states labels view (j+1) c := by
  classical
  have hit : ∃ j, Reached ts states labels (j+1) ∧ Wins w next pending states j := by
    apply fair.visit run
    intro infinite waiting
    obtain ⟨b, later, budget⟩ := window infinite waiting
    obtain ⟨t, lo, hi, visit⟩ := Visits.bounded (pages := w.page) (k := w.rank) b
      (fun u ge le => (budget u ge le).1)
    refine ⟨b, later, (w.page b).delay w.rank, ⟨(budget b le_rfl (by omega)).2, ?_⟩,
      t-b, by omega, ?_⟩
    · intro d h _ _
      exact (budget (b+d+1) (by omega) (by omega)).2
    · rwa [Nat.add_sub_of_le lo]
  let j := Nat.find hit
  obtain ⟨reached, won⟩ := Nat.find_spec hit
  have first : FirstSince 0 (Wins w next pending states) j :=
    ⟨Nat.zero_le _, won, fun u _ lt earlier =>
      Nat.find_min hit lt ⟨fun k le => reached k (by omega), earlier⟩⟩
  obtain ⟨_, _, ⟨submitted, room⟩, visited⟩ := won
  have chosen := Visits.selected
    (submitted visited (List.ne_nil_of_mem room.choose_spec.1)) room
  rw [kind] at chosen
  obtain ⟨p, planned, a, offered, selected⟩ := chosen
  have retry := prepare j reached first p planned a offered selected
  exact ⟨j, reached, first, p, planned, a, offered, selected,
    retry.pending, retry.recovered planned selected reached run⟩

open Hydra.StandingObligation in
/-- Expiry can leave a pending journal entry without a startable task.
Such a row alone cannot establish persistent eligibility. -/
public theorem expired_without_start {Occurrence Job : Type} {policy : Policy Occurrence Job}
    {journal : Hydra.Semantics.TwoStageLedger.Journal (Completion.Key × Occurrence)}
    {now : Nat} {active : Set Completion.Key} {key : Completion.Key} {x : Occurrence} {job : Job}
    {batch : Set (Completion.Key × Occurrence)}
    (lapsed : ∀ k y, ((k,y),job) ∈ policy.supports → policy.expires (k,y) ≤ now)
    (selected : (key,x) ∈ batch) (unpaid : (key,x) ∉ journal.acknowledged) :
    (key,x) ∈ (journal.record batch).recover.pending ∧
      (reconcile True (owing policy (journal.record batch) now) active job .pending).start =
        (.unavailable, .quiescent) := by
  classical
  obtain ⟨waiting, expiredNow⟩ := expired (active := active) lapsed selected unpaid
  exact ⟨waiting, by simp [reconcile, expiredNow, WorkerExecution.Phase.advance,
    WorkerExecution.Phase.start]⟩

end Hydra.Controller.HeldService.Admission
