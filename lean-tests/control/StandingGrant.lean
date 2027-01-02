module

import all HydraSystemLaws.Queue.DurableQueue.HeldService
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice.Pattern
import Std.Data.HashMap.Lemmas
import Batteries.Data.Except

/-! Nonexpiry alone would not imply live demand. One invocation supplies both
an unpaid reason and the work of a watched realization. Remove its accepted
report at reservation, keeping the plan, visit and observed contact fixed.
These are finite model runs, not provider or worker executions. -/

open Cslib Hydra Hydra.CausalAdmission Hydra.Scheduler Hydra.SchedulerProgress
open Hydra.Controller.HeldService Hydra.Controller.HeldService.Admission
open Hydra.Semantics.Temporal (FirstSince Maximal Reached)
open Hydra.StandingObligation

namespace StandingGrant

private def offer : Snapshot.Alternative := ⟨"op7", "worker1", #[1]⟩
private def request : Snapshot.Request := ⟨"build", .realization, #[offer]⟩
private def choice : Snapshot.Selection := ⟨request.id, .realization, offer⟩
private def snapshot : Snapshot :=
  ⟨"cut", #[⟨"slot", 1, 0⟩], #[request]⟩
private def watch : Visits.Watch (0 : Fin 1) (fun _ => snapshot) :=
  ⟨0, request.id, request.kind, fun _ => ⟨0, 1, 1⟩, fun _ => request.alternatives, fun _ _ => 0⟩

-- Reduce concrete nonblank names through the String pattern laws rather than
-- evaluating the search procedures or the schema's hash table in the kernel.
private theorem nonblank (s : String) (h : s ≠ "" ∧ s.toList.head?.any Char.isWhitespace = false ∧
    s.toList.getLast?.any Char.isWhitespace = false) : s.trimAscii.isEmpty = false := by
  unfold String.trimAscii String.Slice.trimAscii String.Slice.trimAsciiStart
    String.Slice.trimAsciiEnd
  rw [String.Slice.dropWhile_eq_self, String.Slice.dropEndWhile_eq_self, String.isEmpty_toSlice]
  · exact String.isEmpty_eq_false_iff.mpr h.1
  · rw [String.Slice.endsWith_bool_eq_getLast?, String.copy_toSlice]; exact h.2.2
  · rw [String.Slice.startsWith_bool_eq_head?, String.copy_toSlice]; exact h.2.1

private theorem schema : snapshot.check = .ok () := by
  simp (disch := decide) only [snapshot, request, offer, Snapshot.check, Snapshot.checkIndex,
    Snapshot.requireNames, List.foldlM_toArray, List.foldlM_cons, List.foldlM_nil,
    List.forIn_toArray, List.forIn_cons, Std.HashMap.containsThenInsertIfNew_fst,
    Std.HashMap.contains_emptyWithCapacity, nonblank, Bool.false_eq_true, ↓reduceIte,
    bind_pure, pure_bind]
  rfl

private def c : Candidate :=
  ⟨⟨31, 2⟩, 7, 1, ⟨4, (1, 2, 3), [watch.id], ⟨"drv", [("dev", none)]⟩, "dev"⟩⟩
private def initial : Reports := .initial ⟨1, 2, 3⟩
private def reports := (initial.offer ["build"] (.ok c.work.job)).2
private def scope (p : Reports) : Scope (Fin 1) :=
  let context : Context (Fin 1) := {
    reports := fun i => if i = c.work.invocation then p else initial
    allowed := fun k w d => decide ((k, w, d) = (c.key, c.worker, c.work))
    compatible := fun w job => decide ((w, job) = (1, c.work.job))
    usable := fun _ d => decide (d.source = (1, 2, 3))
    limit := fun _ => 1
    charge := fun _ _ => 1 }
  ⟨⟨∅, context⟩, Completion.GrantRecovery.State.empty.reserve c.key⟩

-- Cut 0: registration pending. Cut 1: prepared and fresh. Cut 2: stop
-- after the observed retry, with no intervening authority events.
private def states : ωSequence Nat := ⟨id⟩
private def labels : ωSequence Contact := ⟨fun | 1 => .observed | _ => .unavailable⟩
private def ts : LTS Nat Contact :=
  ⟨fun i l j => i < 2 ∧ j = i + 1 ∧ l = if i = 0 then .unavailable else .observed⟩
private theorem reached : Reached ts states labels 2 := by
  intro i lt
  refine ⟨lt, rfl, ?_⟩
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;> rfl
private theorem terminal : ts.IsTerminal (states 2) := fun _ _ h => Nat.lt_irrefl 2 h.1
private theorem run : Maximal ts states labels := .inr ⟨2, reached, terminal⟩
private theorem finite : ¬ ts.OmegaExecution states labels := fun h => terminal _ _ (h 2)

private def prepared (p : Reports) : Focus (Fin 1) :=
  ⟨scope p, GrantProposal.State.unprepared.advance (.prepare c.call)⟩
private def view (p : Reports) : Projection Nat Contact (Fin 1) where
  focus
    | 0 => ⟨scope p, .unprepared⟩
    | 1 => prepared p
    | _ => cycle Context.limit Context.charge authorize eligible (prepared p) (labels 1)
  contact := id
  events := fun _ => []

private def next (i : Nat) := min i 1
private def pending (i : Nat) := i = 0

private theorem available (t : Nat) : (registration watch next pending).eligible t := by
  refine ⟨fun _ _ => ⟨snapshot.validate_empty.trans schema, [], [], rfl, fun _ => Nat.le_refl 0⟩,
    offer, List.mem_singleton_self _, fun i => ?_⟩
  obtain rfl := Fin.eq_zero i
  exact Nat.le_refl 1

private theorem visitFair : (registration watch next pending).Fair
    (fun t => (watch.page t).visits watch.rank) ts states labels where
  initial := rfl
  enabled i _ h := by
    obtain rfl : i = 0 := h
    exact fun stop => stop _ _ (reached 0 (by decide))
  advances i _ h := by
    obtain rfl : i = 0 := h
    exact .inr rfl
  retained i _ h miss := by
    obtain rfl : i = 0 := h
    exact (miss ⟨rfl, rfl, available 0, Nat.le_refl 0, Nat.lt_succ_self 0⟩).elim
  recurring infinite _ := (finite infinite).elim

private theorem opportunity {p : Snapshot.Plan} (planned : snapshot.plan = .ok p)
    (selected : choice ∈ p.selected) : Opportunity (scope reports) c .observed := by
  have cover : Covered snapshot p choice (scope reports) c := by
    refine ⟨by decide, decide_eq_true rfl, decide_eq_true rfl, rfl, ?_,
      fun _ => ⟨(0 : Fin 1), Nat.le_refl 1, Nat.le_refl 1, Nat.zero_le _⟩⟩
    rw [Work.present, decide_eq_true_eq]
    exact ⟨rfl, rfl, List.mem_singleton_self _⟩
  have ready := cover.ready (snapshot.plan_valid _ planned) selected rfl rfl
  exact ⟨by decide, (Bool.and_eq_true_iff.mp ((enabled_iff ..).mpr ready)).2⟩

-- The first retry is both an opportunity and observed, so only the
-- preparation cut can still be waiting on this trace.
private theorem admission {p : Snapshot.Plan} (planned : snapshot.plan = .ok p)
    (selected : choice ∈ p.selected) :
    Fair ts states labels (view reports) 1 c snapshot p choice := by
  have before {n} (wait : Waiting (suffix (view reports).focus states 1)
      (suffix (view reports).contact labels 1) c n) : n = 0 :=
    Nat.eq_zero_of_not_pos fun pos => wait 0 0 le_rfl pos (opportunity planned selected) rfl
  -- The two recurring-service clauses concern only infinite executions.
  refine ⟨rfl, rfl, ?_, ?_, fun h _ => (finite h).elim, fun h _ => (finite h).elim⟩
  · intro n _ wait _ stop
    obtain rfl := before wait
    exact stop _ _ (reached 1 (by decide))
  · intro n _ wait
    obtain rfl := before wait
    refine ⟨fun t _ h => ?_, fun t h _ => ?_, fun t h _ _ => ?_⟩
    all_goals obtain rfl := Nat.eq_zero_of_le_zero h
    · exact ⟨rfl, rfl⟩
    · exact ⟨fun _ m => (List.not_mem_nil m).elim, rfl⟩
    · rfl

private def reason := (c.key, c.work.invocation)
private def policy : Policy Nat Work := ⟨fun _ => 1, fun _ => 3, {(reason, c.work)}⟩
private def journal : Semantics.TwoStageLedger.Journal (Completion.Key × Nat) :=
  ⟨{(c.key, 3)}, {(c.key, 3)}, Set.Subset.rfl⟩
private theorem unpaid : reason ∉ journal.acknowledged :=
  fun h => Nat.succ_ne_self 3 (congrArg Prod.snd h)

-- Acknowledging invocation 3 does not discharge invocation 4. Establish
-- actual live support as well as excluding the theorem's expiry branch.
private theorem liveGrant :
    reason ∈ liveReasons policy (journal.record {reason}) 2 {c.key} c.work ∧
    FirstSince 0 (Wins watch next pending states) 0 ∧
    snapshot.plan = .ok ⟨"cut", #[choice]⟩ ∧
    let start := (view reports).focus (states 1)
    start.caller = .pending c.call ∧
    Opportunity start.authority c ((view reports).contact (labels 1)) ∧
    (view reports).contact (labels 1) = .observed ∧
    let final := (view reports).focus (states 2)
    final.caller = .settled c.call (.granted 0) ∧
    final.authority.completion.records (c.key, c.operation) = some ⟨c.call.request, .granted 0⟩ ∧
    final.authority.completion.pendingDispatch c.key =
      some ⟨7, 1, 0, ⟨c.work, [(c.key, 0)], c.work⟩⟩ ∧
    (c.key, 0) ∈ final.authority.reservation.held := by
  have live : reason ∈ liveReasons policy (journal.record {reason}) 2 {c.key} c.work :=
    ⟨rfl, ⟨.inr rfl, unpaid⟩, by decide, by decide, rfl⟩
  have result := Progress.class_resolution_or_fulfillment policy journal 2 {c.key} c.work
    {reason} c.key c.work.invocation rfl unpaid (view := view reports)
    run watch rfl next pending visitFair (fun _ _ =>
      ⟨0, Nat.le_refl 0, fun t _ _ => ⟨by dsimp only [Visits.Step, watch]; decide, available t⟩⟩)
    c.work (fun _ a => if a.id = "op7" then 7 else 0)
    (fun _ a => if a.machine = "worker1" then 1 else 0) (by
      intro j _ first t p planned a offered selected
      obtain rfl : j = 0 := first.2.1.1
      obtain rfl : a = offer := List.mem_singleton.mp offered
      exact admission planned selected)
  rcases result with ⟨expired, _⟩ | ⟨_, j, _, first, p, planned, a, offered, selected,
      waiting, k, later, _, seen, bound, settled⟩
  · obtain ⟨_, _, _, current, support⟩ := live
    exact (current.not_ge (expired _ _ support)).elim
  obtain rfl : j = 0 := first.2.1.1
  obtain rfl : a = offer := List.mem_singleton.mp offered
  obtain rfl : k = 1 := le_antisymm (Nat.le_of_lt_succ (bound 2 terminal)) later
  obtain rfl : p = ⟨"cut", #[choice]⟩ := by
    rw [Snapshot.plan_eq_fast, Snapshot.planFast, schema] at planned
    exact Except.ok.inj planned.symm
  exact ⟨live, first, planned, waiting, opportunity planned selected, seen, settled⟩

-- Same plan and observed retry, but no report: a reservation refusal is not
-- a receipt, and stopping the still-pending caller violates Fair.enabled.
private theorem missingReport :
    ¬ Opportunity (scope initial) c .observed ∧
    submit (scope initial) c = (.reservationRefused, scope initial) ∧
    (view initial).focus (states 2) = prepared initial ∧
    ∀ p, ¬ Fair ts states labels (view initial) 1 c snapshot p choice := by
  have denied : ¬ Opportunity (scope initial) c .observed := by
    intro h
    obtain ⟨_, _, _, ⟨_, _, present⟩, _⟩ := (Reservation.State.reserve_succeeds_iff ..).mp h.2
    exact Bool.false_ne_true present
  have refused : submit (scope initial) c = (.reservationRefused, scope initial) := by
    refine (scope initial).reservation_refusal_unchanged _ _ _ _ _ _ _ rfl ?_
    exact Bool.eq_false_iff.mpr fun fits => denied ⟨by decide, fits⟩
  have stays : (view initial).focus (states 2) = prepared initial := by
    change (⟨(submit (scope initial) c).2,
      (prepared initial).caller.advance (.response c.call (some (submit (scope initial) c).1))⟩ :
        Focus (Fin 1)) = prepared initial
    rw [refused]
    rfl
  refine ⟨denied, refused, stays, fun _ fair => fair.enabled 1 reached ?_ ?_ terminal⟩
  · intro g u lo hi found
    obtain rfl : g = 0 := Nat.lt_one_iff.mp (lo.trans_lt hi)
    exact (denied found).elim
  · exact congrArg SchedulerProgress.State.caller stays

end StandingGrant
