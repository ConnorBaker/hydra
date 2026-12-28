module

public import HydraQueueLaws.GroupEvaluationBudget
import all HydraQueueLaws.GroupEvaluationBudget
public import Mathlib.Logic.Relation
import all HydraQueue.GroupEvaluationBudget
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A bracket concerns *which* grant, not just how many. Observe two existing
ledgers at each commit cut and retain every operation that may still commit,
even after a lost reply. No extra scheduler or database implementation. -/

namespace Hydra.Controller.GroupEvaluationBudget

open Hydra.Completion.ResourceReservation (Charge)

/-- Billing coordinates. The order of the decoded demand is part of the binding. -/
public def HoldEntry.binding (e : HoldEntry) : GrantId × Nat × UInt64 × Array Charge :=
  (e.id, e.assignment, e.claimant, e.demand)

local notation "Binding" => GrantId × Nat × UInt64 × Array Charge

/-- A local hold or an outstanding right to commit it must have a backing row. -/
public def held (rows : Array HoldEntry) : Set (GrantId × Nat × UInt64 × Array Charge) :=
  {b | ∃ e ∈ rows, e.held ∧ e.binding = b}

/-- A cut projects the committed group and local rows and the caller tokens
whose writes have not definitively committed or aborted. A token identifies
one independent right per binding. Faithful projection must retain unresolved
writes despite a failed reply and may not coalesce independent writers. -/
public structure Cut where
  group : State
  ledger : Array HoldEntry
  pending : Set (String × GrantId × Nat × UInt64 × Array Charge)

namespace Cut

public def due (c : Cut) := held c.ledger ∪ Prod.snd '' c.pending
public def covered (c : Cut) : Prop := c.due ⊆ held c.group.grants
public def idle (c : Cut) (id : GrantId) : Prop := ∀ b ∈ c.due, b.1 ≠ id

private theorem keep {s : State} {f : HoldEntry → HoldEntry}
    (ok : ∀ e ∈ s.grants, e.held → (f e).held ∧ (f e).binding = e.binding) :
    held s.grants ⊆ held (s.grants.map f) := by
  rintro _ ⟨e, he, h, rfl⟩
  exact ⟨_, Array.mem_map_of_mem he, ok e he h⟩

private theorem replace_unheld {s : State} {i : Fin s.grants.size} (inactive : ¬s.grants[i].held)
    {e : HoldEntry} (active : e.held) :
    insert e.binding (held s.grants) ⊆ held (s.grants.set i e) := by
  rintro b (rfl | ⟨old, h, live, rfl⟩)
  · exact ⟨e, Array.mem_set i.isLt, active, rfl⟩
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp h
  have ne : i.val ≠ j := by rintro rfl; exact inactive live
  exact ⟨_, Array.mem_iff_getElem.mpr ⟨j, by simpa, Array.getElem_set_ne i.isLt hj ne⟩, live, rfl⟩

private theorem push_held {gs : Array HoldEntry} {e : HoldEntry} (active : e.held) :
    insert e.binding (held gs) ⊆ held (gs.push e) := by
  rintro b (rfl | ⟨old, h, live, rfl⟩)
  · exact ⟨e, by simp, active, rfl⟩
  · exact ⟨old, Array.mem_push.mpr (.inl h), live, rfl⟩

private theorem matches_binding {e f : HoldEntry} (id : e.id = f.id) (same : e.sameAssignment f) :
    e.binding = f.binding := by
  simp [HoldEntry.sameAssignment] at same
  simp [HoldEntry.binding, id, same]

/-- Acquisition protects the exact proposal while leaving all old holds covered. -/
public theorem acquired {s t : State} {e : HoldEntry} {replay : Bool}
    (h : s.acquire e = .granted t replay) : insert e.binding (held s.grants) ⊆ held t.grants := by
  simp only [State.acquire, Id.run, bind, pure] at h
  split at h
  case isFalse => contradiction
  · cases hi : s.grants.findFinIdx? (·.id == e.id) with
    | none =>
      simp only [hi] at h
      split at h <;> cases h
      exact push_held (e := {e with held := true}) rfl
    | some i =>
      simp only [hi] at h
      split at h
      · rename_i live
        split at h <;> cases h
        rename_i same
        exact Set.insert_subset_iff.mpr ⟨⟨_, Array.getElem_mem i.isLt, live,
          matches_binding (by simpa using (Array.findFinIdx?_eq_some_iff.mp hi).1)
            (Bool.and_eq_true_iff.mp same).1⟩, Set.Subset.refl _⟩
      · rename_i live
        split at h <;> cases h
        exact replace_unheld (i := i) (e := {e with held := true}) live rfl

/-- Even multi-caller replay updates only lease tokens, never the charge. -/
public theorem staged {s t : State} {e : HoldEntry} {pred : UInt64} {tok : String} {replay : Bool}
    (h : s.beginSwap e pred tok = .staged t replay) :
    insert e.binding (held s.grants) ⊆ held t.grants := by
  simp only [State.beginSwap] at h
  split at h
  · rename_i row found
    have mem := Array.mem_of_find?_eq_some (show s.grants.find? (·.id == e.id) = some row from found)
    have id : row.id = e.id := by simpa using Array.find?_some (show s.grants.find? (·.id == e.id) = some row from found)
    split at h
    · rename_i valid
      have ok := Bool.and_eq_true_iff.mp valid
      have he : e.binding ∈ held s.grants := ⟨row, mem, (Bool.and_eq_true_iff.mp ok.1).1,
        matches_binding id ok.2⟩
      apply Set.Subset.trans (Set.insert_subset_iff.mpr ⟨he, Set.Subset.refl _⟩)
      split at h <;> cases h
      · exact Set.Subset.refl _
      · apply keep; intro x _ hx; split <;> exact ⟨hx, rfl⟩
    · contradiction
  · split at h
    · contradiction
    · split at h
      · contradiction
      · split at h <;> cases h
        exact push_held (e := {e with held := true, swappingFrom := some pred, stageTokens := addStageToken #[] tok}) rfl

/-- At cancellation, either the operation is idle or a *different* token
still protects it. A possibly committed write cannot be counted as aborted. -/
public def canCancel (c : Cut) (id : GrantId) (tok : String) : Prop :=
  c.idle id ∨ (tok ≠ "" ∧ ∀ e ∈ c.group.grants, e.id = id → e.held → e.swappingFrom.isSome →
    ∃ other ∈ e.stageTokens, other ≠ tok)

/-- Commit cuts, not observations of replies. `publish` includes atomic swaps:
new local rows consume permissions, existing rows may persist, superseded rows
may disappear. The adapter owes a definitive rollback or a fence for `forget`:
the trace alone cannot diagnose a timeout. `extend` handles enrollment and
monotone upserts and deletion of inactive rows. It must retain the entire
active row, including leases and pairing. Policy fit is a separate obligation. -/
public inductive Step : Cut → Cut → Prop where
  | acquire {c : Cut} {e t replay} (tok : String)
      (ok : c.group.acquire e = .granted t replay) :
      Step c {c with group := t, pending := insert (tok, e.binding) c.pending}
  | stage {c : Cut} {e t replay pred tok}
      (ok : c.group.beginSwap e pred tok = .staged t replay) :
      Step c {c with group := t, pending := insert (tok, e.binding) c.pending}
  | publish {c : Cut} {token : String} {e : HoldEntry} (rows : Array HoldEntry)
      (issued : (token, e.binding) ∈ c.pending)
      (only : held rows ⊆ insert e.binding (held c.ledger)) :
      Step c {c with ledger := rows, pending := c.pending \ {(token, e.binding)}}
  | forget {c : Cut} (p : String × Binding) : Step c {c with pending := c.pending \ {p}}
  | retire {c : Cut} (rows : Array HoldEntry) (only : held rows ⊆ held c.ledger) :
      Step c {c with ledger := rows}
  | extend {c : Cut} (t : State) (keep : ∀ row ∈ c.group.grants, row.held → row ∈ t.grants) :
      Step c {c with group := t}
  | cancel {c : Cut} {id tok} (ok : c.canCancel id tok) : Step c {c with group := c.group.cancelSwap id tok}
  | finish {c : Cut} {id} (safe : ∀ p, (c.group.findGrant? id).bind HoldEntry.predId? = some p → c.idle p) :
      Step c {c with group := c.group.completeSwap id}
  | release {c : Cut} {id} (safe : c.idle id) : Step c {c with group := c.group.release id}

private theorem authorizes {c : Cut} {e : HoldEntry} {t : State} {tok : String}
    (covered : c.covered) (keep : insert e.binding (held c.group.grants) ⊆ held t.grants) :
    ({c with group := t, pending := insert (tok, e.binding) c.pending} : Cut).covered := by
  rintro b (h | ⟨x, hx, rfl⟩)
  · exact keep (.inr (covered (.inl h)))
  rcases hx with rfl | hx
  · exact keep (.inl rfl)
  · exact keep (.inr (covered (.inr ⟨x, hx, rfl⟩)))

private theorem mapped {c : Cut} {f : HoldEntry → HoldEntry} (h : c.covered)
    (ok : ∀ e ∈ c.group.grants, e.held → e.binding ∈ c.due → (f e).held ∧ (f e).binding = e.binding) :
    c.due ⊆ held (c.group.grants.map f) := by
  intro b due
  obtain ⟨e, he, live, rfl⟩ := h due
  exact ⟨_, Array.mem_map_of_mem he, ok e he live due⟩

/-- No step assumes the bracket at its destination. In particular the cancel
case must inspect the actual token filter, and a delayed publish must spend a
permission retained at the intervening cuts. -/
public theorem Step.preserves {a b : Cut} (step : Step a b) (h : a.covered) : b.covered := by
  cases step with
  | acquire _ ok => exact authorizes h (acquired ok)
  | stage ok => exact authorizes h (staged ok)
  | publish _ issued only =>
    rintro z (hz | ⟨x, hx, rfl⟩)
    · rcases only hz with rfl | old
      · exact h (.inr ⟨_, issued, rfl⟩)
      · exact h (.inl old)
    · exact h (.inr ⟨x, hx.1, rfl⟩)
  | forget _ =>
    rintro z (hz | ⟨x, hx, rfl⟩)
    · exact h (.inl hz)
    · exact h (.inr ⟨x, hx.1, rfl⟩)
  | retire _ only => exact fun _ hz => h (hz.imp_left (fun live => only live))
  | extend _ keep =>
    intro b owing
    obtain ⟨row, mem, live, same⟩ := h owing
    exact ⟨row, keep row mem live, live, same⟩
  | release safe =>
    apply mapped h
    intro e _ live due
    have ne : e.id ≠ _ := safe _ due
    simp [ne, live]
  | finish safe =>
    simp only [covered, due, State.completeSwap]
    split
    · exact h
    · rename_i pred found
      apply mapped h
      intro e _ live due
      have ne : e.id ≠ pred := safe _ found _ due
      simp only [beq_iff_eq, ne, ↓reduceIte]
      split <;> exact ⟨live, rfl⟩
  | @cancel id tok ok =>
    apply mapped h
    intro e he live due
    split
    · rename_i active
      obtain ⟨eid, swap⟩ := Bool.and_eq_true_iff.mp active
      rcases ok with idle | ⟨nonempty, another⟩
      · exact (idle _ due (eq_of_beq eid)).elim
      obtain ⟨other, mem, ne⟩ := another e he (eq_of_beq eid) live swap
      have kept : other ∈ e.stageTokens.filter (· != tok) := by simpa [ne] using mem
      have nonempty' := Array.isEmpty_eq_false_iff_exists_mem.mpr ⟨_, kept⟩
      simp only [nonempty, String.isEmpty_iff, ↓reduceIte, nonempty', Bool.false_eq_true]
      exact ⟨live, rfl⟩
    · exact ⟨live, rfl⟩

/-- The `hbracket` premise follows at *each prefix* from initial emptiness
and a simulation of commits, including the cuts before a reply or a restart. -/
public theorem bracket {a b : Cut} (init : a.due = ∅) (path : Relation.ReflTransGen Step a b) :
    b.covered ∧ ∀ e ∈ b.ledger.toList, e.held = true →
      ∃ g ∈ b.group.grants.toList, g.id = e.id ∧ g.held = true := by
  have cover : b.covered := by
    induction path with
    | refl => exact show a.due ⊆ _ from init ▸ Set.empty_subset _
    | tail _ step ih => exact step.preserves ih
  refine ⟨cover, fun e he live => ?_⟩
  obtain ⟨g, hg, yes, eq⟩ := cover (.inl ⟨e, Array.mem_toList_iff.mp he, live, rfl⟩)
  exact ⟨g, Array.mem_toList_iff.mpr hg, congrArg Prod.fst eq, yes⟩

/-- Structural, independently checkable conditions at the cut. The local
transaction retires the predecessor as it inserts the successor. Ordinary
non-swapping overlap is permitted and pays for both. No chain can replace an
already staged hold. The two uniqueness conditions are scoped to the joined
ledger histories, not to operation numbers alone. -/
public structure Pairing (c : Cut) : Prop where
  managedKeys : (c.group.grants.toList.map (·.id)).Nodup
  ledgerKeys : (c.ledger.toList.map (·.id)).Nodup
  flat : ∀ g ∈ c.group.grants, g.held → g.swappingFrom.isSome → isEffectiveHold c.group.grants g
  exclusive : ∀ g ∈ c.group.grants, g.held → ∀ x ∈ c.ledger, x.held → g.id = x.id →
    ∀ y ∈ c.ledger, y.held → g.predId? ≠ some y.id

private def backs (gs : Array HoldEntry) (e g : HoldEntry) : Prop :=
  g ∈ gs ∧ isEffectiveHold gs g ∧ g.id.ledgerHistory = e.id.ledgerHistory ∧
  (g.id = e.id ∨ g.predId? = some e.id) ∧ ∀ key, chargeFor e.demand key ≤ effectiveEntryDemand gs g key

private theorem backed {c : Cut} (ok : c.covered) (pairs : c.Pairing) {e : HoldEntry}
    (mem : e ∈ c.ledger) (live : e.held) : ∃ g, backs c.group.grants e g := by
  obtain ⟨g, mg, hg, eq⟩ := ok (.inl ⟨e, mem, live, rfl⟩)
  have id : g.id = e.id := congrArg Prod.fst eq
  have charge : g.demand = e.demand := congrArg (fun b => b.2.2.2) eq
  by_cases active : isEffectiveHold c.group.grants g = true
  · refine ⟨g, mg, active, congrArg GrantId.ledgerHistory id, .inl id, fun key => ?_⟩
    rw [effectiveEntryDemand, ite_eq_left active, ← charge]; exact le_max_right _ _
  have replaced : ∃ s ∈ c.group.grants, s.held ∧ s.predId? = some g.id := by
    simp only [isEffectiveHold, hg, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false,
      Array.any_eq_true, Bool.and_eq_true_iff, beq_iff_eq] at active
    obtain ⟨i, hi, hl, hp⟩ := active
    exact ⟨_, Array.getElem_mem hi, hl, hp⟩
  obtain ⟨s, ms, hs, pred⟩ := replaced
  have paired : s.swappingFrom.isSome ∧ s.id.ledgerHistory = g.id.ledgerHistory := by
    unfold HoldEntry.predId? at pred
    obtain ⟨op, hop, hp⟩ := Option.map_eq_some_iff.mp pred
    exact ⟨by simp [hop], by have t := congrArg GrantId.ledgerHistory hp; exact t⟩
  have effective := pairs.flat _ ms hs paired.1
  refine ⟨s, ms, effective, paired.2.trans (congrArg GrantId.ledgerHistory id), .inr (pred.trans (congrArg some id)), fun key => ?_⟩
  have found : c.group.grants.find? (fun x => x.held && x.id == g.id) = some g := by
    cases h : c.group.grants.find? (fun x => x.held && x.id == g.id) with
    | none => exact (Array.find?_eq_none.mp h g mg (by simp [hg])).elim
    | some old =>
      have seen := Array.find?_some h
      have same : old.id = g.id := by simp only [Bool.and_eq_true_iff, beq_iff_eq] at seen; exact seen.2
      exact congrArg some (List.inj_on_of_nodup_map pairs.managedKeys
        (Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some h)) (Array.mem_toList_iff.mpr mg) same)
  rw [effectiveEntryDemand, ite_eq_left effective, pred, Option.bind_some, found, ← charge]
  exact le_max_left _ _

private def activeRows (c : Cut) : List HoldEntry := c.ledger.toList.filter (·.held)

private theorem injection {c : Cut} (ok : c.covered) (pairs : c.Pairing) :
    ∃ bill : HoldEntry → HoldEntry, Set.InjOn bill {e | e ∈ c.activeRows} ∧
      ∀ e ∈ c.activeRows, backs c.group.grants e (bill e) := by
  have project (e : HoldEntry) : ∃ g, e ∈ c.activeRows → backs c.group.grants e g := by
    by_cases m : e ∈ c.activeRows
    · obtain ⟨mem, live⟩ := List.mem_filter.mp m
      obtain ⟨g, hg⟩ := backed ok pairs (Array.mem_toList_iff.mp mem) live
      exact ⟨g, fun _ => hg⟩
    · exact ⟨e, fun he => (m he).elim⟩
  obtain ⟨bill, hb⟩ := Classical.axiomOfChoice project
  refine ⟨bill, ?_, hb⟩
  intro x hx y hy eq
  have h := hb x hx
  have k := hb y hy
  rw [← eq] at k
  obtain ⟨mx, lx⟩ := List.mem_filter.mp hx
  obtain ⟨my, ly⟩ := List.mem_filter.mp hy
  apply List.inj_on_of_nodup_map pairs.ledgerKeys mx my
  have live := (Bool.and_eq_true_iff.mp h.2.1).1
  have no := pairs.exclusive _ h.1 live
  rcases h.2.2.2.1 with a | a <;> rcases k.2.2.2.1 with b | b
  · exact a.symm.trans b
  · exact (no x (Array.mem_toList_iff.mp mx) lx a y (Array.mem_toList_iff.mp my) ly b).elim
  · exact (no y (Array.mem_toList_iff.mp my) ly b x (Array.mem_toList_iff.mp mx) lx a).elim
  · exact Option.some.inj (a.symm.trans b)

/-- Sum already-decoded local billing rows, never writer-selected maxima. -/
public def localDemand (c : Cut) (key : String) : Nat :=
  (c.activeRows.map (fun e => chargeFor e.demand key)).sum

/-- One injective assignment to effective rows pays for every local unit and
for every live lane entry, even at a cut between staging and completion. -/
public theorem bounds {c : Cut} (ok : c.covered) (pairs : c.Pairing) :
    (∀ key, c.localDemand key ≤ effectiveDemand c.group.grants key) ∧
    ∀ lane, laneHeldCount c.ledger lane ≤ effectiveLaneHeldCount c.group.grants lane := by
  obtain ⟨bill, inj, hb⟩ := injection ok pairs
  have unique := pairs.ledgerKeys.of_map HoldEntry.id
  have nodup := pairs.managedKeys.of_map HoldEntry.id
  constructor
  · intro key
    have total : effectiveDemand c.group.grants key =
        (c.group.grants.toList.map fun g => effectiveEntryDemand c.group.grants g key).sum := by
      rw [List.sum_eq_foldl, List.foldl_map, Array.foldl_toList]; rfl
    unfold localDemand activeRows
    rw [total, ← List.sum_toFinset _ (unique.filter _), ← List.sum_toFinset _ nodup]
    apply Finset.sum_le_sum_of_injOn bill
    · rw [List.coe_toFinset]; exact inj
    · intro g mg
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp mg
      simpa using (hb e (List.mem_toFinset.mp he)).1
    · exact fun e he => (hb e (List.mem_toFinset.mp he)).2.2.2.2 key
    · exact fun _ _ _ => Nat.zero_le _
  · intro lane
    simp only [laneHeldCount, effectiveLaneHeldCount, ← Array.countP_toList, List.countP_eq_length_filter]
    rw [← List.toFinset_card_of_nodup (unique.filter _), ← List.toFinset_card_of_nodup (nodup.filter _)]
    apply Finset.card_le_card_of_injOn bill
    · intro e he
      obtain ⟨mem, live, id⟩ := show e ∈ c.ledger.toList ∧ e.held = true ∧ e.id.ledgerHistory = lane by
        simpa using he
      have h := hb e (List.mem_filter.mpr ⟨mem, live⟩)
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, Array.mem_toList_iff,
        Bool.and_eq_true_iff, beq_iff_eq]
      exact ⟨h.1, h.2.1, h.2.2.1.trans id⟩
    · apply inj.mono
      intro e he
      simp [activeRows] at he ⊢
      exact ⟨he.1, he.2.1⟩

/-- A local cut respects all named limits and the lane cap, *including*
staged swaps. Coverage is derived, not a premise. The managed writer still
owes preservation of fit and the ledger its uniqueness and atomic exchange. -/
public theorem withinPolicy {a b : Cut} (init : a.due = ∅) (path : Relation.ReflTransGen Step a b)
    (pairs : b.Pairing) (fit : b.group.fitsPolicy) :
    (∀ lim ∈ b.group.policy.canonicalLimits.toList, b.localDemand lim.name ≤ lim.maximum) ∧
    ∀ cap, b.group.policy.maxPerLane = some cap → ∀ lane, laneHeldCount b.ledger lane ≤ cap := by
  obtain ⟨amounts, counts⟩ := bounds (bracket init path).1 pairs
  obtain ⟨limits, cap⟩ := (fitsPolicy_iff b.group).mp fit
  exact ⟨fun l hl => (amounts _).trans (limits l hl),
    fun n hn lane => (counts lane).trans (cap n hn lane)⟩

/-- No reply is needed to owe coverage. In particular, a read of absence
before commit cannot license removal of the last token. -/
public theorem last_token_gap (e : HoldEntry) (pred : UInt64) (caller : String)
    (staged : e.swappingFrom = some pred) (last : e.stageTokens = #[caller])
    (s : State) (unique : (s.grants.toList.map (·.id)).Nodup)
    (present : e ∈ s.grants) (rows : Array HoldEntry) :
    ¬ (Cut.mk (s.cancelSwap e.id caller) rows {(caller, e.binding)}).covered := by
  intro cover
  obtain ⟨g, mem, active, matchRow⟩ := cover (.inr ⟨(caller, e.binding), Set.mem_singleton _, rfl⟩)
  have id : g.id = e.id := congrArg Prod.fst matchRow
  simp only [State.cancelSwap, Array.mem_map] at mem
  obtain ⟨row, hx, rfl⟩ := mem
  have same : row.id = e.id := by
    split at id
    · rename_i valid; exact eq_of_beq (Bool.and_eq_true_iff.mp valid).1
    · exact id
  have rowEq := List.inj_on_of_nodup_map unique (Array.mem_toList_iff.mpr hx)
    (Array.mem_toList_iff.mpr present) same
  subst row
  simp [staged, last, HoldEntry.settle] at active

end Cut
end Hydra.Controller.GroupEvaluationBudget
