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

private theorem push_held {gs : Array HoldEntry} {e : HoldEntry} (active : e.held) :
    insert e.binding (held gs) ⊆ held (gs.push e) := by
  rintro b (rfl | ⟨old, h, live, rfl⟩)
  · exact ⟨e, by simp, active, rfl⟩
  · exact ⟨old, Array.mem_push.mpr (.inl h), live, rfl⟩

private theorem matches_binding {e f : HoldEntry} (id : e.id = f.id) (same : e.sameAssignment f) :
    e.binding = f.binding := by
  simp [HoldEntry.sameAssignment] at same
  simp [HoldEntry.binding, id, same]

private theorem replayed {s : State} {e row : HoldEntry}
    (found : s.findGrant? e.id = some row) (live : row.held) (same : row.sameAssignment e) :
    insert e.binding (held s.grants) ⊆ held s.grants := by
  unfold State.findGrant? at found
  exact Set.insert_subset_iff.mpr ⟨⟨row, Array.mem_of_find?_eq_some found, live,
    matches_binding (by simpa using Array.find?_some found) same⟩, Set.Subset.refl _⟩

/-- Acquisition protects the exact proposal while leaving all old holds covered. -/
public theorem acquired {s t : State} {e : HoldEntry} {replay : Bool}
    (h : s.acquire e = .granted t replay) : insert e.binding (held s.grants) ⊆ held t.grants := by
  unfold State.acquire at h
  split at h; · contradiction
  split at h
  · rename_i old found
    split at h; · contradiction
    split at h <;> cases h
    exact replayed found (by simp_all only [Bool.not_eq_true', Bool.not_eq_false])
      (Bool.and_eq_true_iff.mp ‹(_ && _) = true›).1
  · dsimp only at h; split at h <;> cases h
    exact push_held (e := {e with held := true}) rfl

/-- Even multi-caller replay updates only lease tokens, never the charge. -/
public theorem staged {s t : State} {e : HoldEntry} {pred : UInt64} {tok : String} {replay : Bool}
    (h : s.beginSwap e pred tok = .staged t replay) :
    insert e.binding (held s.grants) ⊆ held t.grants := by
  simp only [State.beginSwap] at h
  split at h
  · rename_i row found
    split at h
    · rename_i valid
      have ok := Bool.and_eq_true_iff.mp valid
      apply Set.Subset.trans (replayed found (Bool.and_eq_true_iff.mp ok.1).1 ok.2)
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

-- A separately funded successor never receives the takeover discount.
-- Replaying its acquisition can change the token inventory even though
-- `State.acquire` reports the same charge. Match these at one commit.
public def withLeases (s : State) (id : GrantId) (tokens : Array String) : State :=
  {s with grants := s.grants.map fun e =>
    {e with stageTokens := if e.id == id then tokens else e.stageTokens}}

/-- Exact changes to a funded lease list. A fresh lease issues one right.
Withdraw only a fenced right with another token surviving. A last-token
withdrawal instead needs `release` with an idle key, then inactive removal.
A recorded assignment permits clearing the transient token list, even if
its local hold was already released. Preserve the comparison at that cut. -/
public inductive LeaseChange (c : Cut) (e : HoldEntry) : Array String → Set (String × Binding) → Prop where
  /-- The new caller adds its own permission without changing the charge. -/
  | join (tok : String) (nonempty : tok ≠ "") (leased : e.stageTokens.isEmpty = false) :
      LeaseChange c e (addStageToken e.stageTokens tok) (insert (tok, e.binding) c.pending)
  /-- Withdraw the excluded caller, leaving a surviving token. -/
  | withdraw (tok : String) (owner : tok ∈ e.stageTokens) (excluded : (tok, e.binding) ∉ c.pending)
      (survivor : (e.stageTokens.filter (· != tok)).isEmpty = false) :
      LeaseChange c e (e.stageTokens.filter (· != tok)) c.pending
  /-- Once the comparison is recorded, the hold alone covers it. -/
  | confirm (recorded : ∃ row ∈ c.ledger, row.binding = e.binding) : LeaseChange c e #[] c.pending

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
  | lease {c : Cut} {e : HoldEntry} {tokens pending}
      (keys : (c.group.grants.toList.map (·.id)).Nodup) (member : e ∈ c.group.grants)
      (active : e.held) (successor : e.assignment = 1) (ordinary : e.swappingFrom = none)
      (change : LeaseChange c e tokens pending) :
      Step c {c with group := withLeases c.group e.id tokens, pending}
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
  | @lease e _ _ _ member active _ _ change =>
    have billed : e.binding ∈ held a.group.grants := ⟨e, member, active, rfl⟩
    have same (ts) : held a.group.grants ⊆ held (withLeases a.group e.id ts).grants := by
      apply keep; exact fun _ _ live => ⟨live, rfl⟩
    cases change with
    | join tok _ _ => exact authorizes (e := e) h (Set.insert_subset_iff.mpr ⟨same _ billed, same _⟩)
    | withdraw _ _ _ _ | confirm _ => exact Set.Subset.trans h (same _)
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

/-- Changing only the lease inventory leaves simultaneous accounting
unchanged, even on a malformed history. Pairing is preserved when present. -/
public theorem leases_preserve (c : Cut) (id : GrantId) (ts : Array String) :
    let t := withLeases c.group id ts
    (c.Pairing → ({c with group := t} : Cut).Pairing) ∧ t.fitsPolicy = c.group.fitsPolicy ∧
    (∀ k, effectiveDemand t.grants k = effectiveDemand c.group.grants k) ∧
    ∀ l, effectiveLaneHeldCount t.grants l = effectiveLaneHeldCount c.group.grants l := by
  let f := fun e : HoldEntry => {e with stageTokens := if e.id == id then ts else e.stageTokens}
  let gs := c.group.grants
  have eff (e) : isEffectiveHold (gs.map f) (f e) = isEffectiveHold gs e := by
    simp only [isEffectiveHold, Array.any_map, Function.comp_def, HoldEntry.predId?, f]
  have lanes (l) : effectiveLaneHeldCount (gs.map f) l = effectiveLaneHeldCount gs l := by
    rw [effectiveLaneHeldCount, effectiveLaneHeldCount, Array.countP_map]
    exact congrArg (fun p => gs.countP p) (funext fun e => congrArg (· && e.id.ledgerHistory == l) (eff e))
  have units (k) : effectiveDemand (gs.map f) k = effectiveDemand gs k := by
    rw [effectiveDemand, effectiveDemand, Array.foldl_map]
    refine Array.foldl_rel (r := Eq) rfl ?_
    rintro e _ a _ rfl
    unfold effectiveEntryDemand
    rw [eff]
    split
    · change a + max (((e.predId?.bind fun p => (gs.map f).find? (fun x => x.held && x.id == p)).map
        (fun x => chargeFor x.demand k)).getD 0) (chargeFor e.demand k) = _
      cases e.predId? with
      | none => rfl
      | some p => simp only [Option.bind_some, Array.find?_map, Option.map_map, Function.comp_def, f]
    · rfl
  refine ⟨fun h => ⟨?_, h.ledgerKeys, ?_, ?_⟩, ?_, units, lanes⟩
  · simpa only [withLeases, Array.toList_map, List.map_map, Function.comp_def] using h.managedKeys
  · intro x hx; obtain ⟨e, he, rfl⟩ := Array.mem_map.mp hx
    exact fun live staged => (eff e).symm ▸ h.flat e he live staged
  · intro x hx; obtain ⟨e, he, rfl⟩ := Array.mem_map.mp hx; exact h.exclusive e he
  · apply Bool.eq_iff_iff.mpr
    rw [fitsPolicy_iff, fitsPolicy_iff]
    change (withinLimits c.group.policy (gs.map f) ∧ _) ↔ _
    simp only [withinLimits, withLeases, units, lanes, gs, f]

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

/-! A retirement names the key to drop and, optionally, the successor to
finalize. No new grants, local edits or cancellations belong to this batch. -/

local notation "Retirements" => List (GrantId × Option GrantId)

private def cleared (batch : Retirements) (e : HoldEntry) : HoldEntry :=
  if e.id ∈ batch.map Prod.fst then e.settle
  else if e.id ∈ batch.filterMap Prod.snd then e.settle e.held else e

private theorem cleared_id (batch : Retirements) (e : HoldEntry) : (cleared batch e).id = e.id := by
  unfold cleared; split_ifs <;> rfl

private theorem cleared_live (batch : Retirements) (e : HoldEntry) :
    (cleared batch e).held ↔ e.held ∧ e.id ∉ batch.map Prod.fst := by
  by_cases gone : e.id ∈ batch.map Prod.fst
  · simp only [cleared, gone, ↓reduceIte, HoldEntry.settle, Bool.false_eq_true, not_true, and_false]
  · rw [cleared, ite_eq_right gone, and_iff_left gone]; split <;> rfl

private theorem cleared_lookup {s : State} {batch : Retirements} {key : GrantId}
    (orig : key ∉ batch.map Prod.fst) :
    (({s with grants := s.grants.map (cleared batch)} : State).findGrant? key).bind HoldEntry.predId? =
      if key ∈ batch.filterMap Prod.snd then none else (s.findGrant? key).bind HoldEntry.predId? := by
  simp only [State.findGrant?, Array.find?_map, Function.comp_def, cleared_id]
  cases h : s.grants.find? (·.id == key) with
  | none => split <;> rfl
  | some e =>
    have id : e.id = key := by simpa only [beq_iff_eq] using Array.find?_some h
    simp only [Option.map_some, Option.bind_some, cleared, id, orig, ↓reduceIte]
    split <;> rfl

private theorem found_predecessor {g : State} {s p : GrantId}
    (staged : (g.findGrant? s).bind HoldEntry.predId? = some p) :
    ∃ e ∈ g.grants, e.id = s ∧ e.predId? = some p := by
  obtain ⟨e, found, pred⟩ := Option.bind_eq_some_iff.mp staged
  have seen := Array.find?_some (show g.grants.find? (·.id == s) = some e from found)
  exact ⟨e, Array.mem_of_find?_eq_some found, eq_of_beq seen, pred⟩

-- The first lookup must still name the staged predecessor; repeated completions
-- stutter. No distinctness or ordering restriction on the batch itself.
private theorem retirement_rows {c : Cut} (batch : Retirements)
    (safe : ∀ p ∈ batch.map Prod.fst, c.idle p)
    (plain : ∀ e ∈ c.group.grants, e.id ∈ batch.map Prod.fst → e.predId? = none)
    (matched : ∀ p s, (p, some s) ∈ batch → (c.group.findGrant? s).bind HoldEntry.predId? = some p) :
    let t := batch.foldl (fun g j => j.2.elim (g.release j.1) g.completeSwap) c.group
    Relation.ReflTransGen (fun x y => Step x y ∧ x.ledger = y.ledger ∧ x.pending = y.pending)
      c {c with group := t} ∧ t = {c.group with grants := c.group.grants.map (cleared batch)} := by
  induction batch using List.reverseRecOn with
  | nil =>
    refine ⟨.refl, ?_⟩
    have zero : cleared [] = id := by
      funext e; simp only [cleared, List.map_nil, List.filterMap_nil, List.not_mem_nil, ↓reduceIte, id_eq]
    rw [List.foldl_nil, zero, Array.map_id]
  | append_singleton batch j ih =>
    obtain ⟨p, s⟩ := j
    rw [List.map_append, List.map_singleton] at safe plain
    obtain ⟨path, rows⟩ := ih (fun i h => safe i (List.mem_append_left _ h))
      (fun e h hi => plain e h (List.mem_append_left _ hi))
      (fun a b h => matched a b (List.mem_append_left _ h))
    let g := {c.group with grants := c.group.grants.map (cleared batch)}
    rw [List.foldl_append, rows]
    rw [rows] at path
    have idle : ({c with group := g} : Cut).idle p :=
      safe p (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    cases s with
    | none =>
      refine ⟨path.tail ⟨.release idle, rfl, rfl⟩, ?_⟩
      change g.release p = _
      simp only [g, State.release, Array.map_map, State.mk.injEq, true_and]
      apply Array.map_congr_left
      intro e _
      simp only [Function.comp_apply, beq_iff_eq, cleared, List.filterMap_append,
        List.map_append, List.map_singleton, List.mem_append, List.mem_singleton,
        show ([(p, none)] : Retirements).filterMap Prod.snd = [] from rfl, List.append_nil]
      split_ifs <;> first | rfl | tauto
    | some s =>
      have staged := matched p s (List.mem_append_right _ (List.mem_singleton.mpr rfl))
      have untouched : s ∉ batch.map Prod.fst := by
        obtain ⟨e, he, id, fromP⟩ := found_predecessor staged
        intro mem
        rw [plain e he (List.mem_append_left _ (id.symm ▸ mem))] at fromP
        contradiction
      have lookup : (g.findGrant? s).bind HoldEntry.predId? =
          if s ∈ batch.filterMap Prod.snd then none else some p := by
        rw [← staged]; exact cleared_lookup untouched
      refine ⟨path.tail ⟨.finish (id := s) ?_, rfl, rfl⟩, ?_⟩
      · intro q found
        rw [lookup] at found
        split at found
        · contradiction
        · exact Option.some.inj found ▸ idle
      change g.completeSwap s = _
      rw [State.completeSwap, lookup]
      by_cases hit : s ∈ batch.filterMap Prod.snd
      · obtain ⟨⟨q, t⟩, mem, eq⟩ := List.mem_filterMap.mp hit
        change t = _ at eq
        subst t
        have same := Option.some.inj (staged.symm.trans (matched _ _ (List.mem_append_left _ mem)))
        have dropped : p ∈ batch.map Prod.fst := same.symm ▸ List.mem_map_of_mem mem
        have keep : ∀ (x : GrantId) (xs : List GrantId), x ∈ xs → ∀ y, (y ∈ xs ∨ y = x) ↔ y ∈ xs :=
          fun _ _ h _ => ⟨fun a => a.elim id (fun e => e.symm ▸ h), Or.inl⟩
        rw [ite_eq_left hit]
        simp only [g, State.mk.injEq, true_and]
        apply Array.map_congr_left
        intro e _
        simp only [cleared, List.filterMap_append, List.map_append, List.map_singleton, List.mem_append,
          List.mem_singleton, show [(p, some s)].filterMap Prod.snd = [s] from rfl, keep _ _ hit, keep _ _ dropped]
      rw [ite_eq_right hit]
      simp only [g, Array.map_map, State.mk.injEq, true_and]
      apply Array.map_congr_left
      intro e _
      simp only [Function.comp_apply, beq_iff_eq, cleared, List.filterMap_append,
        List.map_append, List.map_singleton, List.mem_append, List.mem_singleton,
        show [(p, some s)].filterMap Prod.snd = [s] from rfl]
      split_ifs <;> first | rfl | tauto

private theorem cleared_binding (batch : Retirements) (e : HoldEntry) :
    (cleared batch e).binding = e.binding := by
  unfold cleared; split_ifs <;> rfl

private theorem cleared_swap {batch : Retirements} {e : HoldEntry} (staged : (cleared batch e).swappingFrom.isSome) :
    cleared batch e = e := by
  unfold cleared at staged ⊢; split_ifs at * <;> first | rfl | contradiction

private theorem cleared_pred {batch : Retirements} {e : HoldEntry} {p : GrantId}
    (h : (cleared batch e).predId? = some p) : e.predId? = some p := by
  unfold cleared at h; split_ifs at h <;> first | assumption | contradiction

-- An effective predecessor cannot reappear: removing a replacement edge
-- requires retiring its target, and retiring a key clears no other edge.
private theorem effective_cleared {c : Cut} {batch : Retirements}
    (unique : (c.group.grants.toList.map (·.id)).Nodup)
    (plain : ∀ e ∈ c.group.grants, e.id ∈ batch.map Prod.fst → e.predId? = none)
    (matched : ∀ p s, (p, some s) ∈ batch → (c.group.findGrant? s).bind HoldEntry.predId? = some p)
    (e : HoldEntry) :
    isEffectiveHold (c.group.grants.map (cleared batch)) (cleared batch e) ↔
      isEffectiveHold c.group.grants e ∧ e.id ∉ batch.map Prod.fst := by
  simp only [isEffectiveHold, Bool.and_eq_true, Bool.not_eq_true', ← Array.any_toList, List.any_eq_false,
    cleared_live, cleared_id, Array.toList_map, List.forall_mem_map, beq_iff_eq]
  constructor
  · rintro ⟨⟨live, survives⟩, effective⟩
    refine ⟨⟨live, ?_⟩, survives⟩
    rintro x hx ⟨active, pred⟩
    have keep : x.id ∉ batch.map Prod.fst := by
      intro gone
      rw [plain x (Array.mem_toList_iff.mp hx) gone] at pred
      contradiction
    have untouched : x.id ∉ batch.filterMap Prod.snd := by
      intro hit
      obtain ⟨⟨p, s⟩, mem, same⟩ := List.mem_filterMap.mp hit
      change s = _ at same
      subst s
      obtain ⟨r, hr, id, eq⟩ := found_predecessor (matched _ _ mem)
      have sameRow := List.inj_on_of_nodup_map unique (Array.mem_toList_iff.mpr hr) hx id
      rw [sameRow, pred] at eq
      exact survives (Option.some.inj eq ▸ List.mem_map_of_mem mem)
    exact effective x hx ⟨⟨active, keep⟩, by rw [cleared, ite_eq_right keep, ite_eq_right untouched]; exact pred⟩
  · rintro ⟨⟨live, effective⟩, keep⟩
    refine ⟨⟨live, keep⟩, ?_⟩
    rintro x hx ⟨⟨active, _⟩, pred⟩
    exact effective x hx ⟨active, cleared_pred pred⟩

-- A predecessor search keeps the same first held match and demand or loses
-- every match for that key. Never replace it with a more expensive row.
private theorem cleared_charge (gs : Array HoldEntry) (batch : Retirements) (key : String) (p : GrantId) :
    (((gs.map (cleared batch)).find? (fun x => x.held && x.id == p)).map
      (fun x => chargeFor x.demand key)).getD 0 ≤
    ((gs.find? (fun x => x.held && x.id == p)).map (fun x => chargeFor x.demand key)).getD 0 := by
  by_cases gone : p ∈ batch.map Prod.fst
  · have absent : (gs.map (cleared batch)).find? (fun x => x.held && x.id == p) = none := by
      rw [Array.find?_eq_none]
      intro r hr
      obtain ⟨e, _, rfl⟩ := Array.mem_map.mp hr
      simp only [Bool.and_eq_true, cleared_live, cleared_id, beq_iff_eq]
      exact fun h => h.1.2 (h.2.symm ▸ gone)
    rw [absent]; exact Nat.zero_le _
  have keep : (fun x => x.held && x.id == p) ∘ cleared batch = (fun x => x.held && x.id == p) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, Bool.and_eq_true, cleared_live, cleared_id, beq_iff_eq]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ gone⟩, h.2⟩⟩
  rw [Array.find?_map, keep]
  cases gs.find? (fun x => x.held && x.id == p) with
  | none => exact Nat.le_refl _
  | some x =>
    have same : (cleared batch x).demand = x.demand := congrArg (fun b => b.2.2.2) (cleared_binding batch x)
    simp only [Option.map_some, same, le_refl]

private theorem cleared_pressure {gs : Array HoldEntry} {batch : Retirements}
    (eff : ∀ e, isEffectiveHold (gs.map (cleared batch)) (cleared batch e) ↔
      isEffectiveHold gs e ∧ e.id ∉ batch.map Prod.fst) :
    (∀ key, effectiveDemand (gs.map (cleared batch)) key ≤ effectiveDemand gs key) ∧
    ∀ lane, effectiveLaneHeldCount (gs.map (cleared batch)) lane ≤ effectiveLaneHeldCount gs lane := by
  constructor
  · intro key
    rw [effectiveDemand, effectiveDemand, Array.foldl_map]
    refine Array.foldl_rel (r := (· ≤ ·)) (Nat.le_refl _) ?_
    intro e _ a b ab
    apply Nat.add_le_add ab
    unfold effectiveEntryDemand
    split
    · rename_i active
      rw [ite_eq_left ((eff e).mp active).1]
      have same : (cleared batch e).demand = e.demand := congrArg (fun b => b.2.2.2) (cleared_binding batch e)
      apply max_le_max _ (Nat.le_of_eq (congrArg (chargeFor · key) same))
      cases h : (cleared batch e).predId? with
      | none => exact Nat.zero_le _
      | some p =>
        rw [cleared_pred h]; exact cleared_charge gs batch key p
    · exact Nat.zero_le _
  · intro lane
    rw [effectiveLaneHeldCount, effectiveLaneHeldCount, Array.countP_map]
    simp only [← Array.countP_toList, List.countP_eq_length_filter]
    apply List.Sublist.length_le
    apply List.monotone_filter_right
    intro e active
    simp only [Function.comp_apply, Bool.and_eq_true, cleared_id, eff] at active ⊢
    exact ⟨active.1.1, active.2⟩

private theorem cleared_pairing {c : Cut} {batch : Retirements} (paired : c.Pairing)
    (eff : ∀ e, isEffectiveHold (c.group.grants.map (cleared batch)) (cleared batch e) ↔
      isEffectiveHold c.group.grants e ∧ e.id ∉ batch.map Prod.fst) :
    ({c with group := {c.group with grants := c.group.grants.map (cleared batch)}} : Cut).Pairing := by
  refine ⟨?_, paired.ledgerKeys, ?_, ?_⟩
  · simpa only [Array.toList_map, List.map_map, Function.comp_def, cleared_id] using paired.managedKeys
  · intro x hx
    obtain ⟨e, he, rfl⟩ := Array.mem_map.mp hx
    intro active staged
    obtain ⟨live, keep⟩ := (cleared_live _ _).mp active
    rw [cleared_swap staged] at staged
    exact (eff e).mpr ⟨paired.flat e he live staged, keep⟩
  · intro x hx
    obtain ⟨e, he, rfl⟩ := Array.mem_map.mp hx
    intro active a ha la id b hb lb pred
    rw [cleared_id] at id
    exact paired.exclusive e he ((cleared_live _ _).mp active).1 a ha la id b hb lb (cleared_pred pred)

/-- The first key is the grant being retired. `none` releases just that key;
`some s` completes `s`'s swap from it. Check the original rows and all local
and pending rights at one cut. A terminal observation alone is insufficient.
No staged successor may be dropped on its own. A surviving row is unchanged,
including independent tokens, unless its own swap is finalized. The path
changes neither ledger nor pending permissions. -/
public theorem retirement {c : Cut} (batch : Retirements)
    (safe : ∀ p ∈ batch.map Prod.fst, c.idle p)
    (plain : ∀ e ∈ c.group.grants, e.id ∈ batch.map Prod.fst → e.predId? = none)
    (matched : ∀ p s, (p, some s) ∈ batch → (c.group.findGrant? s).bind HoldEntry.predId? = some p) :
    let t := batch.foldl (fun g j => j.2.elim (g.release j.1) g.completeSwap) c.group
    let d := {c with group := t}
    Relation.ReflTransGen (fun x y => Step x y ∧ x.ledger = y.ledger ∧ x.pending = y.pending) c d ∧
    (c.covered → d.covered) ∧
    held t.grants = {b ∈ held c.group.grants | b.1 ∉ batch.map Prod.fst} ∧
    t = {c.group with grants := c.group.grants.map fun e =>
      if e.id ∈ batch.map Prod.fst then {e with held := false, swappingFrom := none, stageTokens := #[]}
      else if e.id ∈ batch.filterMap Prod.snd then {e with swappingFrom := none, stageTokens := #[]} else e} := by
  obtain ⟨path, rows⟩ := retirement_rows batch safe plain matched
  refine ⟨path, ?_, ?_, rows⟩
  · exact path.trans_induction_on (motive := fun {a b} _ => a.covered → b.covered)
      (fun _ => id) (fun h => h.1.preserves) (fun _ _ f g => g ∘ f)
  · rw [rows]
    ext b
    constructor
    · rintro ⟨e, he, active, rfl⟩
      obtain ⟨x, hx, rfl⟩ := Array.mem_map.mp he
      rw [cleared_binding]
      obtain ⟨live, keep⟩ := (cleared_live _ _).mp active
      exact ⟨⟨x, hx, live, rfl⟩, keep⟩
    · rintro ⟨⟨e, he, active, rfl⟩, keep⟩
      exact ⟨_, Array.mem_map_of_mem he, (cleared_live _ _).mpr ⟨active, keep⟩, cleared_binding _ _⟩

/-- Retirement preserves pairing and fit and cannot increase resource totals
or effective lane counts. Releasing a staged middle row in a chain would
expose the first row while leaving the last effective; `plain` rules this out. -/
public theorem retirement_pressure {c : Cut} (batch : Retirements)
    (safe : ∀ p ∈ batch.map Prod.fst, c.idle p)
    (plain : ∀ e ∈ c.group.grants, e.id ∈ batch.map Prod.fst → e.predId? = none)
    (matched : ∀ p s, (p, some s) ∈ batch → (c.group.findGrant? s).bind HoldEntry.predId? = some p)
    (paired : c.Pairing) :
    let t := batch.foldl (fun g j => j.2.elim (g.release j.1) g.completeSwap) c.group
    ({c with group := t} : Cut).Pairing ∧ (c.group.fitsPolicy → t.fitsPolicy) ∧
    (∀ key, effectiveDemand t.grants key ≤ effectiveDemand c.group.grants key) ∧
    ∀ lane, effectiveLaneHeldCount t.grants lane ≤ effectiveLaneHeldCount c.group.grants lane := by
  have eff := effective_cleared paired.managedKeys plain matched
  obtain ⟨units, lanes⟩ := cleared_pressure eff
  rw [(retirement_rows batch safe plain matched).2]
  refine ⟨cleared_pairing paired eff, ?_, units, lanes⟩
  intro fit
  obtain ⟨bounds, cap⟩ := (fitsPolicy_iff _).mp fit
  exact (fitsPolicy_iff _).mpr ⟨fun l hl => (units _).trans (bounds l hl),
    fun n hn lane => (lanes _).trans (cap n hn lane)⟩

end Cut
end Hydra.Controller.GroupEvaluationBudget
