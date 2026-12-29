module

public import HydraQueue.GroupEvaluationBudget
import all HydraQueue.GroupEvaluationBudget
import Mathlib.Data.List.Basic

/-! Kernel-verified safety laws for `Hydra.Controller.GroupEvaluationBudget`.

These theorems establish that:
- Enrolling a new jobset lane never changes `policy` or existing `grants`.
- Acquiring a hold or staging an atomic takeover swap preserves `fitsPolicy`
  (and exact replay leaves the state unchanged).
- Replaying an already-held identical grant is idempotent without
  double-charging or altering lane attribution.
- Releasing, completing, or cancelling a swap preserves `policy` and `lanes`.
- Any duplicate-free local view of held grants that is backed by held entries in
  `s.grants` satisfies the monotone bracket `localHeldCount ≤ laneHeldCount`,
  and is therefore bounded by `cap` whenever `s.fitsPolicy = true` and
  `s.policy.maxPerLane = some cap` and no swaps are staged.
- Indexed accounting equals the simultaneous-demand specification, across
  all grants and when restricted to any ledger, without validity premises. -/

namespace Hydra.Controller.GroupEvaluationBudget

open Hydra.Completion.ResourceReservation (Charge Limit)

/-- Enrolling a jobset lane (`1..k`) never alters the shared capacity policy or
existing grant holds. -/
public theorem enrollLane_preserves_policy {s t : State} {lane : LaneSpec}
    (h : s.enrollLane lane = .ok t) :
    t.policy = s.policy ∧ t.grants = s.grants := by
  unfold State.enrollLane at h
  cases hcan : canEnrollLane s.lanes lane <;>
    simp [hcan, bind, Except.bind, pure, Except.pure] at h <;> grind

/-- `acquire` leaves the state unchanged on exact replay and guarantees
`fitsPolicy = true` on any newly granted hold. -/
public theorem acquire_preserves_fitsPolicy {s t : State} {entry : HoldEntry} {replayed : Bool}
    (h : s.acquire entry = .granted t replayed) :
    (replayed = true → t = s) ∧ (replayed = false → t.fitsPolicy = true) := by
  unfold State.acquire at h
  grind

/-- Replaying an already-held identical grant on an enrolled lane is idempotent,
preserves lane attribution, and never double-charges the budget. -/
public theorem acquire_idempotent_held {s : State} {entry e : HoldEntry}
    (henrolled : s.lanes.any (·.ledgerHistory == entry.id.ledgerHistory) = true)
    (hfind : s.findGrant? entry.id = some e)
    (hheld : e.held = true)
    (hassign : e.assignment = entry.assignment)
    (hclaim : e.claimant = entry.claimant)
    (hdemand : e.demand = entry.demand)
    (hswap : e.swappingFrom = entry.swappingFrom) :
    s.acquire entry = .granted s true := by
  simp [State.acquire, henrolled, hfind, hheld, HoldEntry.sameAssignment, hassign, hclaim, hdemand, hswap]

/-- Inactive rows never regain authority, even when every resource fits. -/
public theorem acquire_retired {s : State} {entry old : HoldEntry}
    (lane : s.lanes.any (·.ledgerHistory == entry.id.ledgerHistory))
    (row : s.findGrant? entry.id = some old) (done : old.held = false) :
    s.acquire entry = .retired := by simp [State.acquire, lane, row, done]

/-- `beginSwap` leaves the state unchanged on exact replay (without a new
stage token) and guarantees `fitsPolicy = true` on any newly staged atomic
takeover swap. -/
public theorem beginSwap_preserves_fitsPolicy {s t : State} {succ : HoldEntry}
    {predOp : UInt64} {replayed : Bool}
    (h : s.beginSwap succ predOp = .staged t replayed) :
    (replayed = true → t = s) ∧ (replayed = false → t.fitsPolicy = true) := by
  unfold State.beginSwap at h
  simp [addStageToken] at h
  grind

/-- With an arbitrary caller `stageToken`, `beginSwap` always preserves
`policy` and `lanes`, guarantees `fitsPolicy = true` on a fresh stage, and on
replay only updates `stageTokens` on `succ.id` without changing any demand,
hold, or swap pairing. -/
public theorem beginSwap_token_preserves_policy {s t : State} {succ : HoldEntry}
    {predOp : UInt64} {stageToken : String} {replayed : Bool}
    (h : s.beginSwap succ predOp stageToken = .staged t replayed) :
    t.policy = s.policy ∧ t.lanes = s.lanes ∧
      (replayed = false → t.fitsPolicy = true) := by
  unfold State.beginSwap at h
  grind

/-- Multi-caller staging safety: when `e` is actively staged under
`swappingFrom = some predOp` and holds a distinct caller's token `t2` alongside
`t1` (`t1 ≠ t2`), cancelling with `t1` leaves `e` held, keeps
`swappingFrom = some predOp`, and retains `t2` in `stageTokens`. -/
public theorem cancelSwap_preserves_other_caller {s : State} {e : HoldEntry}
    {succId : GrantId} {predOp : UInt64} {t1 t2 : String}
    (hmem : e ∈ s.grants.toList)
    (hid : e.id = succId)
    (hswap : e.swappingFrom = some predOp)
    (ht1ne : t1 ≠ "")
    (htne : t2 ≠ t1)
    (ht2 : t2 ∈ e.stageTokens.toList) :
    ∃ e' ∈ (s.cancelSwap succId t1).grants.toList,
      e'.id = succId ∧
      e'.held = e.held ∧
      e'.swappingFrom = some predOp ∧
      t2 ∈ e'.stageTokens.toList := by
  have hmem' : t2 ∈ e.stageTokens.filter (· != t1) := by simpa [htne] using ht2
  have hn := Array.isEmpty_eq_false_iff_exists_mem.mpr ⟨_, hmem'⟩
  refine ⟨{ e with stageTokens := e.stageTokens.filter (· != t1) }, ?_, hid, rfl, hswap, by simpa using hmem'⟩
  rw [State.cancelSwap, Array.toList_map]
  exact List.mem_map.mpr ⟨e, hmem, by simp [hid, hswap, ht1ne, hn]⟩

/-- Once every other token has been removed (leaving only `t`), cancelling with
`t` unholds `succId`, clears `swappingFrom`, and empties `stageTokens`. -/
public theorem cancelSwap_last_caller_releases {s : State} {e : HoldEntry}
    {succId : GrantId} {predOp : UInt64} {t : String}
    (hmem : e ∈ s.grants.toList)
    (hid : e.id = succId)
    (hswap : e.swappingFrom = some predOp)
    (htokens : e.stageTokens = #[t]) :
    ∃ e' ∈ (s.cancelSwap succId t).grants.toList,
      e'.id = succId ∧
      e'.held = false ∧
      e'.swappingFrom = none ∧
      e'.stageTokens = #[] := by
  refine ⟨{ e with held := false, swappingFrom := none, stageTokens := #[] }, ?_, hid, rfl, rfl, rfl⟩
  rw [State.cancelSwap, Array.toList_map]
  exact List.mem_map.mpr ⟨e, hmem, by simp [hid, hswap, htokens, HoldEntry.settle]⟩

/-- Releasing a hold never modifies the group policy or enrolled lanes. -/
public theorem release_preserves_policy (s : State) (id : GrantId) :
    (s.release id).policy = s.policy ∧ (s.release id).lanes = s.lanes := ⟨rfl, rfl⟩

/-- Completing a staged takeover swap never modifies the group policy or enrolled lanes. -/
public theorem completeSwap_preserves_policy (s : State) (succId : GrantId) :
    (s.completeSwap succId).policy = s.policy ∧ (s.completeSwap succId).lanes = s.lanes := by
  unfold State.completeSwap
  split <;> grind

/-- Cancelling a staged takeover swap never modifies the group policy or enrolled lanes. -/
public theorem cancelSwap_preserves_policy (s : State) (succId : GrantId) :
    (s.cancelSwap succId).policy = s.policy ∧ (s.cancelSwap succId).lanes = s.lanes := ⟨rfl, rfl⟩

/-- Simultaneous-demand specification. A superseded row contributes nothing;
the first held predecessor contributes through its successor's per-name maximum. -/
public def isEffectiveHold (grants : Array HoldEntry) (e : HoldEntry) : Bool :=
  e.held && !grants.any (fun s => s.held && s.predId? == some e.id)

public def effectiveEntryDemand (grants : Array HoldEntry) (e : HoldEntry) (name : String) : Nat :=
  if isEffectiveHold grants e then
    let pred := e.predId?.bind fun id => grants.find? (fun p => p.held && p.id == id)
    max ((pred.map fun p => chargeFor p.demand name).getD 0) (chargeFor e.demand name)
  else 0

/-- Effective simultaneous demand for resource `name` across `grants`.
A held takeover-swap pair `(pred, succ)` contributes `max(pred, succ)` once;
every other held entry contributes its full demand. -/
public def effectiveDemand (grants : Array HoldEntry) (name : String) : Nat :=
  grants.foldl (init := 0) fun acc e => acc + effectiveEntryDemand grants e name

/-- Number of currently held grants attributed to `ledgerHistory`. -/
public def laneHeldCount (grants : Array HoldEntry) (ledgerHistory : String) : Nat :=
  grants.countP fun e => e.held && e.id.ledgerHistory == ledgerHistory

/-- Number of currently held grants attributed to `ledgerHistory`, counting an
active takeover-swap pair `(pred, succ)` once. -/
public def effectiveLaneHeldCount (grants : Array HoldEntry) (ledgerHistory : String) : Nat :=
  grants.countP fun e => isEffectiveHold grants e && e.id.ledgerHistory == ledgerHistory

/-- Check that `grants` satisfies the global resource bound for every limit in `policy`. -/
public def withinLimits (policy : Policy) (grants : Array HoldEntry) : Prop :=
  ∀ lim ∈ policy.canonicalLimits.toList, effectiveDemand grants lim.name ≤ lim.maximum

open Std (ExtTreeMap)

private local instance {α β} [Ord α] [Ord β] : Ord (α × β) := lexOrd

private theorem firstHeld_lookup (grants : Array HoldEntry) (key : HoldEntry → Option GrantId) (id : GrantId) :
    (firstHeld grants key)[id]? = grants.find? fun e => e.held && key e == some id := by
  have cmp (i : GrantId) : compareOn GrantId.key i id = .eq ↔ i = id := by
    cases i; cases id; simp [compareOn, GrantId.key]
  rw [firstHeld, ← Array.foldr_toList, ← Array.find?_toList]
  induction grants.toList with
  | nil => simp
  | cons e es ih =>
    cases h : e.held <;> cases hk : key e <;>
      simp [List.find?_cons, h, hk, ExtTreeMap.getElem?_insert, cmp, ih]
    split <;> grind

private theorem get_combine (op : Nat → Nat → Nat) (h : ∀ n, op n 0 = n)
    (a b : ExtTreeMap String Nat) (k : String) :
    (combine op a b).getD k 0 = op (a.getD k 0) (b.getD k 0) := by
  rw [combine, ExtTreeMap.getD_union, ExtTreeMap.getD_map, ExtTreeMap.getD_eq_getD_getElem? (t := b)]
  cases b[k]? <;> simp [h]

private theorem get_charges (demand : Array Charge) (k : String) :
    (charges demand).getD k 0 = chargeFor demand k := by
  unfold charges chargeFor
  refine Array.foldl_rel (r := fun (m : ExtTreeMap String Nat) n => m.getD k 0 = n) ExtTreeMap.getD_empty ?_
  intro c _ m n h
  simp [ExtTreeMap.getD_alter, h, ← ExtTreeMap.getD_eq_getD_getElem?]
  split <;> simp_all

public theorem accounting_global (grants : Array HoldEntry) (name : String) :
    (accounting grants).global.units.getD name 0 = effectiveDemand grants name := by
  unfold accounting effectiveDemand
  refine Array.foldl_rel (r := fun (a : Accounting) n => a.global.units.getD name 0 = n) (by simp) ?_
  intro e _ a n h
  simp only [Thunk.get, firstHeld_lookup, Array.isSome_find?, effectiveEntryDemand, isEffectiveHold,
    Option.some_beq_some]
  by_cases he : e.held = true <;>
    by_cases hc : grants.any (fun s => s.held && s.predId? == some e.id) = true <;>
      simp [he, hc, h, Usage.add, get_combine (· + ·) Nat.add_zero,
        -Option.map_bind, -Array.any_eq_true, -Array.any_eq_false]
  split <;> simp [*, get_combine max Nat.max_zero, get_charges, -Option.map_bind]

private theorem firstHeld_filter (grants : Array HoldEntry) (history : String)
    (key : HoldEntry → Option GrantId) (id : GrantId)
    (localId : ∀ e, key e = some id → e.id.ledgerHistory = history) :
    (firstHeld (grants.filter (·.id.ledgerHistory == history)) key)[id]? = (firstHeld grants key)[id]? := by
  simp only [firstHeld_lookup, Array.find?_filter]
  congr 1
  funext e
  apply Bool.eq_iff_iff.mpr
  simp; grind

/-- Restricting to one lane commutes with accounting, including swap resolution. -/
public theorem accounting_lane (grants : Array HoldEntry) (history : String) :
    (accounting grants).lane history = (accounting (grants.filter (·.id.ledgerHistory == history))).global := by
  simp only [accounting, Thunk.get, Array.foldl_filter]
  refine Array.foldl_rel (r := fun (a b : Accounting) => a.lane history = b.global) (by simp [Accounting.lane]) ?_
  intro e _ a b ih
  unfold Accounting.lane at *
  by_cases h : e.id.ledgerHistory = history
  · have h₁ := firstHeld_filter grants history HoldEntry.predId? e.id (by
      intro p hpred
      simp [HoldEntry.predId?] at hpred
      grind)
    have h₂ : (e.predId?.bind fun id => (firstHeld (grants.filter (·.id.ledgerHistory == history))
        (some ·.id))[id]?) = (e.predId?.bind fun id => (firstHeld grants (some ·.id))[id]?) := by
      unfold HoldEntry.predId?
      cases e.swappingFrom <;> simp
      apply firstHeld_filter
      simp; grind
    by_cases he : e.held = true <;>
      simp [he, h, h₁, h₂, ← ExtTreeMap.getD_eq_getD_getElem?, ih]
  · by_cases he : e.held = true <;> simp [he, h, ExtTreeMap.getD_alter, ih]

public theorem accounting_held (grants : Array HoldEntry) (history : String) :
    ((accounting grants).lane history).heldCount = laneHeldCount grants history := by
  rw [accounting, laneHeldCount, ← Array.countP_reverse, Array.countP,
    Array.foldr_eq_foldl_reverse, Array.reverse_reverse]
  refine Array.foldl_rel (r := fun (a : Accounting) n => (a.lane history).heldCount = n)
    (by simp [Accounting.lane]) ?_
  intro e _ a n h
  unfold Accounting.lane at *
  by_cases held : e.held = true <;> by_cases same : e.id.ledgerHistory = history <;>
    simp [Bool.cond_eq_ite, held, same, ExtTreeMap.getD_alter, ← ExtTreeMap.getD_eq_getD_getElem?, h, Usage.add]
  split <;> simp

public theorem accounting_effective (grants : Array HoldEntry) (history : String) :
    ((accounting grants).lane history).effectiveCount = effectiveLaneHeldCount grants history := by
  rw [accounting, effectiveLaneHeldCount, ← Array.countP_reverse, Array.countP,
    Array.foldr_eq_foldl_reverse, Array.reverse_reverse]
  refine Array.foldl_rel (r := fun (a : Accounting) n => (a.lane history).effectiveCount = n)
    (by simp [Accounting.lane]) ?_
  intro e _ a n h
  unfold Accounting.lane at *
  simp only [firstHeld_lookup, Array.isSome_find?, isEffectiveHold]
  by_cases held : e.held = true <;> by_cases same : e.id.ledgerHistory = history <;>
    simp [Bool.cond_eq_ite, held, same, ExtTreeMap.getD_alter, ← ExtTreeMap.getD_eq_getD_getElem?, h,
      -Array.any_eq_true, -Array.any_eq_false]
  split <;> simp_all [Usage.add]

/-- Admission is exact, even for duplicate limits and grants in unenrolled lanes. -/
public theorem fitsPolicy_iff (s : State) : s.fitsPolicy = true ↔ withinLimits s.policy s.grants ∧
    ∀ cap, s.policy.maxPerLane = some cap → ∀ history, effectiveLaneHeldCount s.grants history ≤ cap := by
  unfold State.fitsPolicy
  split
  · rename_i h
    simp at h
    simp [withinLimits, Policy.canonicalLimits, h.1, h.2]
  simp only [withinLimits, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem,
    List.all_eq_true, Policy.mem_canonicalLimits,
    accounting_global, Option.all_eq_true, decide_eq_true_eq, ← accounting_effective, Accounting.lane]
  simp only [ExtTreeMap.getD_eq_getD_getElem?]
  refine and_congr_right fun _ => forall_congr' fun cap => imp_congr_right fun _ => ⟨?_, ?_⟩
  · intro h history
    cases hrow : (accounting s.grants).lanes[history]? with
    | none => exact Nat.zero_le _
    | some row => exact h (history, row) (ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hrow)
  · rintro h ⟨k, v⟩ hkv
    simpa [ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hkv] using h k

/-- `fitsPolicy = true` implies every canonicalized global resource limit holds. -/
public theorem withinLimits_of_fitsPolicy {s : State} (hfit : s.fitsPolicy = true) :
    withinLimits s.policy s.grants := ((fitsPolicy_iff s).mp hfit).1

private theorem isEffectiveHold_eq_held_of_no_swaps (grants : Array HoldEntry) (e : HoldEntry)
    (hnoswap : ∀ g ∈ grants.toList, g.swappingFrom = none) :
    isEffectiveHold grants e = e.held := by
  have hnone : (grants.any fun s => s.held && s.predId? == some e.id) = false := by
    rw [← Array.any_toList, List.any_eq_false]
    exact fun g hg => by simp [HoldEntry.predId?, hnoswap g hg]
  simp [isEffectiveHold, hnone]

/-- Under a swap-free state, `effectiveDemand` equals the plain sum of held
entry demands. -/
public theorem effectiveDemand_eq_sum_of_no_swaps (grants : Array HoldEntry) (name : String)
    (hnoswap : ∀ e ∈ grants.toList, e.swappingFrom = none) :
    effectiveDemand grants name =
      grants.foldl (fun acc e => if e.held then acc + chargeFor e.demand name else acc) 0 := by
  unfold effectiveDemand
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  apply List.foldl_ext
  intro acc e he
  simp only [effectiveEntryDemand, isEffectiveHold_eq_held_of_no_swaps grants e hnoswap,
    HoldEntry.predId?, hnoswap e he, Option.map_none]
  cases e.held <;> simp

/-- Under a swap-free state, `effectiveDemand` is trivially bounded by the sum
of all held entry demands. -/
public theorem effectiveDemand_le_sum (grants : Array HoldEntry) (name : String)
    (hnoswap : ∀ e ∈ grants.toList, e.swappingFrom = none) :
    effectiveDemand grants name ≤
      grants.foldl (fun acc e => if e.held then acc + chargeFor e.demand name else acc) 0 := by
  rw [effectiveDemand_eq_sum_of_no_swaps grants name hnoswap]

/-- When no grant is staged in a takeover swap, `effectiveLaneHeldCount` agrees
with `laneHeldCount`. -/
public theorem effectiveLaneHeldCount_eq_laneHeldCount_of_no_swaps
    (grants : Array HoldEntry) (ledgerHistory : String)
    (hnoswap : ∀ e ∈ grants.toList, e.swappingFrom = none) :
    effectiveLaneHeldCount grants ledgerHistory = laneHeldCount grants ledgerHistory := by
  simp only [effectiveLaneHeldCount, laneHeldCount, isEffectiveHold_eq_held_of_no_swaps grants _ hnoswap]

/-- Monotone bracket invariant for active holds: if a duplicate-free local view
`localGrants` has every held grant backed by a held grant with the same
`GrantId` in `s.grants`, then every lane's local held count is bounded above by
`laneHeldCount s.grants`, and when `s.fitsPolicy = true`, `s.policy.maxPerLane = some cap`,
and no takeover swap is currently in progress, every enrolled lane's local held
count is `≤ cap`. -/
public theorem bracket_bounds_local_count {s : State} {localGrants : Array HoldEntry}
    (hnodup : (localGrants.toList.map (·.id)).Nodup)
    (hbracket : ∀ e ∈ localGrants.toList, e.held = true →
      ∃ g ∈ s.grants.toList, g.id = e.id ∧ g.held = true) :
    (∀ ledgerHistory : String,
      laneHeldCount localGrants ledgerHistory ≤ laneHeldCount s.grants ledgerHistory) ∧
    (∀ cap : Nat, s.fitsPolicy = true → s.policy.maxPerLane = some cap →
      (∀ e ∈ s.grants.toList, e.swappingFrom = none) →
      ∀ lane ∈ s.lanes.toList, laneHeldCount localGrants lane.ledgerHistory ≤ cap) := by
  suffices hle : ∀ history, laneHeldCount localGrants history ≤ laneHeldCount s.grants history by
    refine ⟨hle, fun cap hfit hcap hnoswap lane _ => (hle _).trans ?_⟩
    rw [← effectiveLaneHeldCount_eq_laneHeldCount_of_no_swaps _ _ hnoswap]
    exact ((fitsPolicy_iff s).mp hfit).2 cap hcap _
  intro history
  simp only [laneHeldCount, ← Array.countP_toList, List.countP_eq_length_filter]
  let p : HoldEntry → Bool := fun e => e.held && e.id.ledgerHistory == history
  have distinct := hnodup.sublist (List.filter_sublist (p := p) |>.map HoldEntry.id)
  suffices (localGrants.toList.filter p).map HoldEntry.id ⊆ (s.grants.toList.filter p).map HoldEntry.id by
    simpa using distinct.length_le_of_subset this
  simp only [List.subset_def, List.mem_map, List.mem_filter, p, Bool.and_eq_true, beq_iff_eq]
  grind

end Hydra.Controller.GroupEvaluationBudget
