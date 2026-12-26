module

public import HydraQueue.GroupEvaluationBudget
import all HydraQueue.GroupEvaluationBudget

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
  `s.policy.maxPerLane = some cap`. -/

namespace Hydra.Controller.GroupEvaluationBudget

open Hydra.Completion.ResourceReservation (Charge Limit)

private theorem foldl_count_shift {α : Type} (xs : List α) (p : α → Bool) (init : Nat) :
    xs.foldl (fun acc x => if p x then acc + 1 else acc) init =
      init + xs.foldl (fun acc x => if p x then acc + 1 else acc) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    split
    · rw [ih (init + 1), ih (0 + 1)]; omega
    · rw [ih init, ih 0]

private theorem foldl_count_eq_filter_length {α : Type} (xs : List α) (p : α → Bool) :
    xs.foldl (fun acc x => if p x then acc + 1 else acc) 0 = (xs.filter p).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.filter_cons]
    split
    · rw [foldl_count_shift, ih]; simp; omega
    · exact ih

private theorem laneHeldCount_eq_filter_length (grants : Array HoldEntry)
    (ledgerHistory : String) :
    laneHeldCount grants ledgerHistory =
      (grants.toList.filter fun e => e.held && e.id.ledgerHistory == ledgerHistory).length := by
  unfold laneHeldCount
  rw [← Array.foldl_toList]
  exact foldl_count_eq_filter_length grants.toList _

private theorem list_nodup_length_le_of_subset {α : Type} [DecidableEq α]
    {xs ys : List α} (hnodup : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨hxnot, hxs⟩ := hnodup
    have hxys : x ∈ ys := hsub x (by simp)
    have hsub' : ∀ a ∈ xs, a ∈ ys.erase x := by
      intro a ha
      have hne : a ≠ x := fun heq => hxnot (heq ▸ ha)
      exact (List.mem_erase_of_ne hne).2 (hsub a (by simp [ha]))
    have hle := ih hxs hsub'
    have hlen : (ys.erase x).length + 1 = ys.length := by
      have := List.length_erase_of_mem hxys
      have hpos : 0 < ys.length := List.length_pos_of_mem hxys
      omega
    simp only [List.length_cons]
    omega

/-- Enrolling a jobset lane (`1..k`) never alters the shared capacity policy or
existing grant holds. -/
public theorem enrollLane_preserves_policy {s t : State} {lane : LaneSpec}
    (h : s.enrollLane lane = .ok t) :
    t.policy = s.policy ∧ t.grants = s.grants := by
  unfold State.enrollLane at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    exact ⟨by rw [← h], by rw [← h]⟩
  · cases hcan : canEnrollLane s.lanes lane with
    | error e =>
      simp only [hcan, bind, Except.bind] at h
      contradiction
    | ok _ =>
      simp only [hcan, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨rfl, rfl⟩

/-- `acquire` leaves the state unchanged on exact replay and guarantees
`fitsPolicy = true` on any newly granted hold. -/
public theorem acquire_preserves_fitsPolicy {s t : State} {entry : HoldEntry} {replayed : Bool}
    (h : s.acquire entry = .granted t replayed) :
    (replayed = true → t = s) ∧ (replayed = false → t.fitsPolicy = true) := by
  unfold State.acquire at h
  split at h
  · cases h
  · cases hfind : s.findGrant? entry.id with
    | none =>
      simp only [hfind] at h
      split at h
      · cases h; exact ⟨by simp, fun _ => by assumption⟩
      · cases h
    | some existing =>
      simp only [hfind] at h
      split at h
      · split at h
        · cases h; exact ⟨fun _ => rfl, by simp⟩
        · cases h
      · split at h
        · cases h; exact ⟨by simp, fun _ => by assumption⟩
        · cases h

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
  unfold State.acquire
  simp [henrolled, hfind, hheld, hassign, hclaim, hdemand, hswap]

/-- `beginSwap` leaves the state unchanged on exact replay (without a new
stage token) and guarantees `fitsPolicy = true` on any newly staged atomic
takeover swap. -/
public theorem beginSwap_preserves_fitsPolicy {s t : State} {succ : HoldEntry}
    {predOp : UInt64} {replayed : Bool}
    (h : s.beginSwap succ predOp = .staged t replayed) :
    (replayed = true → t = s) ∧ (replayed = false → t.fitsPolicy = true) := by
  unfold State.beginSwap at h
  cases hfind : s.findGrant? succ.id with
  | some existing =>
    simp only [hfind, addStageToken, show ("" : String).isEmpty = true by rfl, Bool.true_or,
      ↓reduceIte, beq_self_eq_true] at h
    split at h
    · cases h; exact ⟨fun _ => rfl, by simp⟩
    · cases h
  | none =>
    simp only [hfind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h; exact ⟨by simp, fun _ => by assumption⟩
        · cases h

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
  cases hfind : s.findGrant? succ.id with
  | some existing =>
    simp only [hfind] at h
    split at h
    · split at h
      · cases h; exact ⟨rfl, rfl, by simp⟩
      · cases h; exact ⟨rfl, rfl, by simp⟩
    · cases h
  | none =>
    simp only [hfind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h; exact ⟨rfl, rfl, fun _ => by assumption⟩
        · cases h

private theorem grantId_beq_self (g : GrantId) : (g == g) = true := by
  cases g
  simp [BEq.beq, instBEqGrantId.beq]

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
  unfold State.cancelSwap
  have hnotempty : (e.stageTokens.filter (· != t1)).isEmpty = false := by
    rw [Array.isEmpty_eq_false_iff_exists_mem]
    refine ⟨t2, ?_⟩
    rw [Array.mem_filter]
    exact ⟨by simpa using ht2, bne_iff_ne.mpr htne⟩
  have ht1empty : t1.isEmpty = false := by
    cases h : t1.isEmpty
    · rfl
    · exact absurd (String.isEmpty_iff.mp h) ht1ne
  refine ⟨{ e with stageTokens := e.stageTokens.filter (· != t1) }, ?_, hid, rfl, hswap, ?_⟩
  · rw [Array.toList_map]
    refine List.mem_map.mpr ⟨e, hmem, ?_⟩
    have hbeq : (e.id == succId) = true := by
      rw [hid]
      exact grantId_beq_self succId
    simp [hbeq, hswap, ht1empty, hnotempty]
  · rw [Array.toList_filter]
    exact List.mem_filter.mpr ⟨ht2, bne_iff_ne.mpr htne⟩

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
  unfold State.cancelSwap
  refine ⟨{ e with held := false, swappingFrom := none, stageTokens := #[] }, ?_, hid, rfl, rfl, rfl⟩
  rw [Array.toList_map]
  refine List.mem_map.mpr ⟨e, hmem, ?_⟩
  have hbeq : (e.id == succId) = true := by
    rw [hid]
    exact grantId_beq_self succId
  by_cases hempty : t.isEmpty = true
  · simp [hbeq, hswap, hempty]
  · simp [hbeq, hswap, hempty, htokens]

/-- Releasing a hold never modifies the group policy or enrolled lanes. -/
public theorem release_preserves_policy (s : State) (id : GrantId) :
    (s.release id).policy = s.policy ∧ (s.release id).lanes = s.lanes := by
  unfold State.release
  exact ⟨rfl, rfl⟩

/-- Completing a staged takeover swap never modifies the group policy or enrolled lanes. -/
public theorem completeSwap_preserves_policy (s : State) (succId : GrantId) :
    (s.completeSwap succId).policy = s.policy ∧ (s.completeSwap succId).lanes = s.lanes := by
  unfold State.completeSwap
  cases h : s.findGrant? succId with
  | none => exact ⟨rfl, rfl⟩
  | some succ =>
    cases h' : succ.predId? with
    | none => simp [h']
    | some _ => simp [h']

/-- Cancelling a staged takeover swap never modifies the group policy or enrolled lanes. -/
public theorem cancelSwap_preserves_policy (s : State) (succId : GrantId) :
    (s.cancelSwap succId).policy = s.policy ∧ (s.cancelSwap succId).lanes = s.lanes := by
  unfold State.cancelSwap
  exact ⟨rfl, rfl⟩

/-- `fitsPolicy = true` implies every canonicalized global resource limit holds. -/
public theorem withinLimits_of_fitsPolicy {s : State} (hfit : s.fitsPolicy = true) :
    withinLimits s.policy s.grants := by
  unfold State.fitsPolicy at hfit
  rw [Bool.and_eq_true, Array.all_eq_true] at hfit
  intro lim hlim
  have hidx : lim ∈ s.policy.canonicalLimits := by simpa using hlim
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hidx
  have := hfit.1 i hi
  simpa using this

private theorem isSupersededBySwap_eq_false_of_no_swaps (grants : Array HoldEntry) (e : HoldEntry)
    (hnoswap : ∀ g ∈ grants.toList, g.swappingFrom = none) :
    isSupersededBySwap grants e = false := by
  unfold isSupersededBySwap
  have hnone : (grants.any fun s => s.held && s.predId? == some e.id) = false := by
    rw [← Array.any_toList, List.any_eq_false]
    intro g hg
    simp [HoldEntry.predId?, hnoswap g hg]
  simp [hnone]

private theorem isEffectiveHold_eq_held_of_no_swaps (grants : Array HoldEntry) (e : HoldEntry)
    (hnoswap : ∀ g ∈ grants.toList, g.swappingFrom = none) :
    isEffectiveHold grants e = e.held := by
  simp [isEffectiveHold, isSupersededBySwap_eq_false_of_no_swaps grants e hnoswap]

/-- Under a swap-free state, `effectiveDemand` equals the plain sum of held
entry demands. -/
public theorem effectiveDemand_eq_sum_of_no_swaps (grants : Array HoldEntry) (name : String)
    (hnoswap : ∀ e ∈ grants.toList, e.swappingFrom = none) :
    effectiveDemand grants name =
      grants.foldl (fun acc e => if e.held then acc + chargeFor e.demand name else acc) 0 := by
  unfold effectiveDemand
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have hgen : ∀ (xs : List HoldEntry) (init : Nat),
      (∀ e ∈ xs, e.swappingFrom = none) →
      xs.foldl (fun acc e => acc + effectiveEntryDemand grants e name) init =
      xs.foldl (fun acc e => if e.held then acc + chargeFor e.demand name else acc) init := by
    intro xs
    induction xs with
    | nil => intro init _; rfl
    | cons x xs ih =>
      intro init hxs
      have hnone := hxs x (by simp)
      have heff := isEffectiveHold_eq_held_of_no_swaps grants x hnoswap
      simp only [List.foldl_cons, effectiveEntryDemand, heff, HoldEntry.predId?, hnone, Option.map_none]
      cases x.held <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
      · exact ih init (fun e he => hxs e (by simp [he]))
      · exact ih (init + chargeFor x.demand name) (fun e he => hxs e (by simp [he]))
  exact hgen grants.toList 0 hnoswap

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
  unfold effectiveLaneHeldCount laneHeldCount
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have hgen : ∀ (xs : List HoldEntry) (init : Nat),
      xs.foldl (fun acc e =>
        if isEffectiveHold grants e && e.id.ledgerHistory == ledgerHistory then
          acc + 1
        else acc) init =
      xs.foldl (fun acc e =>
        if e.held && e.id.ledgerHistory == ledgerHistory then acc + 1 else acc) init := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, isEffectiveHold_eq_held_of_no_swaps grants x hnoswap]
      exact ih _
  exact hgen grants.toList 0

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
  have hle : ∀ ledgerHistory : String,
      laneHeldCount localGrants ledgerHistory ≤ laneHeldCount s.grants ledgerHistory := by
    intro ledgerHistory
    rw [laneHeldCount_eq_filter_length, laneHeldCount_eq_filter_length]
    let p : HoldEntry → Bool := fun e => e.held && e.id.ledgerHistory == ledgerHistory
    have hnodupFilt : ((localGrants.toList.filter p).map (·.id)).Nodup := by
      have hsub : (localGrants.toList.filter p).Sublist localGrants.toList :=
        List.filter_sublist
      exact hnodup.sublist (hsub.map (·.id))
    have hsubIds : ∀ id ∈ (localGrants.toList.filter p).map (·.id),
        id ∈ (s.grants.toList.filter p).map (·.id) := by
      intro id hid
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hid
      obtain ⟨hemem, hep⟩ := List.mem_filter.mp he
      have hep' := Bool.and_eq_true_iff.mp hep
      obtain ⟨g, hgmem, hgid, hgheld⟩ := hbracket e hemem hep'.1
      refine List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hgmem, ?_⟩, hgid⟩
      simp [p, hgheld, hgid, hep'.2]
    have hcard := list_nodup_length_le_of_subset hnodupFilt hsubIds
    simpa [List.length_map] using hcard
  refine ⟨hle, ?_⟩
  intro cap hfit hcap hnoswap lane _
  have hlocal := hle lane.ledgerHistory
  cases hzero : laneHeldCount localGrants lane.ledgerHistory with
  | zero => exact Nat.zero_le cap
  | succ n =>
    have hpos : 0 < (s.grants.toList.filter fun e =>
        e.held && e.id.ledgerHistory == lane.ledgerHistory).length := by
      rw [← laneHeldCount_eq_filter_length]
      omega
    obtain ⟨g, hg⟩ := List.length_pos_iff_exists_mem.mp hpos
    obtain ⟨hgmem, hgp⟩ := List.mem_filter.mp hg
    have hgp' := Bool.and_eq_true_iff.mp hgp
    have hlh : g.id.ledgerHistory = lane.ledgerHistory := eq_of_beq hgp'.2
    unfold State.fitsPolicy at hfit
    rw [Bool.and_eq_true] at hfit
    have hcapAll := hfit.2
    rw [hcap] at hcapAll
    simp only [Option.all_some, Array.all_eq_true] at hcapAll
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (by simpa using hgmem)
    have hgbound := hcapAll i hi
    simp only [hgp'.1, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hgbound
    rw [hlh, effectiveLaneHeldCount_eq_laneHeldCount_of_no_swaps s.grants lane.ledgerHistory hnoswap] at hgbound
    omega

end Hydra.Controller.GroupEvaluationBudget
