module

public import HydraPlanningLaws.Forecast.Locality.Grouped.Minimum
public import HydraQueueNixLaws.Planning.WorkerLocality.Grouped.Cost
public import HydraQueueNix.Planning.WorkerLocality.Roster
import all HydraQueue.Planning.WorkerLocality.Roster
import all HydraQueueNix.Planning.WorkerLocality.Roster
import all HydraQueueNix.Planning.WorkerLocality
import all HydraPlanningLaws.Forecast.Locality.Grouped.Minimum
import HydraPlanning.PhaseAdvice
import HydraFoundationProof.WP

namespace Hydra.Controller.Planning.WorkerLocality.Roster

open Hydra.Scheduler Locality.Grouped Snapshot
open Hydra.Controller.DurableQueue.RealizationEligibility (Policy)
open Hydra.Controller.Planning.WorkerLocality.Grouped (destination)
open Hydra.WP Std.WP

/-- Every accepted row is for this exact read and these ordered proposals. -/
public theorem accepted {q : Request} (r : Accepted q) :
    r.val.map Reply.item = q.items ∧ ∀ row ∈ r.val, row.scope = q.scope := by
  have h := r.property
  simp only [matchesRequest, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem,
    decide_eq_true_eq] at h
  exact ⟨h.1.1.2, h.1.2⟩

variable {config : Config} {policy : Policy} {offers : Capture} {inc : Plan}
  {invocation cut : String} {q : Request}

/-- Preserve every captured coordinate including the resolved grant,
provisioned scope and the hard snapshot of these offers. -/
public theorem captured (made : request? config policy offers inc invocation cut = some q)
    (r : Accepted q) :
    q.scope = ⟨offers.snapshot, invocation, cut⟩ ∧
    ∀ row ∈ r.val, row.scope = q.scope ∧ ∃ t : Target offers policy,
      row.item = item t ∧ destination offers t.choice =
        (row.item.grant.request.claimant, row.item.root) := by
  obtain ⟨order, scope⟩ := accepted r
  simp [request?, Option.bind_eq_some_iff] at made
  obtain ⟨_, _, _, batch, _, _, rfl⟩ := made
  refine ⟨rfl, ?_⟩
  intro row hr
  have mem : row.item ∈ batch.map item := by
    rw [← show r.val.map Reply.item = batch.map item from order]
    exact Array.mem_map.mpr ⟨row, hr, rfl⟩
  obtain ⟨t, _, eq⟩ := Array.mem_map.mp mem
  refine ⟨scope row hr, t, eq.symm, ?_⟩
  rw [← eq, Grouped.destination_target, t.claimant]
  rfl

/-- The provider's physical premise. Each reply reports the complete
missing set at one common observation and its exact NAR lengths. -/
public def Agrees (r : Accepted q) (i : Inventory) : Prop :=
  ∀ row ∈ r.val,
    (row.missing.toList.map Prod.fst).toFinset =
      i.missing row.item.grant.request.claimant row.item.root ∧
    ∀ pair ∈ row.missing, pair.2 = i.size pair.1

/-- Exactly when finite requirements per root and registration sets per
receiver explain the reported gaps. The witnesses need not be the actual
reference graph or the physical inventories. -/
public theorem compatible_iff (rows : Array Reply) :
    compatible rows = true ↔
      ∃ (required : String → Finset String) (registered : UInt64 → Finset String),
        ∀ row ∈ rows, (row.missing.toList.map Prod.fst).toFinset =
          required row.item.root \ registered row.item.grant.request.claimant := by
  simp only [compatible, Array.all_eq_true_iff_forall_mem, List.all_eq_true, ite_eq_right_iff,
    Std.HashSet.contains_iff_mem, Std.HashSet.mem_ofList,
    List.contains_iff_mem, List.mem_flatMap, Array.mem_toList_iff, List.mem_map, Prod.mk.injEq]
  constructor
  · intro consistent
    let seen := (rows.toList.flatMap names).toFinset
    let paths (f : Reply → Bool) := ((rows.toList.filter f).flatMap names).toFinset
    refine ⟨fun root => paths (·.item.root == root),
      fun k => seen \ paths (·.item.grant.request.claimant == k), ?_⟩
    intro row hr
    ext p
    change p ∈ (names row).toFinset ↔ _
    simp only [paths, seen, List.mem_toFinset, List.mem_flatMap, List.mem_filter,
      Array.mem_toList_iff, beq_iff_eq, Finset.mem_sdiff]
    constructor
    · intro hp
      exact ⟨⟨row, ⟨hr, rfl⟩, hp⟩, fun bad => bad.2 ⟨row, ⟨hr, rfl⟩, hp⟩⟩
    · rintro ⟨⟨source, ⟨hs, same⟩, hp⟩, absent⟩
      obtain ⟨other, ⟨ho, store⟩, missing⟩ := of_not_not fun no => absent ⟨⟨source, hs, hp⟩, no⟩
      exact consistent row hr source hs same p hp ⟨other, ho, p, missing, store, rfl⟩
  · rintro ⟨required, registered, agrees⟩ row hr source hs same p hp
      ⟨other, ho, _, missing, store, rfl⟩
    have mem (r : Reply) (h : r ∈ rows) (path : String) :
        path ∈ names r ↔ path ∈ required r.item.root ∧
          path ∉ registered r.item.grant.request.claimant := by
      rw [← Finset.mem_sdiff, ← agrees r h, List.mem_toFinset]
      rfl
    rw [mem row hr, ← same, ← store]
    exact ⟨((mem source hs _).mp hp).1, ((mem other ho _).mp missing).2⟩

private def paths (r : Accepted q) (k : UInt64) (root : String) : Option (Finset String) :=
  (r.val.find? fun row =>
    row.item.grant.request.claimant == k && row.item.root == root).map fun row =>
      (row.missing.toList.map Prod.fst).toFinset

private def size (r : Accepted q) (p : String) : Option Nat :=
  ((r.val.flatMap Reply.missing).find? (·.1 == p)).map Prod.snd

/-- Lower the checked rows to the bounded reference. Only a measured
empty missing set can supply a zero-cost root. -/
public def observation (offers : Capture) (r : Accepted q) : Locality.Grouped.Observation where
  snapshotId := q.scope.snapshot.id
  destination := destination offers
  inventory := ⟨fun k root => (paths r k root).getD ∅, fun p => (size r p).getD 0⟩
  measured k root := (paths r k root).isSome

variable {r : Accepted q} {i : Inventory}

private theorem paths_eq (h : Agrees r i) {k root ps} (hp : paths r k root = some ps) :
    ps = i.missing k root := by
  obtain ⟨row, found, rfl⟩ := Option.map_eq_some_iff.mp hp
  have eq := Array.find?_some found
  simp only [Bool.and_eq_true, beq_iff_eq] at eq
  rw [← eq.1, ← eq.2]
  exact (h row (Array.mem_of_find?_eq_some found)).1

private theorem size_eq (h : Agrees r i) {p n} (e : size r p = some n) :
    n = i.size p := by
  obtain ⟨pair, found, rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨row, hr, hm⟩ := Array.mem_flatMap.mp (Array.mem_of_find?_eq_some found)
  have selected := Array.find?_some found
  have eq : pair.1 = p := beq_iff_eq.mp selected
  rw [← eq]
  exact (h row hr).2 pair hm

private theorem cost (h : Agrees r i) {p : Plan}
    (hc : (observation offers r).covers p = true) :
    (observation offers r).inventory.cost (destination offers) p =
      i.cost (destination offers) p := by
  simp only [Locality.Grouped.Observation.covers, observation, Array.all_eq_true_iff_forall_mem,
    Bool.and_eq_true] at hc
  have root (x : UInt64 × String)
      (hx : x ∈ (p.selected.toList.map (destination offers)).toFinset) :
      (observation offers r).inventory.missing x.1 x.2 = i.missing x.1 x.2 ∧
      ∀ a ∈ i.missing x.1 x.2, (observation offers r).inventory.size a = i.size a := by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    have hh := hc s (by simpa using hs)
    obtain ⟨ps, hp⟩ := Option.isSome_iff_exists.mp hh.1.2
    have eq := paths_eq h hp
    constructor
    · simp [observation, hp, eq]
    · intro a ha
      have pos := ((of_decide_eq_true hh.2) a (by simpa [hp, eq] using ha)).2
      cases e : size r a with
      | none => simp [e] at pos
      | some n => simpa [observation, e] using size_eq h e
  apply Finset.sum_congr
  · apply Finset.biUnion_congr rfl
    intro x hx
    rw [(root x hx).1]
  · intro x hx
    obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact (root t ht).2 a ha

local notation "Token" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true

private theorem pure_apply {ε α : Type} (x : α) (s : Token) :
    (pure x : EIO ε α) s = .ok x s := by
  apply Triple.ok_of
  vcgen

private theorem bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β} {b : β} {s t : Token} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen
    grind
  · rintro ⟨a, u, hx, hf⟩
    rw [EIO.bind_of_ok _ hx, hf]

private theorem tryCatch_ok {ε α : Type} {x : EIO ε α} {f : ε → EIO ε α} {a : α} {s t : Token} :
    (tryCatch x f) s = .ok a t ↔
      x s = .ok a t ∨ ∃ e u, x s = .error e u ∧ f e u = .ok a t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen <;> grind
  · rintro (hx | ⟨e, u, hx, hf⟩)
    · apply Triple.ok_of; vcgen <;> grind
    · apply Triple.ok_of; vcgen <;> grind

end

private theorem uncaught {α : Type} {x : IO (Option α)} {v : α} {s t : Token}
    (ok : tryCatch x (fun _ => pure none) s = .ok (some v) t) :
    x s = .ok (some v) t := by
  rcases tryCatch_ok.mp ok with hx | ⟨_, _, _, hf⟩
  · exact hx
  · rw [pure_apply] at hf; cases hf

/-- A successful read came from this exact provider invocation in the
given monotonic comparison window. A missing reply cannot supply rows. -/
public theorem readTimed_some {clock : IO Nat} {provider : Provider} {start deadline : Nat}
    {s t : Token} {after : Nat} (ok : readTimed clock provider q start deadline s = .ok (some (r, after)) t) :
    ∃ before a b, clock s = .ok before a ∧ provider q deadline a = .ok (some r.val) b ∧
      clock b = .ok after t ∧ start ≤ before ∧ before ≤ after ∧ after < deadline := by
  unfold readTimed at ok
  have run := uncaught ok
  split at run
  case isFalse => rw [pure_apply] at run; cases run
  obtain ⟨before, a, first, rest⟩ := bind_ok.mp run
  split at rest
  case isFalse => rw [pure_apply] at rest; cases rest
  rename_i timely
  obtain ⟨reply, b, provided, rest⟩ := bind_ok.mp rest
  cases reply with
  | none => simp [check] at rest; rw [pure_apply] at rest; cases rest
  | some rows =>
    cases verified : check q (some rows) with
    | none => rw [verified] at rest; dsimp only at rest; rw [pure_apply] at rest; cases rest
    | some result =>
      rw [verified] at rest
      obtain ⟨finishTime, u, last, done⟩ := bind_ok.mp rest
      split at done
      case isFalse => rw [pure_apply] at done; cases done
      rename_i finish
      rw [pure_apply] at done
      cases done
      simp only [Bool.and_eq_true, decide_eq_true_eq] at timely finish
      have same : r.val = rows := by
        simp [check] at verified
        obtain ⟨_, rfl⟩ := verified
        rfl
      rw [same]
      exact ⟨before, a, b, first, provided, last, timely.1, finish⟩

/-- The optional check preserves the underlying call and its clock bounds.
The finite witnesses also give a pricing inventory for any interpretation
of the reported NAR lengths. -/
public theorem readTimed_commonSource {clock : IO Nat} {provider : Provider}
    {start deadline : Nat} {s t : Token} {after : Nat}
    (ok : readTimed clock (commonSource provider) q start deadline s = .ok (some (r, after)) t) :
    (∃ before a b, clock s = .ok before a ∧ provider q deadline a = .ok (some r.val) b ∧
      clock b = .ok after t ∧ start ≤ before ∧ before ≤ after ∧ after < deadline) ∧
    ∃ (required : String → Finset String) (registered : UInt64 → Finset String),
      (∀ row ∈ r.val, (row.missing.toList.map Prod.fst).toFinset =
        required row.item.root \ registered row.item.grant.request.claimant) ∧
      ∀ size : String → Nat, (∀ row ∈ r.val, ∀ pair ∈ row.missing, pair.2 = size pair.1) →
        Agrees r ⟨fun k root => required root \ registered k, size⟩ := by
  obtain ⟨before, a, b, first, response, last, bounds⟩ := readTimed_some ok
  unfold commonSource at response
  obtain ⟨result, _, supplied, rest⟩ := bind_ok.mp response
  cases result with
  | none => dsimp only at rest; rw [pure_apply] at rest; cases rest
  | some rows =>
    dsimp only at rest
    split at rest
    case isFalse => rw [pure_apply] at rest; cases rest
    rename_i tested
    rw [pure_apply] at rest
    cases rest
    simp only [Bool.and_eq_true] at tested
    obtain ⟨required, registered, gaps⟩ := (compatible_iff r.val).mp tested.2
    exact ⟨⟨before, a, _, first, supplied, last, bounds⟩, required, registered, gaps,
      fun _ sizes row h => ⟨gaps row h, sizes row h⟩⟩

/-- The row-only reader has the same ordered observation and provider call. -/
public theorem read_some {clock : IO Nat} {provider : Provider} {start deadline : Nat}
    {s t : Token} (ok : read clock provider q start deadline s = .ok (some r) t) :
    ∃ before after a b, clock s = .ok before a ∧ provider q deadline a = .ok (some r.val) b ∧
      clock b = .ok after t ∧ start ≤ before ∧ before ≤ after ∧ after < deadline := by
  unfold read at ok
  obtain ⟨result, u, timed, returned⟩ := bind_ok.mp ok
  cases result with
  | none => rw [pure_apply] at returned; cases returned
  | some p =>
    obtain ⟨rows, finish⟩ := p
    rw [pure_apply] at returned
    cases returned
    obtain ⟨before, seen⟩ := readTimed_some timed
    exact ⟨before, finish, seen⟩

/-- The bounded reference uses the exact hard capture which issued the
read. With a single inventory explaining every returned row, the winner
passes the unchanged hard proposal check and reports the least joint cost
for this ordered work. The caller still controls ties and admission. -/
public theorem minimum_checked {answer : Minimum} {budget : Nat}
    (made : request? config policy offers inc invocation cut = some q)
    (h : Agrees r i)
    (ok : minimum offers.snapshot (inc.selected.toList.map Selection.requestId)
      (observation offers r) budget = .ok answer) :
    q.scope.snapshot = offers.snapshot ∧
    (PhaseAdvice.checkProposal offers.snapshot inc answer.plan).map Subtype.val = some answer.plan ∧
    answer.bytes = i.cost (destination offers) answer.plan ∧
    ∀ p, Eligible offers.snapshot (inc.selected.toList.map Selection.requestId) p →
      answer.bytes ≤ i.cost (destination offers) p := by
  obtain ⟨_, _, _, _, win, bytes, least⟩ := minimum_ok ok
  refine ⟨congrArg Scope.snapshot (captured made r).1, ?_, bytes.trans (cost h (least _ win).1), ?_⟩
  · have eq : answer.plan.selected.map Selection.requestId = inc.selected.map Selection.requestId := by
      apply Array.toList_inj.mp
      simpa only [Array.toList_map] using win.1
    rw [PhaseAdvice.checkProposal_eq, ite_eq_left ⟨eq, win.2⟩]
  · intro p hp
    rw [← cost h (least p hp).1]
    exact (least p hp).2

end Hydra.Controller.Planning.WorkerLocality.Roster
