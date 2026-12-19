module

public import HydraQueueLaws.Registry.ReportMaterialization.History
import all HydraQueueLaws.Registry.ReportMaterialization.Runtime
import all HydraQueueLaws.Registry.ReportMaterialization.History
import all HydraQueueLaws.Registry.ReportMaterialization.Interrupted
import all HydraRegistryLaws.Protocol.ReportMaterialization
import all HydraRegistryLaws.Execution.RealizationRegistration

/-! Check full realization inventories in increasing request order, as
returned by the SQL registries. The generic registry interface does not
promise this ordering. These are reference checks for finite observations.
Functional binding lookups can make reconstruction quadratic.

Agreement at observed boundaries gives a possible reference history.
It cannot rule out an intervening rollback followed by identical writes. -/

namespace Hydra.Controller.ReportMaterialization.Inventory

open Hydra.Completion (Key)
open Hydra.Controller.RealizationHandoff (Registry)
open Hydra.Evaluator.Journal (Attempt)
open Hydra.Protocol.ReportMaterialization (recorded)
open Hydra.Realization.Registration (Intent State)
open Hydra.Controller.ReportMaterialization.Runtime

variable {Selection Evidence : Type} [DecidableEq Selection] [DecidableEq Evidence]
local notation "Item" => Intent Attempt (List String) Selection Evidence
local notation "Model" => Hydra.Realization.Registration.State Attempt (List String) Selection Evidence
local notation "Row" => (Item × Key)
local notation "Token" => ST.Internal.Void IO.RealWorld

private def insertRow (upper : Nat) (state : Model) (row : Row) : Option Model :=
  if (state.bindings row.1.origin).isSome then none
  else
    let (answer, next) := state.ensure upper row.1
    if answer = .registered row.2 then some next else none

/-- Reconstruct a registry from a complete inventory. Both bounds are
inclusive. Widen before incrementing the last request identifier. Reject
even identical repetitions of an origin, since inventory rows represent
bindings rather than individual calls. -/
public def check (first last : UInt64) (rows : Array Row) : Option Model :=
  if first ≤ last then
    rows.toList.foldlM (insertRow (last.toNat + 1)) (.empty first.toNat)
  else none

/-- Both snapshots reconstruct under the same bounds and every earlier
row remains exactly at its old position. -/
public def continues (first last : UInt64) (before after : Array Row) : Bool :=
  (check first last before).isSome && (check first last after).isSome &&
    decide (before.toList <+: after.toList)

private theorem inserted {upper : Nat} {state next : Model} {row : Row}
    (ok : insertRow upper state row = some next) :
    state.ensure upper row.1 = (.registered row.2, next) ∧
    next.next = state.next + 1 ∧ next.next ≤ upper ∧
    state.bindings row.1.origin = none ∧
    ∀ item key, recorded next item key ↔ recorded state item key ∨ (item, key) = row := by
  obtain ⟨chosen, assigned⟩ := row
  cases h : state.bindings chosen.origin with
  | some b => simp [insertRow, h] at ok
  | none =>
    by_cases room : state.next < upper ∧ state.next < UInt64.size
    · have allocate := state.ensure_fresh upper chosen h room
      simp [insertRow, h, allocate] at ok
      obtain ⟨rfl, rfl⟩ := ok
      refine ⟨allocate, rfl, room.1, rfl, ?_⟩
      intro item key
      obtain ⟨origin, ordinal, evidence⟩ := item
      obtain ⟨selected, cited, proof⟩ := chosen
      dsimp only at h
      by_cases e : origin = selected
      · subst origin
        simp [recorded, h, and_assoc, eq_comm]
      · simp [recorded, e]
    · simp [insertRow, h, state.ensure_exhausted upper chosen h room] at ok

private theorem reconstruction (upper first : Nat) (rows : List Row) (final : Model) (range : first ≤ upper)
    (ok : rows.foldlM (insertRow upper) (.empty first) = some final) :
    final.Valid ∧ final.next = first + rows.length ∧ final.next ≤ upper ∧
      rows.Pairwise (fun a b => a.1.origin ≠ b.1.origin) ∧
      ∀ item key, recorded final item key ↔ (item, key) ∈ rows := by
  induction rows using List.reverseRecOn generalizing final with
  | nil =>
    cases ok
    exact ⟨Hydra.Realization.Registration.State.valid_empty _, rfl, range, .nil, by simp [recorded, Hydra.Realization.Registration.State.empty]⟩
  | append_singleton prior last ih =>
    rw [List.foldlM_append] at ok
    cases h : prior.foldlM (insertRow upper) (.empty first) with
    | none => rw [h] at ok; contradiction
    | some state =>
      rw [h] at ok
      have step : insertRow upper state last = some final := by simpa using ok
      obtain ⟨commit, count, bound, fresh, exactRow⟩ := inserted step
      obtain ⟨valid, size, _, unique, earlier⟩ := ih state h
      have valid' := state.ensure_preserves_valid upper last.1 valid
      rw [commit] at valid'
      refine ⟨valid', by simp [count, size, Nat.add_assoc], bound, ?_, ?_⟩
      · refine List.pairwise_append.mpr ⟨unique, by simp, ?_⟩
        rintro ⟨i, k⟩ h b hb eq
        obtain rfl := List.mem_singleton.mp hb
        have known := (earlier i k).mpr h
        unfold recorded at known
        change i.origin = b.1.origin at eq
        rw [eq, fresh] at known
        contradiction
      intro item key
      simp [exactRow, earlier]

variable {first last : UInt64}
    {rows before after : Array (Intent Attempt (List String) Selection Evidence × Key)}
    {state final : Hydra.Realization.Registration.State Attempt (List String) Selection Evidence}

/-- The reconstructed model has unique keys, no repeated origin in the
input and a bounded allocation cursor equal to the first ID plus the row count. -/
public theorem check_valid (ok : check first last rows = some state) :
    first ≤ last ∧ state.Valid ∧ state.next = first.toNat + rows.size ∧
      state.next ≤ last.toNat + 1 ∧ rows.toList.Pairwise (fun a b => a.1.origin ≠ b.1.origin) := by
  unfold check at ok
  split at ok
  · rename_i h
    obtain ⟨valid, count, bound, unique, _⟩ := reconstruction _ _ _ _ (Nat.le_succ_of_le (UInt64.le_iff_toNat_le.mp h)) ok
    exact ⟨h, valid, by simpa using count, bound, unique⟩
  · contradiction

/-- The keys and immutable citations in the model are exactly the rows
of this inventory, including ordinal and evidence. -/
public theorem check_exact (ok : check first last rows = some state) (item : Item) (key : Key) :
    recorded state item key ↔ (item, key) ∈ rows := by
  unfold check at ok
  split at ok
  · rename_i h
    obtain ⟨_, _, _, _, exactRows⟩ := reconstruction _ _ _ _ (Nat.le_succ_of_le (UInt64.le_iff_toNat_le.mp h)) ok
    simpa using exactRows item key
  · contradiction

private theorem extension {upper : Nat} (tail : List Row)
    (ok : tail.foldlM (insertRow upper) state = some final) :
    history state (tail.map fun r => (upper, r.1)) = final := by
  induction tail generalizing state with
  | nil => cases ok; rfl
  | cons row tail ih =>
    rw [List.foldlM_cons] at ok
    cases h : insertRow upper state row with
    | none => rw [h] at ok; contradiction
    | some next =>
      rw [h] at ok
      change history (state.ensure upper row.1).2 (tail.map fun r => (upper, r.1)) = _
      rw [(inserted h).1]
      exact ih ok

/-- A successful comparison explains the later observation by replaying
just its new rows from the earlier model at the configured bound. -/
public theorem continues_history (ok : continues first last before after = true) :
    ∃ initial next tail,
      check first last before = some initial ∧ check first last after = some next ∧
      before.toList ++ tail = after.toList ∧
      history initial (tail.map fun r => (last.toNat + 1, r.1)) = next := by
  simp only [continues, Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨initial, old⟩, ⟨next, new⟩⟩, tail, split⟩ := ok
  refine ⟨initial, next, tail, old, new, split, ?_⟩
  have range := (check_valid old).1
  rw [check, ite_eq_left range] at old new
  rw [← split, List.foldlM_append, old] at new
  exact extension tail new

/-- A reference explanation of the observed update can include the exact
item and key as a final replay. Its physical writer is unknown. -/
public theorem explains_receipt (ok : continues first last before after = true)
    (item : Item) (key : Key) (present : (item, key) ∈ after) :
    ∃ initial next prior,
      check first last before = some initial ∧ check first last after = some next ∧
      (history initial prior).ensure (last.toNat + 1) item = (.registered key, next) := by
  obtain ⟨initial, next, tail, old, new, _, h⟩ := continues_history ok
  refine ⟨initial, next, tail.map (fun r => (last.toNat + 1, r.1)), old, new, ?_⟩
  rw [h]
  exact next.ensure_replay _ _ _ ((check_exact new item key).mpr present)

local notation "Provider" => Registry Attempt (List String) Selection Evidence

/-- Read a new inventory and check its prefix and receipt against the
supplied observations. IO exceptions propagate. This diagnostic read does
not reserve a key or guarantee that a later read sees the same rows. -/
public def confirm (registry : Provider) (first last : UInt64) (before : Array Row)
    (item : Item) (key : Key) : IO (Option (Array Row)) := do
  let after ← registry.observe
  if continues first last before after && after.any (fun row => decide (row = (item, key))) then
    return some after
  return none

/-- A normal confirmation used this exact provider observation, and the
two inventories admit a history ending with the indicated receipt. -/
public theorem confirm_result {registry : Provider} {item : Item} {key : Key} {s t : Token}
    (ok : confirm registry first last before item key s = .ok (some after) t) :
    registry.observe s = .ok after t ∧ continues first last before after = true ∧
      (item, key) ∈ after ∧
      ∃ initial next prior, check first last before = some initial ∧
        check first last after = some next ∧
        (history initial prior).ensure (last.toNat + 1) item = (.registered key, next) := by
  unfold confirm at ok
  obtain ⟨observed, u, read, done⟩ := bind_returns ok
  split at done
  · rename_i h
    obtain ⟨eq, rfl⟩ := pure_returns done
    cases eq
    obtain ⟨extended, present⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨i, hi, eq⟩ := Array.any_eq_true.mp present
    have member : (item, key) ∈ after := of_decide_eq_true eq ▸ Array.getElem_mem hi
    exact ⟨read, extended, member, explains_receipt extended _ _ member⟩
  · cases (pure_returns done).1

/-- A view reconstructed from a supplied observation at an IO boundary.
The relation `samples` associates boundary tokens with inventory rows.
Its justification belongs to the observer, which must supply complete
ordered snapshots at the relevant boundaries. -/
public def Observed (first last : UInt64) (samples : Token → Array Row → Prop)
    (u : Token) (state : Model) : Prop :=
  ∃ rows, samples u rows ∧ check first last rows = some state

/-- The runtime's positive callback law follows when each observed
exchange passes the prefix and receipt checks. The observer must supply
evidence at each exchange, including repeated registrations. -/
public theorem reflects_of_observations (first last : UInt64) (samples : Token → Array Row → Prop)
    (registry : Provider) (callback : Item → Key → IO Unit)
    (observations : ∀ u v w before item key, samples u before →
      registry.ensure item u = .ok (.registered key) v → callback item key v = .ok () w →
      ∃ after, samples w after ∧ continues first last before after = true ∧ (item, key) ∈ after) :
    Reflects (Observed first last samples) registry callback := by
  apply reflects_of_history
  rintro u v w state item key ⟨prior, sample, checked⟩ reply returned
  obtain ⟨now, seen, extension, present⟩ := observations u v w prior item key sample reply returned
  obtain ⟨initial, next, calls, old, new, linear⟩ := explains_receipt extension item key present
  rw [old] at checked
  cases checked
  exact ⟨calls, last.toNat + 1, next, [], linear, now, seen, new⟩

end Hydra.Controller.ReportMaterialization.Inventory
