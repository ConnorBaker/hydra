module

public import HydraNotifications.Notifications.Runtime
public import HydraNotificationsLaws.Notifications
import all HydraNotifications.Notifications
import HydraFoundationProof.WP
import Mathlib.Data.List.Nodup
public import HydraNotificationsLaws.Notifications.Runtime

/-!
# What a client can see after one notification sweep

A hint list partitions the inventory into two stable groups. Hinting a
prefix and the second of two adjacent rows exchanges just those two rows.
Consequently, immunity to every such change at every allowed order gives
invariance under arbitrary permutations of the inventory.

This concerns one returned list. The journal, timing, number of sweeps,
receiver effects and progress each need independent evidence.
-/

namespace Hydra.Controller.Notifications.Runtime

variable {Id Destination Payload View : Type} [BEq Id]
local notation "Row" => Occurrence Id Destination Payload

section Order
variable [LawfulBEq Id]

private theorem priority_swap (pre tail : List Row) (x y : Row)
    (unique : ((pre ++ y :: x :: tail).map Occurrence.id).Nodup) :
    prioritize (x.id :: pre.map Occurrence.id) (pre ++ y :: x :: tail) = pre ++ x :: y :: tail := by
  rw [List.map_append, List.nodup_append] at unique
  obtain ⟨_, rest, separated⟩ := unique
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at rest
  let hinted := fun r : Row => (x.id :: pre.map Occurrence.id).contains r.id
  have before (r : Row) (member : r ∈ pre) : hinted r = true :=
    List.contains_iff_mem.mpr (.tail _ (List.mem_map_of_mem member))
  have after (r : Row) (member : r ∈ tail) : hinted r = false := by
    have inTail : r.id ∈ tail.map Occurrence.id := List.mem_map_of_mem member
    have notBefore : r.id ∉ pre.map Occurrence.id := fun h =>
      separated _ h _ (by simp [inTail]) rfl
    have ne : r.id ≠ x.id := fun h => rest.2.1 (h ▸ inTail)
    simp [hinted, ne, notBefore]
  have noY : y.id ∉ pre.map Occurrence.id := fun h => separated _ h _ (by simp) rfl
  have yFalse : hinted y = false := by simp [hinted, rest.1.1, noY]
  have xTrue : hinted x = true := by simp [hinted]
  change (pre ++ y :: x :: tail).filter hinted ++
      (pre ++ y :: x :: tail).filter (fun r => !hinted r) = _
  have allPre : pre.filter hinted = pre := List.filter_eq_self.mpr before
  have noPre : pre.filter (fun r => !hinted r) = [] := List.filter_eq_nil_iff.mpr
    (fun r h => by simp [before r h])
  have noTail : tail.filter hinted = [] := List.filter_eq_nil_iff.mpr
    (fun r h => by simp [after r h])
  have allTail : tail.filter (fun r => !hinted r) = tail := List.filter_eq_self.mpr
    (fun r h => by simp [after r h])
  simp [List.filter_append, allPre, noPre, noTail, allTail, yFalse, xTrue]

private theorem invariant_after_prefix (view : List Row → View) (inventory : List Row)
    (unique : (inventory.map Occurrence.id).Nodup)
    (stable : ∀ rows, inventory.Perm rows → ∀ hints, view (prioritize hints rows) = view rows)
    {a b : List Row} (order : a.Perm b) (pre : List Row) (scope : inventory.Perm (pre ++ a)) :
    view (pre ++ a) = view (pre ++ b) := by
  induction order generalizing pre with
  | nil => rfl
  | cons x _ ih => simpa using ih (pre ++ [x]) (by simpa using scope)
  | swap x y tail =>
    have nodup := (scope.map Occurrence.id).nodup_iff.mp unique
    rw [← priority_swap pre tail x y nodup, stable _ scope]
  | trans h _ ih₁ ih₂ =>
    exact (ih₁ pre scope).trans (ih₂ pre (scope.trans (h.append_left pre)))

/-- For unique keys, invariance under hints at *every* ordering of the
same rows is equivalent to invariance under reordering. A single partition
of one fixed input need not realize every permutation. -/
public theorem hint_invariant_iff (view : List Row → View) (inventory : List Row)
    (unique : (inventory.map Occurrence.id).Nodup) :
    (∀ rows, inventory.Perm rows → ∀ hints, view (prioritize hints rows) = view rows) ↔
    (∀ rows, inventory.Perm rows → view rows = view inventory) := by
  constructor
  · intro rowsStable rows order
    simpa using (invariant_after_prefix view inventory unique rowsStable order [] (by simp)).symm
  · intro invariant rows order hints
    exact (invariant _ (order.trans (prioritize_perm hints rows).symm)).trans (invariant rows order).symm

end Order

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Result" => Except IO.Error AttemptResult
variable {Receipt Report : Type} [DecidableEq Destination] [DecidableEq Payload]
  {store : Store Id Destination Payload Receipt} {receiver : Receiver Id Destination Payload Receipt}
  {s t u : Token} {rows : List (Occurrence Id Destination Payload)} {results : List (Id × Result)}

omit [BEq Id] in
private theorem Walk.reports (walk : Walk store receiver s rows results t)
    (publish : Id × Result → Report) (report : Row → Report)
    (fixed : ∀ row ∈ rows, ∀ result, (row.id, result) ∈ results → publish (row.id, result) = report row) :
    results.map publish = rows.map report := by
  induction walk with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.map_cons, List.map_cons, fixed _ (.head _) _ (.head _)]
    exact congrArg (_ :: ·) (ih fun row mem result found => fixed row (.tail _ mem) result (.tail _ found))

/-- A returned sweep has the reference client observation when it reads
the same scoped inventory in any order, each reported result projects to
the fixed report for that occurrence, and priority changes preserve the
client view. Two sweeps may use different stores, routes and hints if they
meet these premises for the same reference inventory, reports and client.
The projection can include errors. Receipt agreement alone does not fix it. -/
public theorem returned_observation [LawfulBEq Id] (inventory : List Row) (hints : List Id)
    (unique : (inventory.map Occurrence.id).Nodup)
    (order : inventory.Perm rows)
    (read : store.pending s = .ok rows u)
    (run : reconcile store receiver hints s = ⟨.ok results, t⟩)
    (publish : Id × Result → Report) (report : Row → Report)
    (fixed : ∀ row ∈ rows, ∀ result, (row.id, result) ∈ results → publish (row.id, result) = report row)
    (client : List Report → View)
    (stable : ∀ batch, inventory.Perm batch → ∀ priority,
      client ((prioritize priority batch).map report) = client (batch.map report)) :
    client (results.map publish) = client (inventory.map report) := by
  have trace := reconcile_trace store receiver hints s
  rw [read] at trace
  obtain ⟨out, v, eq, walk⟩ := trace
  cases eq.symm.trans run
  have perm := prioritize_perm hints rows
  rw [walk.reports publish report (fun row mem => fixed row (perm.mem_iff.mp mem))]
  exact (hint_invariant_iff (fun batch => client (batch.map report)) inventory unique).mp
    stable _ (order.trans perm.symm)

/-- Even with identical pending bindings, no accepted receipts and the same
report at each key, a client reading the first key can distinguish a lost
wake-up from a repeated wake-up for the second key. -/
public theorem ordered_results_distinguish :
    ∃ (sender : Store Bool Unit Unit Unit) (receiver : Receiver Bool Unit Unit Unit), ∀ s : Token,
      sender.pending s = .ok [⟨false, (), ()⟩, ⟨true, (), ()⟩] s ∧
      (∀ i, sender.lookup i s = .ok (some ⟨⟨(), ()⟩, none⟩) s) ∧
      reconcile sender receiver [] s = ⟨.ok [(false, .ok .noReceipt), (true, .ok .noReceipt)], s⟩ ∧
      reconcile sender receiver [true, true] s = ⟨.ok [(true, .ok .noReceipt), (false, .ok .noReceipt)], s⟩ := by
  let row0 : Occurrence Bool Unit Unit := ⟨false, (), ()⟩
  let row1 : Occurrence Bool Unit Unit := ⟨true, (), ()⟩
  let sender : Store Bool Unit Unit Unit :=
    ⟨fun _ => pure .replayed, fun _ _ => throw (IO.userError "unavailable"),
      fun _ => pure (some ⟨⟨(), ()⟩, none⟩), pure [row0, row1]⟩
  let receiver : Receiver Bool Unit Unit Unit := ⟨fun _ => pure none, fun _ _ => pure false⟩
  refine ⟨sender, receiver, fun s => ?_⟩
  open Hydra.WP Std.WP in
  have hpend : sender.pending s = .ok [row0, row1] s := by
    set_option experimental.vcgen true in exact Triple.ok_of (by vcgen)
  open Hydra.WP Std.WP in
  have hlook (i : Bool) : sender.lookup i s = .ok (some ⟨⟨(), ()⟩, none⟩) s := by
    set_option experimental.vcgen true in exact Triple.ok_of (by vcgen)
  open Hydra.WP Std.WP in
  have hatt (r : Occurrence Bool Unit Unit) :
      (attempt sender receiver r).toBaseIO s = ⟨.ok .noReceipt, s⟩ := by
    rw [EIO.toBaseIO_eq_ok]
    set_option experimental.vcgen true in
    apply Triple.ok_of
    unfold attempt receiver
    vcgen <;> simp_all
  refine ⟨hpend, hlook, ?_, ?_⟩
  · have hwalk := Runtime.reconcile_trace sender receiver [] s
    rw [hpend] at hwalk
    obtain ⟨results, t, hrec, walk⟩ := hwalk
    cases walk with
    | cons first rest =>
      rw [hatt] at first
      cases first
      cases rest with
      | cons second tail =>
        rw [hatt] at second
        cases second
        cases tail
        exact hrec
  · have hwalk := Runtime.reconcile_trace sender receiver [true, true] s
    have hprio : prioritize [true, true] [row0, row1] = [row1, row0] := rfl
    rw [hpend] at hwalk
    dsimp only at hwalk
    rw [hprio] at hwalk
    obtain ⟨results, t, hrec, walk⟩ := hwalk
    cases walk with
    | cons first rest =>
      rw [hatt] at first
      cases first
      cases rest with
      | cons second tail =>
        rw [hatt] at second
        cases second
        cases tail
        exact hrec

end Hydra.Controller.Notifications.Runtime
