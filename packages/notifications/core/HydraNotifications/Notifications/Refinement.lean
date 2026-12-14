module

public import HydraNotifications.Notifications
public import HydraNotifications.Notifications.KeyedUpdate
import all HydraNotifications.Notifications
import Mathlib.Data.List.Nodup

/-! Order independence of the journal effect of verified notification receipts. -/

namespace Hydra.Controller.Notifications

variable {Id Destination Payload Receipt : Type}
variable [DecidableEq Id] [DecidableEq Destination] [DecidableEq Payload] [DecidableEq Receipt]

/-- Submit each occurrence's independently verified receipt to the model
journal. Absence represents a row supplying no receipt for acceptance. -/
public def acceptVerified
    (receiptFor : Occurrence Id Destination Payload → Option Receipt)
    (state : State Id Destination Payload Receipt) (occurrence : Occurrence Id Destination Payload) :
    State Id Destination Payload Receipt :=
  match receiptFor occurrence with
  | none => state
  | some receipt => (state.acknowledge occurrence receipt).2

private theorem acceptVerified_local
    (receiptFor : Occurrence Id Destination Payload → Option Receipt)
    (state : State Id Destination Payload Receipt) (occurrence : Occurrence Id Destination Payload) :
    acceptVerified receiptFor state occurrence = Function.update state occurrence.id
      (acceptVerified receiptFor (fun _ => state occurrence.id) occurrence occurrence.id) := by
  cases returned : receiptFor occurrence with
  | none => simp [acceptVerified, returned, Function.update_eq_self]
  | some _ =>
    cases found : state occurrence.id with
    | none => simp [acceptVerified, returned, State.acknowledge, found]
    | some entry =>
      by_cases sameBinding : entry.binding = occurrence.binding
      · cases prior : entry.receipt <;>
          simp [acceptVerified, returned, State.acknowledge, found, sameBinding, prior]
      · simp [acceptVerified, returned, State.acknowledge, found, sameBinding]

/-- With one row per identity and a fixed receipt observation per row,
permuting the authoritative inventory preserves the exact final journal.
The caller establishes receipt validity and the inventory's accuracy. -/
public theorem verified_batch_perm
    (receiptFor : Occurrence Id Destination Payload → Option Receipt)
    (initial : State Id Destination Payload Receipt)
    {inventory reordered : List (Occurrence Id Destination Payload)}
    (unique : (inventory.map Occurrence.id).Nodup) (order : inventory.Perm reordered) :
    inventory.foldl (acceptVerified receiptFor) initial =
      reordered.foldl (acceptVerified receiptFor) initial :=
  KeyedUpdate.foldl_eq_of_permutation Occurrence.id
    (fun occurrence entry => acceptVerified receiptFor (fun _ => entry) occurrence occurrence.id)
    (acceptVerified receiptFor) initial order
    (fun _ firstMember _ secondMember => List.inj_on_of_nodup_map unique firstMember secondMember)
    (acceptVerified_local receiptFor)

/-- With fixed receipts per row, arbitrary wake-up hints leave the same
exact journal after one complete sweep of an inventory without repeated keys. -/
public theorem hint_order_preserves_journal [BEq Id]
    (receiptFor : Occurrence Id Destination Payload → Option Receipt)
    (initial : State Id Destination Payload Receipt)
    (inventory : List (Occurrence Id Destination Payload)) (unique : (inventory.map Occurrence.id).Nodup)
    (hints : List Id) :
    (prioritize hints inventory).foldl (acceptVerified receiptFor) initial =
      inventory.foldl (acceptVerified receiptFor) initial :=
  (verified_batch_perm receiptFor initial unique (prioritize_perm hints inventory).symm).symm

/-- Permuting proposals of different receipts for the same occurrence can
change its retained evidence. Both executions retain the first receipt. -/
public theorem conflicting_receipts_are_order_sensitive :
    let occurrence : Occurrence Unit Unit Unit := ⟨(), (), ()⟩
    let pending : State Unit Unit Unit Bool := fun _ => some ⟨occurrence.binding, none⟩
    let first := (pending.acknowledge occurrence false).2
    let second := (pending.acknowledge occurrence true).2
    (first.acknowledge occurrence true).2 () = some ⟨occurrence.binding, some false⟩ ∧
      (second.acknowledge occurrence false).2 () = some ⟨occurrence.binding, some true⟩ := by
  exact ⟨rfl, rfl⟩

end Hydra.Controller.Notifications
