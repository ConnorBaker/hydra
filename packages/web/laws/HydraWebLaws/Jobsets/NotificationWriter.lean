module

public import HydraWebLaws.Jobsets.NotificationService
import all HydraWeb.Jobsets.Notifications
import all HydraNotifications.Notifications.Runtime
import all HydraNotifications.Notifications
import all HydraNotifications.Notifications.Subscribers
import all HydraNotifications.Notifications.BuildDecisions
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! Receipts written by gateway build-decision senders. Publication can
introduce a pending binding. Acknowledgement uses the occurrence itself
as evidence even if its reply is lost. -/

namespace Hydra.Web.Jobsets.BuildNotifications.Subscription

open Filter Hydra.Controller.Notifications
open BuildDecisions

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "History" => State (Event × Subscriber) Subscriber Payload Row

namespace Writer

/-- A positive gateway verification requires evidence equal to the entire
occurrence, irrespective of the consumer’s own processing receipt. -/
public theorem exact_receipt {history : String} {sub : Subscriber} {inbox : Ledger}
    {row evidence : Row} {s t : Token}
    (verified : (BuildDecisions.receiver history sub inbox).verify row evidence s = .ok true t) :
    evidence = row := by
  simp only [BuildDecisions.receiver, Subscribers.receiver] at verified
  split at verified
  · split at verified
    · obtain ⟨_, _, same, _⟩ := Inbox.verified_iff.mp verified
      exact same.symm
    · cases verified
  · cases verified

private theorem bind_congr {α β : Type} {op : IO α} {f g : α → IO β}
    (agree : ∀ a s t, op s = .ok a t → f a = g a) :
    (op >>= f) = (op >>= g) := by
  funext s
  erw [Hydra.EST.bind_apply op f s, Hydra.EST.bind_apply op g s]
  cases run : op s with
  | error => rfl
  | ok a t => exact congrFun (agree a s t run) t

private def restrict (sender : Ledger) : Ledger :=
  {sender with acknowledge := fun row _ => sender.acknowledge row row}

private theorem attempt_eq (sender inbox : Ledger) (history : String) (sub : Subscriber) (row : Row) :
    attempt sender (BuildDecisions.receiver history sub inbox) row =
      attempt (restrict sender) (BuildDecisions.receiver history sub inbox) row := by
  unfold attempt restrict
  apply bind_congr
  rintro (_ | entry) _ _ _
  · rfl
  dsimp only
  split
  · rfl
  split
  · rfl
  apply bind_congr
  rintro (_ | evidence) _ _ _
  · rfl
  apply bind_congr
  rintro (_ | _) _ _ verified
  · rfl
  rw [exact_receipt verified]

private theorem reconcile_eq (sender inbox : Ledger) (history : String) (sub : Subscriber) :
    reconcile sender (BuildDecisions.receiver history sub inbox) [] =
      reconcile (restrict sender) (BuildDecisions.receiver history sub inbox) [] := by
  have eq := funext (attempt_eq sender inbox history sub)
  unfold reconcile
  rw [eq]
  rfl

open BuildDecisions.V1 (outboxScope)

/-- The gateway sweep is unchanged if every acknowledgement is forced
to submit the whole occurrence as evidence. This equality of IO actions
also covers per-row errors and failures before any acknowledgement. -/
public theorem sweep (route : Subscription) (journal : JournalAccess) (history : String) :
    route.sweep journal history = (do
      let sender ← journal.resume journal.pin.identity
      let handler ← route.receiver history
      let ledger := sender (outboxScope history route.subscriber)
      let exactSender := {ledger with acknowledge := fun row _ => ledger.acknowledge row row}
      IO.ofExcept (← reconcile exactSender handler [])) := by
  unfold Subscription.sweep JournalAccess.reopen
  apply bind_congr
  intro sender _ _ _
  apply bind_congr
  intro handler _ _ opened
  obtain ⟨inbox, _, rfl⟩ := Subscription.opened.mp opened
  rw [reconcile_eq]
  rfl

/-- A sender publication or submission after a successful verification.
Verification constrains the evidence supplied by the submitter.
A lost reply permits a committed step or no change. -/
public inductive Step : History → History → Prop where
  /-- A scan may publish any binding, including a retry or conflict. -/
  | publish (state : History) (row : Row) : Step state (state.record row).2
  /-- A gateway may submit after its guarded verification succeeds. -/
  | submit (state : History) (row evidence : Row)
      {history : String} {sub : Subscriber} {inbox : Ledger} {s t : Token}
      (verified : (BuildDecisions.receiver history sub inbox).verify row evidence s = .ok true t) :
      Step state (state.acknowledge row evidence).2

/-- An existing receipt must match the entire occurrence, including its binding. -/
public def Canonical (state : History) (row : Row) : Prop :=
  ∀ evidence, state row.id = some ⟨row.binding, some evidence⟩ → evidence = row

variable {initial later : History} {row : Row}

/-- Empty senders have no prior receipts to validate. -/
public theorem empty (row : Row) : Canonical (fun _ => none) row := by
  intro _ impossible
  cases impossible

private theorem acknowledge_exact {state : History} {other : Row}
    (known : Canonical state row) : Canonical (state.acknowledge other other).2 row := by
  intro evidence hit
  unfold State.acknowledge at hit
  split at hit
  · exact known evidence hit
  split at hit
  · exact known evidence hit
  next same =>
    split at hit
    · by_cases key : row.id = other.id
      · simp [key] at hit
        obtain ⟨binding, rfl⟩ := hit
        have eq := (of_not_not same).symm.trans binding
        cases row
        cases other
        simp_all
      · exact known evidence (by simpa [Function.update_of_ne key] using hit)
    · exact known evidence hit

/-- For each key, any finite interleaving preserves a clean prior state.
No assumptions about receipts at other keys are needed. -/
public theorem preserved (known : Canonical initial row)
    (steps : Relation.ReflTransGen Step initial later) : Canonical later row := by
  induction steps with
  | refl => exact known
  | tail _ step ih =>
    cases step with
    | publish other =>
      intro evidence hit
      unfold State.record at hit
      split at hit
      · by_cases key : row.id = other.id
        · simp [key] at hit
        · exact ih evidence (by simpa [Function.update_of_ne key] using hit)
      · exact ih evidence hit
    | submit other evidence verified =>
      rw [exact_receipt verified]
      exact acknowledge_exact ih

private theorem updates (steps : Relation.ReflTransGen Step initial later) :
    Relation.ReflTransGen Runtime.Update initial later := by
  refine Relation.ReflTransGen.mono ?_ initial later steps
  intro before after step
  cases step with
  | publish other => exact .record before other
  | submit other evidence _ => exact .acknowledge before other evidence

private theorem pending (owed : initial row.id = some ⟨row.binding, none⟩) :
    Canonical initial row := by
  intro evidence hit
  simp [owed] at hit

/-- A pending cut and adjacent sender histories with only gateway writes
suffice for the receipt and continuity premises of recurring service.
Receipt admissibility elsewhere in the sender is irrelevant. -/
public theorem recurring (runs : Nat → Visit row)
    (target : row.binding.destination = row.id.2)
    (writers : ∀ i, Relation.ReflTransGen Step (runs i).state (runs (i+1)).state)
    (sound : ∀ i, (runs i).Corresponds (runs (i+1)).state)
    (opportunities : ∃ᶠ i in atTop, (runs i).Contact ∧ (runs i).Responsive)
    (start : Nat) (owed : (runs start).state row.id = some ⟨row.binding, none⟩) :
    ∀ᶠ i in atTop, (runs i).Settled := by
  have path (i j : Nat) (le : i ≤ j) :
      Relation.ReflTransGen Step (runs i).state (runs j).state := by
    induction le with
    | refl => exact .refl
    | step _ ih => exact ih.trans (writers _)
  refine Visit.recurring runs target (fun i j le => updates (path i j le)) sound ?_
    opportunities start owed
  intro i evidence hit
  rcases le_total start i with after | before
  · exact preserved (pending owed) (path start i after) evidence hit
  · have prior := Runtime.retained (updates (path i start before)) hit
    simp [owed] at prior

/-- A generic writer can fill a pending slot with any different receipt.
The gateway cannot produce that history. Even after arbitrary further
generic writes an exact retry conflicts and the key stays out of pending. -/
public theorem wrong_first {wrong : Row}
    (owed : initial row.id = some ⟨row.binding, none⟩)
    (different : wrong ≠ row)
    (steps : Relation.ReflTransGen Runtime.Update (initial.acknowledge row wrong).2 later) :
    (initial.acknowledge row wrong).1 = .recorded ∧
    later row.id = some ⟨row.binding, some wrong⟩ ∧
    later.acknowledge row row = (.conflict, later) ∧
    row ∉ later.journal.pending ∧ ¬ Relation.ReflTransGen Step initial later := by
  have recorded : (initial.acknowledge row wrong).2 row.id = some ⟨row.binding, some wrong⟩ := by
    simp [State.acknowledge, owed]
  have kept := Runtime.retained steps recorded
  refine ⟨by simp [State.acknowledge, owed], kept, later.acknowledge_conflict row kept different,
    ?_, fun writers => different (preserved (pending owed) writers wrong kept)⟩
  simp [State.mem_pending_iff, kept]

end Writer
end Hydra.Web.Jobsets.BuildNotifications.Subscription
