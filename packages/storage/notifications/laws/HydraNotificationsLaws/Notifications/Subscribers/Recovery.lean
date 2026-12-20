module

public import HydraNotifications.Notifications.Subscribers
public import HydraNotificationsLaws.Notifications
public import HydraNotificationsLaws.Notifications.Subscribers
public import Mathlib.Data.Nat.Pairing
import all HydraNotifications.Notifications.Subscribers
import all HydraNotifications.Notifications.Inbox
import all HydraNotifications.Notifications
public import HydraFoundationProof.WP

/-! The subscriber can confirm admission before the sender knows whether
its own acknowledgement committed. These are separate observations. -/

namespace Hydra.Controller.Notifications.Subscribers

open Hydra.Protocol Hydra.Semantics
open Hydra.WP Std.WP

section Acknowledgement

variable {Event Subscriber Payload Evidence : Type}
variable [DecidableEq Event] [DecidableEq Subscriber] [DecidableEq Payload]
local notation "Row" => Occurrence (Event × Subscriber) Subscriber Payload

section
set_option experimental.vcgen true

/-- After an inbox confirms the occurrence, the attempt propagates exactly
the errors of the sender's acknowledgement. A confirmed deposit does not
determine whether that write committed or the recipient acted on the message. -/
public theorem acknowledgement_error_iff
    {sender : Store (Event × Subscriber) Subscriber Payload Row}
    {route : Subscriber → Store (Event × Subscriber) Subscriber Payload Evidence}
    {event : Event} {sub : Subscriber} {payload : Payload}
    {s a b c t : World} {status : WriteResult} {downstream : Option Evidence} {cause : IO.Error}
    (pending : sender.lookup (event, sub) s = .ok (some ⟨⟨sub, payload⟩, none⟩) a)
    (deposit : (route sub).record (occurrence event sub payload) a = .ok status b)
    (admitted : status = .recorded ∨ status = .replayed)
    (seen : (route sub).lookup (event, sub) b = .ok (some ⟨⟨sub, payload⟩, downstream⟩) c) :
    let row := occurrence event sub payload
    (RequestReply.caller row (Inbox.Accepts (some ⟨row.binding, downstream⟩))).MTr
      .ready [.request row, .response row] (.accepted row) ∧
    (attempt sender (receiver route) row s = .error cause t ↔
      sender.acknowledge row row c = .error cause t) := by
  let row := occurrence event sub payload
  refine ⟨RequestReply.response_trace ⟨rfl, downstream, rfl⟩, ?_⟩
  have sent : (Inbox.receiver (route sub)).deliver row a = .ok (some row) b := by
    unfold Inbox.receiver
    dsimp only
    rw [EIO.bind_of_ok _ deposit]
    apply Triple.ok_of
    rcases admitted with rfl | rfl <;> vcgen
  have checked : (Inbox.receiver (route sub)).verify row row b = .ok true c :=
    Inbox.verified_iff.mpr ⟨_, seen, rfl, downstream, rfl⟩
  change (attempt sender (receiver route) (occurrence event sub payload) s = _ ↔ _)
  rw [routed]
  change (attempt sender (Inbox.receiver (route sub)) row s = _ ↔ _)
  change sender.lookup row.id s = .ok (some ⟨row.binding, none⟩) a at pending
  unfold attempt
  simp only [EIO.bind_of_ok _ pending, ne_eq, not_true_eq_false, ite_false, Option.isSome_none,
    Bool.false_eq_true, EIO.bind_of_ok _ sent, EIO.bind_of_ok _ checked, ite_true]
  constructor
  · intro failed
    apply Triple.of_error failed
    vcgen
    subst_vars
    assumption
  · exact fun h => EIO.bind_of_error _ h

end

end Acknowledgement

/-- Even a complete sweep for every hint list can leave the same obligation
pending forever. The inbox replays a verified deposit while each sender
acknowledgement fails without committing. -/
public theorem repeated_sweeps_without_acknowledgement (cause : IO.Error) :
    let row := occurrence () () ()
    ∃ (sender : Store (Unit × Unit) Unit Unit (Occurrence (Unit × Unit) Unit Unit))
      (route : Unit → Store (Unit × Unit) Unit Unit Unit),
      ∀ (s : World) (hints : List (Unit × Unit)),
        sender.pending s = .ok [row] s ∧
        sender.lookup row.id s = .ok (some ⟨row.binding, none⟩) s ∧
        (route ()).record row s = .ok .replayed s ∧
        (route ()).lookup row.id s = .ok (some ⟨row.binding, some ()⟩) s ∧
        (receiver route).verify row row s = .ok true s ∧
        sender.acknowledge row row s = .error cause s ∧
        reconcile sender (receiver route) hints s = ⟨.ok [(row.id, .error cause)], s⟩ := by
  let row := occurrence () () ()
  let sender : Store (Unit × Unit) Unit Unit (Occurrence (Unit × Unit) Unit Unit) :=
    ⟨fun _ => pure .replayed, fun _ _ => throw cause, fun _ => pure (some ⟨row.binding, none⟩),
      pure [row]⟩
  let route : Unit → Store (Unit × Unit) Unit Unit Unit := fun _ =>
    ⟨fun _ => pure .replayed, fun _ _ => pure .replayed, fun _ => pure (some ⟨row.binding, some ()⟩),
      pure []⟩
  have order (hints : List (Unit × Unit)) : prioritize hints [row] = [row] :=
    List.perm_singleton.mp (prioritize_perm ..)
  set_option experimental.vcgen true in
  refine ⟨sender, route, fun s hints =>
    ⟨Triple.ok_of (by vcgen), Triple.ok_of (by vcgen), Triple.ok_of (by vcgen),
      Triple.ok_of (by vcgen), Triple.ok_of (by unfold receiver Inbox.receiver; dsimp only [route, row]; vcgen; simp_all [occurrence]),
      Triple.error_of (by vcgen), ?_⟩⟩
  have hatt : (attempt sender (receiver route) row).toBaseIO s = ⟨.error cause, s⟩ := by
    rw [EIO.toBaseIO_eq_error]
    set_option experimental.vcgen true in
    apply Triple.error_of
    unfold attempt receiver Inbox.receiver
    dsimp only [sender, route, row]
    vcgen
    all_goals simp [row] at *
  have hwalk := Runtime.reconcile_trace sender (receiver route) hints s
  have hpend : sender.pending s = .ok [row] s := by
    set_option experimental.vcgen true in exact Triple.ok_of (by vcgen)
  rw [hpend] at hwalk
  dsimp only at hwalk
  rw [order] at hwalk
  obtain ⟨results, t, hrec, walk⟩ := hwalk
  cases walk with
  | cons first rest =>
    rw [hatt] at first
    cases first
    cases rest
    exact hrec

section Publishers

variable {Origin Event Subscriber Payload : Type}
    [DecidableEq Event] [DecidableEq Subscriber] [DecidableEq Payload]

/-- Two publications have the same subscriber and payload. From fresh slots,
the second admission is a replay exactly when their event keys agree. -/
public theorem second_admission {Evidence : Type}
    (inbox : State (Event × Subscriber) Subscriber Payload Evidence)
    (first second : Event) (sub : Subscriber) (body : Payload)
    (left : inbox (first, sub) = none) (right : inbox (second, sub) = none) :
    ((inbox.record (occurrence first sub body).id (occurrence first sub body).binding).2.record
      (occurrence second sub body).id (occurrence second sub body).binding).1 =
      if first = second then .replayed else .recorded := by
  by_cases same : first = second
  · subst second
    simp [TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry, occurrence, left]
  · simp [TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry, occurrence,
      left, Ne.symm same, right, same]

/-- Within one logical inbox, a stable event key distinguishes all
independent publications exactly when it is injective on their identities.
An identity can include both the publishing authority and its local event. -/
public theorem independent_admissions_iff (Evidence : Type)
    (key : Origin → Event) (sub : Subscriber) (body : Payload) :
    Function.Injective key ↔
      ∀ x y, x ≠ y → ∀ inbox : State (Event × Subscriber) Subscriber Payload Evidence,
        inbox (key x, sub) = none → inbox (key y, sub) = none →
        ((inbox.record (occurrence (key x) sub body).id (occurrence (key x) sub body).binding).2.record
          (occurrence (key y) sub body).id (occurrence (key y) sub body).binding).1 = .recorded := by
  constructor
  · intro separate x y distinct inbox left right
    rw [second_admission inbox _ _ _ _ left right, ite_eq_right (separate.ne distinct)]
  · intro admit x y collision
    by_contra distinct
    have both := admit x y distinct (fun _ => none) rfl rfl
    rw [second_admission _ _ _ _ _ rfl rfl, ite_eq_left collision] at both
    contradiction

/-- Encoding a publisher and its local event into one natural number
preserves separate admissions in a shared inbox, even for identical payloads. -/
public theorem paired_admissions {Evidence : Type}
    (x y : Nat × Nat) (distinct : x ≠ y) (sub : Subscriber) (body : Payload)
    (inbox : State (Nat × Subscriber) Subscriber Payload Evidence)
    (left : inbox (Nat.pair x.1 x.2, sub) = none)
    (right : inbox (Nat.pair y.1 y.2, sub) = none) :
    ((inbox.record (occurrence (Nat.pair x.1 x.2) sub body).id
        (occurrence (Nat.pair x.1 x.2) sub body).binding).2.record
      (occurrence (Nat.pair y.1 y.2) sub body).id
      (occurrence (Nat.pair y.1 y.2) sub body).binding).1 = .recorded :=
  (independent_admissions_iff Evidence Nat.pairEquiv sub body).mp
    Nat.pairEquiv.injective x y distinct inbox left right

end Publishers

section Projection

variable {Event Subscriber Payload Evidence : Type}
variable [DecidableEq Event] [DecidableEq Subscriber] [DecidableEq Payload]
local notation "Row" => Occurrence (Event × Subscriber) Subscriber Payload
local notation "Sender" => State (Event × Subscriber) Subscriber Payload Row

/-- Project a single subscriber slot. A supplied payload applies the modeled
record operation, including replay or conflict. Its reply may be lost.
Interruption before reaching this subscriber leaves the slot unchanged. -/
public def project (before : Sender) (event : Event) (sub : Subscriber)
    (committed : Option Payload) : Sender :=
  committed.elim before fun body =>
    (before.record (occurrence event sub body).id (occurrence event sub body).binding).2

/-- A terminal decision alone does not put a missing subscriber in a sweep.
Given sound projection from the retained source, a returned complete sweep
whose inventory is taken at this cut attempts the subscriber exactly if
its record committed.
The attempted row uses the authoritative decision and its own route.
The attempt may stop at sender lookup, before contacting that inbox. -/
public theorem projection_cut
    {sender : Store (Event × Subscriber) Subscriber Payload Row}
    {route : Subscriber → Store (Event × Subscriber) Subscriber Payload Evidence}
    {before : Sender} {event : Event} {sub : Subscriber} {payload : Payload}
    {source : Event → Option Payload} {committed : Option Payload}
    {s u t : World} {hints : List (Event × Subscriber)} {inventory : List Row}
    {results : List ((Event × Subscriber) × Except IO.Error AttemptResult)}
    (terminal : source event = some payload)
    (sound : ∀ body, committed = some body → source event = some body)
    (missing : before (event, sub) = none)
    (read : sender.pending s = .ok inventory u)
    (complete : ∀ row, row ∈ inventory ↔
      (row.id, row.binding) ∈ (project before event sub committed).journal.pending)
    (unique : (inventory.map Occurrence.id).Nodup)
    (sweep : reconcile sender (receiver route) hints s = ⟨.ok results, t⟩) :
    (results.map Prod.fst).Nodup ∧
    ((event, sub) ∈ results.map Prod.fst ↔ committed.isSome) ∧
    (committed.isSome → ∃ x y result,
      (attempt sender (Inbox.receiver (route sub)) (occurrence event sub payload)).toBaseIO
        x = ⟨result, y⟩ ∧ ((event, sub), result) ∈ results) := by
  obtain ⟨once, keys, covered⟩ :=
    Runtime.complete_sweep (project before event sub committed)
      read complete unique sweep
  refine ⟨once, ?_, ?_⟩
  · rw [keys]
    cases committed <;> simp [project, TwoStageLedger.Keyed.State.record,
      TwoStageLedger.Keyed.updateEntry, occurrence, missing]
  · intro recorded
    obtain ⟨body, effect⟩ := Option.isSome_iff_exists.mp recorded
    have same := Option.some.inj (terminal.symm.trans (sound body effect))
    subst body
    obtain ⟨x, y, result, step, member⟩ := covered (occurrence event sub payload)
      (by
        rw [TwoStageLedger.Keyed.State.mem_pending_iff]
        simp [effect, project, TwoStageLedger.Keyed.State.record,
          TwoStageLedger.Keyed.updateEntry, occurrence, missing])
    rw [routed] at step
    exact ⟨x, y, result, step, member⟩

/-- For a fixed event and subscriber, any first payload survives the modeled
updates. A later projection of the authoritative decision is a replay exactly
when that payload was right. An incorrect first projection can only conflict,
even when the publisher identifier and subscriber are unchanged. -/
public theorem reproject
    {before later : Sender} {event : Event} {sub : Subscriber} {first actual : Payload}
    (missing : before (event, sub) = none)
    (updates : Relation.ReflTransGen Runtime.Update (project before event sub (some first)) later) :
    later.record (occurrence event sub actual).id (occurrence event sub actual).binding =
      (if first = actual then .replayed else .conflict, later) := by
  let row := occurrence event sub first
  have recorded : project before event sub (some first) row.id = some ⟨row.binding, none⟩ := by
    simp [project, TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry,
      row, occurrence, missing]
  obtain ⟨receipt, kept⟩ := Inbox.present (row := row) ⟨none, recorded⟩ updates
  simp only [row, occurrence] at kept
  simp [TwoStageLedger.Keyed.State.record, occurrence, kept]

end Projection

end Hydra.Controller.Notifications.Subscribers
