module

public import HydraWebGatewayLaws.Jobsets.NotificationService
import all HydraWeb.Jobsets.Notifications
import all HydraNotifications.Notifications.Runtime
import all HydraNotifications.Notifications
public import HydraNotificationsLaws.Notifications
import all HydraNotifications.Notifications.Subscribers
public import HydraNotificationsLaws.Notifications.Subscribers
import all HydraNotifications.Notifications.BuildDecisions
public import HydraNotificationsLaws.Notifications.BuildDecisions
public import HydraFoundationProof.WP
public import HydraWebGatewayLaws.Jobsets.Notifications
public import HydraNotificationsLaws.Notifications.Runtime

/-! Receipts written by gateway build-decision senders. Publication can
introduce a pending binding. Acknowledgement uses the occurrence itself
as evidence even if its reply is lost. -/

namespace Hydra.Web.Jobsets.BuildNotifications.Subscription

open Filter Hydra.Controller.Notifications Hydra.Semantics
open BuildDecisions

open Hydra.WP
local notation "History" => State (Event × Subscriber) Subscriber Payload Row

namespace Writer

/-- A positive gateway verification requires evidence equal to the entire
occurrence, irrespective of the consumer’s own processing receipt. -/
public theorem exact_receipt {history : String} {sub : Subscriber} {inbox : Ledger}
    {row evidence : Row} {s t : World}
    (verified : (BuildDecisions.receiver history sub inbox).verify row evidence s = .ok true t) :
    evidence = row := by
  simp only [BuildDecisions.receiver, Subscribers.receiver] at verified
  split at verified
  · split at verified
    · obtain ⟨_, _, same, _⟩ := Inbox.verified_iff.mp verified
      exact same.symm
    · exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok verified; vcgen
  · exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok verified; vcgen

private theorem bind_congr {α β : Type} {op : IO α} {f g : α → IO β}
    (agree : ∀ a s t, op s = .ok a t → f a = g a) :
    (op >>= f) = (op >>= g) := by
  funext s
  cases run : op s with
  | error e u => rw [Hydra.WP.EIO.bind_of_error f run, Hydra.WP.EIO.bind_of_error g run]
  | ok a t => rw [Hydra.WP.EIO.bind_of_ok f run, Hydra.WP.EIO.bind_of_ok g run, agree a s t run]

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
  | publish (state : History) (row : Row) : Step state (state.record row.id row.binding).2
  /-- A gateway may submit after its guarded verification succeeds. -/
  | submit (state : History) (row evidence : Row)
      {history : String} {sub : Subscriber} {inbox : Ledger} {s t : World}
      (verified : (BuildDecisions.receiver history sub inbox).verify row evidence s = .ok true t) :
      Step state (state.acknowledge row.id row.binding evidence).2

/-- An existing receipt must match the entire occurrence, including its binding. -/
public def Canonical (state : History) (row : Row) : Prop :=
  ∀ evidence, state row.id = some ⟨row.binding, some evidence⟩ → evidence = row

variable {initial later : History} {row : Row}

/-- Empty senders have no prior receipts to validate. -/
public theorem empty (row : Row) : Canonical (fun _ => none) row := by
  intro _ impossible
  cases impossible

private theorem acknowledge_exact {state : History} {other : Row}
    (known : Canonical state row) : Canonical (state.acknowledge other.id other.binding other).2 row := by
  intro evidence hit
  unfold TwoStageLedger.Keyed.State.acknowledge at hit
  split at hit
  · exact known evidence hit
  split at hit
  · exact known evidence hit
  next same =>
    split at hit
    · by_cases key : row.id = other.id
      · simp [TwoStageLedger.Keyed.updateEntry, key] at hit
        obtain ⟨binding, rfl⟩ := hit
        have eq := (of_not_not same).symm.trans binding
        cases row
        cases other
        simp_all
      · exact known evidence (by simpa [TwoStageLedger.Keyed.updateEntry, key] using hit)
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
      unfold TwoStageLedger.Keyed.State.record at hit
      split at hit
      · by_cases key : row.id = other.id
        · simp [TwoStageLedger.Keyed.updateEntry, key] at hit
        · exact ih evidence (by simpa [TwoStageLedger.Keyed.updateEntry, key] using hit)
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
    (steps : Relation.ReflTransGen Runtime.Update (initial.acknowledge row.id row.binding wrong).2 later) :
    (initial.acknowledge row.id row.binding wrong).1 = .recorded ∧
    later row.id = some ⟨row.binding, some wrong⟩ ∧
    later.acknowledge row.id row.binding row = (.conflict, later) ∧
    (row.id, row.binding) ∉ later.journal.pending ∧ ¬ Relation.ReflTransGen Step initial later := by
  have recorded : (initial.acknowledge row.id row.binding wrong).2 row.id = some ⟨row.binding, some wrong⟩ := by
    simp [TwoStageLedger.Keyed.State.acknowledge, TwoStageLedger.Keyed.updateEntry, owed]
  have kept := Runtime.retained steps recorded
  refine ⟨by simp [TwoStageLedger.Keyed.State.acknowledge, owed], kept,
    TwoStageLedger.Keyed.State.acknowledge_conflict later row.id row.binding kept different,
    ?_, fun writers => different (preserved (pending owed) writers wrong kept)⟩
  simp [TwoStageLedger.Keyed.State.mem_pending_iff, kept]

open BuildDecisions.V1 (inboxScope)

/-- Recover the sender outcome from a replacement sweep, even without
a reply to the original submission. A pending key can change during
the sweep. An exact receipt persists through every further update.
Checking the latter still needs an independent continuing admission. -/
public theorem replacement (v : Visit row)
    (owed : initial row.id = some ⟨row.binding, none⟩)
    (writers : Relation.ReflTransGen Step initial v.state) :
    let test := fun sender inbox => BuildDecisions.retained sender
      (BuildDecisions.receiver row.id.1.history row.id.2 inbox) row
    (v.pass.attempted row ∧ v.state row.id = some ⟨row.binding, none⟩ ∧
      ∀ (sender inbox : Ledger) (s u : World),
        sender.lookup row.id s = .ok (v.state row.id) u → test sender inbox s = .ok false u) ∨
    (row.id ∉ v.results.map Prod.fst ∧ v.state row.id = some ⟨row.binding, some row⟩ ∧
      v.state.acknowledge row.id row.binding row = (.replayed, v.state) ∧
      ∀ (sender inbox : Ledger) (s u t : World) (later admitted checked : History),
        row.binding.destination = row.id.2 →
        Relation.ReflTransGen Runtime.Update v.state later →
        sender.lookup row.id s = .ok (later row.id) u →
        (∃ receipt, admitted row.id = some ⟨row.binding, receipt⟩) →
        Relation.ReflTransGen Runtime.Update admitted checked →
        inbox.lookup row.id u = .ok (checked row.id) t → test sender inbox s = .ok true t) := by
  obtain ⟨_, _, read, complete, unique⟩ := v.inventory
  obtain ⟨receipt, hit⟩ := Inbox.present (row := row) ⟨_, owed⟩ (updates writers)
  obtain ⟨_, keys, retry⟩ := v.pass.retry_iff row hit read complete unique
  cases receipt with
  | none =>
    left
    refine ⟨retry rfl, hit, ?_⟩
    intro sender inbox s u lookup
    rw [hit] at lookup
    dsimp only
    unfold BuildDecisions.retained
    rw [Hydra.WP.EIO.bind_of_ok _ lookup]
    rw [ite_eq_right (by simp)]
    open Hydra.WP Std.WP in set_option experimental.vcgen true in exact Triple.ok_of (by vcgen)
  | some evidence =>
    have eq := preserved (pending owed) writers evidence hit
    subst evidence
    right
    refine ⟨(fun member => by cases keys.mp member), hit,
      by simp [TwoStageLedger.Keyed.State.acknowledge, hit], ?_⟩
    intro sender inbox s u t later admitted checked target after lookup bound continued seen
    obtain ⟨receipt, kept⟩ := Inbox.present (row := row) bound continued
    rw [Runtime.retained after hit] at lookup
    rw [kept] at seen
    exact BuildDecisions.retained_iff.mpr ⟨rfl, rfl, target, u, receipt, lookup, seen⟩

section Admission

local notation "Replies" => List ((Event × Subscriber) × Except IO.Error AttemptResult)

variable {route : Subscription} {journal : JournalAccess} {history : String}
    {s t u : World} {results : Replies} {rest : List Row}

private theorem first_result (pass : Pass route journal history s results t)
    (read : (pass.sender (outboxScope history route.subscriber)).pending pass.start =
      .ok (row :: rest) u) :
    ∃ result v tail, results = (row.id, result) :: tail ∧
      (attempt (pass.sender (outboxScope history route.subscriber))
        (BuildDecisions.receiver history route.subscriber (pass.inbox inboxScope)) row).toBaseIO u =
          ⟨result, v⟩ := by
  have trace := Runtime.reconcile_trace (pass.sender (outboxScope history route.subscriber))
    (BuildDecisions.receiver history route.subscriber (pass.inbox inboxScope)) [] pass.start
  rw [read] at trace
  obtain ⟨_, _, ran, walk⟩ := trace
  cases ran.symm.trans pass.reconciled
  simp [prioritize] at walk
  cases walk with
  | cons tried _ => exact ⟨_, _, _, rfl, tried⟩

private theorem routed {sender inbox : Ledger}
    (source : row.id.1.history = history) (subscriber : row.id.2 = route.subscriber)
    (target : row.binding.destination = route.subscriber) :
    attempt sender (BuildDecisions.receiver history route.subscriber inbox) row =
      attempt sender (Inbox.receiver inbox) row := by
  simp [attempt, BuildDecisions.receiver, Subscribers.receiver, source, subscriber, target]

/-- A different admission under this key survives even the recipient’s
own processing. Every correctly routed retry of the first pending row
against that history gets a conflict and reports no receipt. -/
public theorem conflicting_admission {a b : World} {other : Row} {before : History}
    (pass : Pass route journal history s results t)
    (read : (pass.sender (outboxScope history route.subscriber)).pending pass.start =
      .ok (row :: rest) u)
    (source : row.id.1.history = history) (subscriber : row.id.2 = route.subscriber)
    (target : row.binding.destination = route.subscriber)
    (pending : (pass.sender (outboxScope history route.subscriber)).lookup row.id u =
      .ok (some ⟨row.binding, none⟩) a)
    (known : ∃ downstream, initial other.id = some ⟨other.binding, downstream⟩)
    (key : other.id = row.id) (different : other.binding ≠ row.binding)
    (continued : Relation.ReflTransGen Runtime.Update initial before)
    (record : (pass.inbox inboxScope).record row a = .ok (before.record row.id row.binding).1 b) :
    before.record row.id row.binding = (.conflict, before) ∧
    (pass.inbox inboxScope).record row a = .ok .conflict b ∧
    ∃ tail, results = (row.id, .ok .noReceipt) :: tail := by
  obtain ⟨_, hit⟩ := Inbox.present (row := other) known continued
  rw [key] at hit
  have refused : before.record row.id row.binding = (.conflict, before) := by
    simp [TwoStageLedger.Keyed.State.record, hit, different]
  obtain ⟨_, _, tail, eq, tried⟩ := first_result pass read
  have reply := (Inbox.no_receipt_iff (t := b) pending record).mpr ⟨rfl, _, hit, different⟩
  rw [routed source subscriber target, Hydra.WP.EIO.toBaseIO_eq_ok.mpr reply] at tried
  cases tried
  rw [refused] at record
  exact ⟨refused, record, tail, eq⟩

/-- A crossed destination cannot even attempt a deposit, including when
the occurrence key names the expected publisher and subscriber. -/
public theorem crossed (inbox : Ledger) (wrong : row.binding.destination ≠ row.id.2) :
    (BuildDecisions.receiver history route.subscriber inbox).deliver row = pure none := by
  simp [BuildDecisions.receiver, Subscribers.receiver, Ne.symm wrong]

/-- The first pending row reaches the pinned inbox. An error from its
submission appears in the sweep, without identifying whether it committed. -/
public theorem interrupted {a b : World} {cause : IO.Error}
    (pass : Pass route journal history s results t)
    (read : (pass.sender (outboxScope history route.subscriber)).pending pass.start =
      .ok (row :: rest) u)
    (source : row.id.1.history = history) (subscriber : row.id.2 = route.subscriber)
    (target : row.binding.destination = route.subscriber)
    (pending : (pass.sender (outboxScope history route.subscriber)).lookup row.id u =
      .ok (some ⟨row.binding, none⟩) a)
    (lost : (pass.inbox inboxScope).record row a = .error cause b) :
    ∃ tail, results = (row.id, .error cause) :: tail := by
  obtain ⟨_, _, tail, eq, tried⟩ := first_result pass read
  rw [routed source subscriber target, Hydra.WP.EIO.toBaseIO_eq_error.mpr (Inbox.interrupted pending lost)] at tried
  cases tried
  exact ⟨tail, eq⟩

/-- A retained consumer receipt pins the admission across replacement.
The next pass retries the original occurrence. Its inbox write replays,
verification sees that same consumer receipt, and the sender submission
carries the occurrence itself. The sender can still refuse the write. -/
public theorem replay_admission {a b c d : World} {prior : Row}
    {before checked : History} {reply : WriteResult}
    (pass : Pass route journal history s results t)
    (read : (pass.sender (outboxScope history route.subscriber)).pending pass.start =
      .ok (row :: rest) u)
    (source : row.id.1.history = history) (subscriber : row.id.2 = route.subscriber)
    (target : row.binding.destination = route.subscriber)
    (pending : (pass.sender (outboxScope history route.subscriber)).lookup row.id u =
      .ok (some ⟨row.binding, none⟩) a)
    (stored : initial row.id = some ⟨row.binding, some prior⟩)
    (resumed : Relation.ReflTransGen Runtime.Update initial before)
    (record : (pass.inbox inboxScope).record row a = .ok (before.record row.id row.binding).1 b)
    (continued : Relation.ReflTransGen Runtime.Update (before.record row.id row.binding).2 checked)
    (lookup : (pass.inbox inboxScope).lookup row.id b = .ok (checked row.id) c)
    (submit : (pass.sender (outboxScope history route.subscriber)).acknowledge row row c =
      .ok reply d) :
    (pass.inbox inboxScope).record row a = .ok .replayed b ∧
    (pass.inbox inboxScope).lookup row.id b = .ok (some ⟨row.binding, some prior⟩) c ∧
    ∃ tail, results = (row.id, .ok (.acknowledgement reply)) :: tail := by
  have replay : before.record row.id row.binding = (.replayed, before) := by
    simp [TwoStageLedger.Keyed.State.record, Runtime.retained resumed stored]
  rw [replay] at record continued
  rw [Runtime.retained continued (Runtime.retained resumed stored)] at lookup
  obtain ⟨_, _, tail, eq, tried⟩ := first_result pass read
  have ran : attempt (pass.sender (outboxScope history route.subscriber))
      (BuildDecisions.receiver history route.subscriber (pass.inbox inboxScope)) row u =
      .ok (.acknowledgement reply) d :=
    BuildDecisions.acknowledgement_iff.mpr ⟨source, subscriber, target, a, b, c,
      .replayed, some prior, pending, record, .inr rfl, lookup, submit⟩
  rw [Hydra.WP.EIO.toBaseIO_eq_ok.mpr ran] at tried
  cases tried
  exact ⟨record, lookup, tail, eq⟩

/-- A recheck can find a receipt written since the inventory was read.
Even a wrong receipt suppresses this attempt. No other sender operation
or receiver behavior is needed to determine the result and final IO state. -/
public theorem recheck {sender : Ledger} {evidence : Row} {v : World}
    (found : sender.lookup row.id u = .ok (some ⟨row.binding, some evidence⟩) v)
    (recipient : Receiver (Event × Subscriber) Subscriber Payload Row) :
    attempt sender recipient row u = .ok .alreadyAcknowledged v := by
  unfold attempt
  rw [Hydra.WP.EIO.bind_of_ok _ found]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, Option.isSome_some]
  open Hydra.WP Std.WP in set_option experimental.vcgen true in exact Triple.ok_of (by vcgen)

private theorem after_prefix {sender : Ledger}
    {recipient : Receiver (Event × Subscriber) Subscriber Payload Row}
    {front : List Row} {prior : Replies}
    (headWalk : Runtime.Walk sender recipient s front prior u)
    (allRows : Runtime.Walk sender recipient s (front ++ rest) results t) :
    ∃ tail, results = prior ++ tail ∧ Runtime.Walk sender recipient u rest tail t := by
  induction headWalk generalizing results with
  | nil => exact ⟨results, rfl, allRows⟩
  | cons first _ ih =>
    cases allRows with
    | cons actual later =>
      cases first.symm.trans actual
      obtain ⟨tail, rfl, suffix⟩ := ih later
      exact ⟨tail, rfl, suffix⟩

/-- When the lookup observes a peer’s reported write in the same
sender history, the current sweep keeps all earlier results,
reports that the entry is acknowledged, and continues from the lookup’s IO state. -/
public theorem settled_before_lookup {front : List Row} {prior : Replies}
    {checked : History} {a b : World}
    (current : Visit row)
    (read : (current.pass.sender (outboxScope row.id.1.history row.id.2)).pending current.pass.start =
      .ok (front ++ row :: rest) u)
    (earlier : Runtime.Walk (current.pass.sender (outboxScope row.id.1.history row.id.2))
      (BuildDecisions.receiver row.id.1.history row.id.2 (current.pass.inbox inboxScope)) u front prior a)
    (peer : Visit row)
    (written : (row.id, .ok (.acknowledgement .recorded)) ∈ peer.results)
    (continued : peer.Corresponds checked)
    (lookup : (current.pass.sender (outboxScope row.id.1.history row.id.2)).lookup row.id a =
      .ok (checked row.id) b) :
    ∃ tail, current.results = prior ++ (row.id, .ok .alreadyAcknowledged) :: tail ∧
      Runtime.Walk (current.pass.sender (outboxScope row.id.1.history row.id.2))
        (BuildDecisions.receiver row.id.1.history row.id.2 (current.pass.inbox inboxScope))
        b rest tail current.finish := by
  have trace := Runtime.reconcile_trace (current.pass.sender (outboxScope row.id.1.history row.id.2))
    (BuildDecisions.receiver row.id.1.history row.id.2 (current.pass.inbox inboxScope)) [] current.pass.start
  rw [read] at trace
  obtain ⟨_, _, ran, walk⟩ := trace
  cases ran.symm.trans current.pass.reconciled
  simp [prioritize] at walk
  obtain ⟨_, equal, next⟩ := after_prefix earlier walk
  rw [peer.recorded_receipt written continued] at lookup
  cases next with
  | cons tried suffix =>
    rw [Hydra.WP.EIO.toBaseIO_eq_ok.mpr (recheck lookup _)] at tried
    cases tried
    exact ⟨_, equal, suffix⟩

end Admission

end Writer
end Hydra.Web.Jobsets.BuildNotifications.Subscription
