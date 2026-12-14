module

public import HydraNotifications.Notifications.Subscribers
import all HydraNotifications.Notifications.Subscribers
import HydraFoundation.EST

/-! A build decision identifies an occurrence in a source history. Each
subscriber generation has an independent admission and receipt. -/

namespace Hydra.Controller.Notifications.BuildDecisions

public structure Subscriber where
  name : String
  generation : Nat
  deriving DecidableEq

public structure Event where
  history : String
  project : String
  jobset : String
  invocation : Nat
  attempt : Nat
  request : Nat
  generation : Nat
  kind : String := "build-decision"
  deriving DecidableEq

public structure Payload where
  job : List String
  output : String
  decision : String
  deriving DecidableEq

public abbrev Row := Occurrence (Event × Subscriber) Subscriber Payload
public abbrev Ledger := Store (Event × Subscriber) Subscriber Payload Row

/-- Restrict both inbox operations to a source history and subscriber.
The subscriber receiver also checks the destination against the key. -/
public def receiver (history : String) (subscriber : Subscriber) (inbox : Ledger) :
    Receiver (Event × Subscriber) Subscriber Payload Row :=
  let routed := Subscribers.receiver (fun _ => inbox)
  let accepts := fun row : Row => row.id.1.history == history && row.id.2 == subscriber
  { deliver := fun row => if accepts row then routed.deliver row else pure none
    verify := fun row receipt => if accepts row then routed.verify row receipt else pure false }

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {sender inbox : Ledger} {history : String} {subscriber : Subscriber}
    {s t : Token} {reply : WriteResult}

private theorem declined {row : Row} : (pure none : IO (Option Row)) s ≠ .ok (some row) t := by
  intro impossible
  cases impossible

/-- The guarded receiver offers an acknowledgement exactly after checking
the publisher, subscriber, destination and the actual inbox admission.
The sender may still refuse the receipt. -/
public theorem acknowledgement_iff {row : Row} :
    attempt sender (receiver history subscriber inbox) row s = .ok (.acknowledgement reply) t ↔
      row.id.1.history = history ∧ row.id.2 = subscriber ∧ row.binding.destination = subscriber ∧
      ∃ a b c status downstream,
        sender.lookup row.id s = .ok (some ⟨row.binding, none⟩) a ∧
        inbox.record row a = .ok status b ∧ (status = .recorded ∨ status = .replayed) ∧
        inbox.lookup row.id b = .ok (some ⟨row.binding, downstream⟩) c ∧
        sender.acknowledge row row c = .ok reply t := by
  rw [← Inbox.attempt_iff, Runtime.acknowledgement_iff, Runtime.acknowledgement_iff]
  simp only [receiver, Subscribers.receiver, Bool.and_eq_true, beq_iff_eq]
  by_cases source : row.id.1.history = history
  · by_cases route : row.id.2 = subscriber
    · by_cases dest : row.binding.destination = subscriber
      · simp [source, route, dest]
      · simp [source, route, dest, Ne.symm dest, declined]
    · simp [source, route, declined]
  · simp [source, declined]

/-- Trace an acknowledgement through the actual build decision sweep.
A prior sender receipt can bypass inbox contact and has its own result. -/
public theorem acknowledged
    {event : Event} {sub : Subscriber} {hints : List (Event × Subscriber)}
    {results : List ((Event × Subscriber) × Except IO.Error AttemptResult)}
    (sweep : reconcile sender (receiver history subscriber inbox) hints s = ⟨.ok results, t⟩)
    (member : ((event, sub), .ok (.acknowledgement reply)) ∈ results) :
    event.history = history ∧ sub = subscriber ∧
    ∃ inventory start payload u a b c v status downstream,
      let row := Subscribers.occurrence event sub payload
      sender.pending s = .ok inventory start ∧ row ∈ inventory ∧
      sender.lookup row.id u = .ok (some ⟨row.binding, none⟩) a ∧
      inbox.record row a = .ok status b ∧ (status = .recorded ∨ status = .replayed) ∧
      inbox.lookup row.id b = .ok (some ⟨row.binding, downstream⟩) c ∧
      sender.acknowledge row row c = .ok reply v := by
  have trace := Runtime.reconcile_trace sender (receiver history subscriber inbox) hints s
  cases read : sender.pending s with
  | error =>
    rw [read] at trace
    cases trace.symm.trans sweep
  | ok inventory start =>
    rw [read] at trace
    obtain ⟨_, _, eq, walk⟩ := trace
    cases eq.symm.trans sweep
    obtain ⟨⟨id, dest, body⟩, fromRead, same, u, a, b, c, v, receipt, found, sent, checked, ack⟩ :=
      walk.acknowledged _ _ member
    change id = (event, sub) at same
    subst id
    obtain ⟨source, route, target, i, j, k, status, downstream, calls⟩ := acknowledgement_iff.mp
      ((Runtime.acknowledgement_iff ..).mpr ⟨_, _, _, _, found, sent, checked, ack⟩)
    change dest = subscriber at target
    change sub = subscriber at route
    subst dest subscriber
    exact ⟨source, rfl, inventory, start, body, u, i, j, k, v, status, downstream, rfl,
      (prioritize_perm ..).mem_iff.mp fromRead, calls⟩

/-- Check a specific acknowledgement against the selected receiver,
even after the occurrence has left the sender's pending inventory. -/
public def retained (outbox : Ledger)
    (recipient : Receiver (Event × Subscriber) Subscriber Payload Row) (row : Row) : IO Bool := do
  let current ← outbox.lookup row.id
  if current = some ⟨row.binding, some row⟩ then recipient.verify row row else pure false

/-- The sender retained this exact acknowledgement and the guarded inbox
subsequently reported the same admission. These reads need not be atomic.
The recipient's own processing receipt is deliberately unconstrained. -/
public theorem retained_iff {row : Row} :
    retained sender (receiver history subscriber inbox) row s = .ok true t ↔
      row.id.1.history = history ∧ row.id.2 = subscriber ∧ row.binding.destination = subscriber ∧
      ∃ u downstream,
        sender.lookup row.id s = .ok (some ⟨row.binding, some row⟩) u ∧
        inbox.lookup row.id u = .ok (some ⟨row.binding, downstream⟩) t := by
  unfold retained
  refine EST.bind_ok.trans ?_
  simp only [receiver, Subscribers.receiver, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨current, u, read, verified⟩
    split at verified <;> [rename_i exactRow; cases verified]
    subst current
    split at verified <;> [rename_i route; cases verified]
    split at verified <;> [rename_i dest; cases verified]
    obtain ⟨_, found, _, downstream, rfl⟩ := Inbox.verified_iff.mp verified
    exact ⟨route.1, route.2, dest.symm.trans route.2, u, downstream, read, found⟩
  · rintro ⟨source, route, dest, u, downstream, read, found⟩
    refine ⟨_, u, read, ?_⟩
    simp only [source, route, dest, and_self, ↓reduceIte]
    exact Inbox.verified_iff.mpr ⟨_, found, rfl, downstream, rfl⟩

end Hydra.Controller.Notifications.BuildDecisions
