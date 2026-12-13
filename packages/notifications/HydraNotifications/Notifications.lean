module

public import HydraCompletionApi.Delivery
public import Init.System.IO
import all HydraCompletionApi.Delivery
import Mathlib.Logic.Function.Basic

/-!
# Durable notifications

A notification is an obligation owed to a named destination. The occurrence
identity binds its immutable message and names the retry at that destination.
Wake-ups can change the order in which pending occurrences are inspected.
Reading authoritative state recovers the work after a wake-up is lost.
-/

namespace Hydra.Controller.Notifications

open Hydra.Delivery

/-- The effect owed under one occurrence identity. -/
public structure Binding (Destination Payload : Type) where
  /-- The logical recipient of the effect. -/
  destination : Destination
  /-- The immutable input to the recipient. -/
  payload : Payload
  deriving DecidableEq

/-- One immutable occurrence in the configured journal scope. -/
public structure Occurrence (Id Destination Payload : Type) where
  /-- Stable key used within the configured journal. At a shared destination
  the retry key includes this authority's namespace. -/
  id : Id
  /-- Exact destination and message for this key. -/
  binding : Binding Destination Payload
  deriving DecidableEq

/-- One committed binding and any receipt already accepted for it. -/
public structure Entry (Destination Payload Receipt : Type) where
  /-- Immutable effect for the entry's identity. -/
  binding : Binding Destination Payload
  /-- The exact accepted acknowledgement, if one was recorded. -/
  receipt : Option Receipt
  deriving DecidableEq

/-- Outcome of recording an occurrence or acknowledging it. -/
public inductive WriteResult where
  /-- The operation first recorded this value. -/
  | recorded
  /-- This exact value already has a durable record. -/
  | replayed
  /-- A durable binding or receipt differs from the supplied value. -/
  | conflict
  /-- The acknowledgement has no recorded occurrence. -/
  | unknown
  deriving DecidableEq, Repr

/-- Operations at one logical journal. Each write is a comparison and effect
at one committed state. An I/O failure can leave that effect uncertain. A
backend states which reads and immutable receipts it preserves across
replacement. Neither the wake-up mechanism nor the destination's transport
participates in those writes. -/
public structure Store (Id Destination Payload Receipt : Type) where
  /-- Bind a new key, replay its binding, or report a conflict. -/
  record : Occurrence Id Destination Payload → IO WriteResult
  /-- Accept supplied evidence for the exact occurrence. An adapter must trust
  the caller's validation or check the evidence itself. A different receipt
  conflicts and preserves the first accepted receipt. -/
  acknowledge : Occurrence Id Destination Payload → Receipt → IO WriteResult
  /-- Observe a retained entry at one committed state. An error gives no such
  observation. -/
  lookup : Id → IO (Option (Entry Destination Payload Receipt))
  /-- Read every unacknowledged occurrence in the configured finite scope
  once, from one committed view. An empty result is a positive observation. -/
  pending : IO (List (Occurrence Id Destination Payload))

section Model

variable {Id Destination Payload Receipt : Type}
variable [DecidableEq Id] [DecidableEq Destination] [DecidableEq Payload] [DecidableEq Receipt]

/-- Reference representation of the immutable entry at each identity. -/
public abbrev State (Id Destination Payload Receipt : Type) :=
  Id → Option (Entry Destination Payload Receipt)

/-- Interpret the durable records as the existing occurrence and
acknowledgement sets. Identity alone cannot interpret a message. -/
public def State.journal (state : State Id Destination Payload Receipt) :
    Journal (Occurrence Id Destination Payload) where
  occurred := { occurrence | ∃ entry, state occurrence.id = some entry ∧
    entry.binding = occurrence.binding }
  acknowledged := { occurrence | ∃ receipt, state occurrence.id =
    some ⟨occurrence.binding, some receipt⟩ }
  known := fun _ ⟨receipt, found⟩ => ⟨⟨_, some receipt⟩, found, rfl⟩

/-- An occurrence's supplied binding is used only when its slot is fresh. -/
public def State.record (state : State Id Destination Payload Receipt)
    (occurrence : Occurrence Id Destination Payload) :
    WriteResult × State Id Destination Payload Receipt :=
  match state occurrence.id with
  | none => (.recorded, Function.update state occurrence.id (some ⟨occurrence.binding, none⟩))
  | some entry => (if entry.binding = occurrence.binding then .replayed else .conflict, state)

/-- Acknowledgement validates the immutable binding first and retains the
first accepted receipt. Receipt admissibility is the caller's premise. -/
public def State.acknowledge (state : State Id Destination Payload Receipt)
    (occurrence : Occurrence Id Destination Payload) (receipt : Receipt) :
    WriteResult × State Id Destination Payload Receipt :=
  match state occurrence.id with
  | none => (.unknown, state)
  | some entry =>
    if entry.binding ≠ occurrence.binding then (.conflict, state)
    else match entry.receipt with
      | none => (.recorded, Function.update state occurrence.id (some ⟨entry.binding, some receipt⟩))
      | some prior => (if prior = receipt then .replayed else .conflict, state)

omit [DecidableEq Receipt] in
/-- A previously absent slot changes the denotation by adding that occurrence
to the journal, under its exact destination and payload. -/
public theorem State.journal_record_fresh (state : State Id Destination Payload Receipt)
    (occurrence : Occurrence Id Destination Payload) (fresh : state occurrence.id = none) :
    (state.record occurrence).2.journal = state.journal.record {occurrence} := by
  simp only [State.record, fresh]
  apply Journal.ext
  · ext candidate
    by_cases same : candidate.id = occurrence.id
    · have old : state candidate.id = none := by rw [same, fresh]
      obtain ⟨id, binding⟩ := candidate
      obtain ⟨id', binding'⟩ := occurrence
      change id = id' at same
      subst id'
      simp [State.journal, Journal.record, old, eq_comm]
    · have different : candidate ≠ occurrence := fun equal => same (congrArg Occurrence.id equal)
      simp [State.journal, Journal.record, Function.update_of_ne same, different]
  · ext candidate
    by_cases same : candidate.id = occurrence.id
    · simp [State.journal, Journal.record, same, fresh]
    · simp [State.journal, Journal.record, Function.update_of_ne same]

omit [DecidableEq Id] [DecidableEq Destination] [DecidableEq Payload] [DecidableEq Receipt] in
/-- The exact inventory criterion: a pending observation must have its
binding at the recorded identity and no accepted receipt. -/
public theorem State.mem_pending_iff (state : State Id Destination Payload Receipt)
    (occurrence : Occurrence Id Destination Payload) :
    occurrence ∈ state.journal.pending ↔
      state occurrence.id = some ⟨occurrence.binding, none⟩ := by
  cases lookup : state occurrence.id with
  | none => simp [State.journal, Journal.pending, lookup]
  | some entry =>
    cases entry with
    | mk binding receipt =>
      cases receipt <;> simp [State.journal, Journal.pending, lookup]

omit [DecidableEq Receipt] in
/-- Recording a known identity compares the whole binding and preserves the
entry, including any previously accepted acknowledgement. -/
public theorem State.record_known (state : State Id Destination Payload Receipt)
    (occurrence : Occurrence Id Destination Payload) (entry : Entry Destination Payload Receipt)
    (known : state occurrence.id = some entry) :
    state.record occurrence =
      (if entry.binding = occurrence.binding then .replayed else .conflict, state) := by
  simp [State.record, known]

/-- First acceptance changes the journal by acknowledging that exact
occurrence, with other identities retaining their observations. -/
public theorem State.journal_acknowledge_fresh (state : State Id Destination Payload Receipt)
    (occurrence : Occurrence Id Destination Payload) (receipt : Receipt)
    (pending : state occurrence.id = some ⟨occurrence.binding, none⟩) :
    (state.acknowledge occurrence receipt).2.journal = state.journal.acknowledge {occurrence} := by
  simp only [State.acknowledge, pending, ne_eq, not_true_eq_false, ite_false]
  apply Journal.ext
  · ext candidate
    by_cases same : candidate.id = occurrence.id
    · simp [State.journal, Journal.acknowledge, same, pending]
    · simp [State.journal, Journal.acknowledge, Function.update_of_ne same]
  · ext candidate
    by_cases same : candidate.id = occurrence.id
    · obtain ⟨id, binding⟩ := candidate
      obtain ⟨id', binding'⟩ := occurrence
      change id = id' at same
      subst id'
      simp [State.journal, Journal.acknowledge, pending, eq_comm]
    · have different : candidate ≠ occurrence := fun equal => same (congrArg Occurrence.id equal)
      simp [State.journal, Journal.acknowledge, Function.update_of_ne same, different]

/-- Exact replay of an accepted receipt preserves the original durable entry. -/
public theorem State.acknowledge_replay (state : State Id Destination Payload Receipt)
    (occurrence : Occurrence Id Destination Payload) (receipt : Receipt)
    (recorded : state occurrence.id = some ⟨occurrence.binding, some receipt⟩) :
    state.acknowledge occurrence receipt = (.replayed, state) := by
  simp [State.acknowledge, recorded]

/-- A different receipt for the same recorded occurrence cannot replace the
receipt that first removed it from the pending journal. -/
public theorem State.acknowledge_conflict (state : State Id Destination Payload Receipt)
    (occurrence : Occurrence Id Destination Payload) {prior receipt : Receipt}
    (recorded : state occurrence.id = some ⟨occurrence.binding, some prior⟩)
    (different : prior ≠ receipt) :
    state.acknowledge occurrence receipt = (.conflict, state) := by
  simp [State.acknowledge, recorded, different]

private theorem acknowledge_unchanged {Event : Type} (journal : Journal Event) (event : Event)
    (known : event ∈ journal.occurred → event ∈ journal.acknowledged) :
    journal.acknowledge {event} = journal := by
  apply Journal.ext
  · rfl
  · apply Set.union_eq_left.mpr
    rintro candidate ⟨member, occurred⟩
    obtain rfl := Set.mem_singleton_iff.mp member
    exact known occurred

/-- Project any receipt operation to the corresponding journal
acknowledgement. The exact receipt comparison remains observable at the
interface, even when neither replay nor conflict changes the abstract
acknowledgement set. -/
public theorem State.journal_acknowledge (state : State Id Destination Payload Receipt)
    (occurrence : Occurrence Id Destination Payload) (receipt : Receipt) :
    (state.acknowledge occurrence receipt).2.journal = state.journal.acknowledge {occurrence} := by
  cases found : state occurrence.id with
  | none =>
    rw [acknowledge_unchanged]
    · simp [State.acknowledge, found]
    · simp [State.journal, found]
  | some entry =>
    by_cases sameBinding : entry.binding = occurrence.binding
    · cases existing : entry.receipt with
      | none =>
        apply State.journal_acknowledge_fresh
        have equal : entry = ⟨occurrence.binding, none⟩ := by cases entry; simp_all
        simpa only [equal] using found
      | some prior =>
        rw [acknowledge_unchanged]
        · simp [State.acknowledge, found, sameBinding, existing]
        · intro _
          refine ⟨prior, found.trans ?_⟩
          congr
          cases entry
          simp_all
    · rw [acknowledge_unchanged]
      · simp [State.acknowledge, found, sameBinding]
      · simp [State.journal, found, sameBinding]

end Model

/-- A delivery adapter can supply evidence of an effect already performed
under the identity. A failed send or absent receipt leaves the effect
uncertain. If retries must have one effect, the destination enforces
idempotence or durable deduplication at that effect. A receiver shared by
several journals must keep their retry key namespaces distinct. -/
public structure Receiver (Id Destination Payload Receipt : Type) where
  /-- Deliver or recover evidence for the exact occurrence. -/
  deliver : Occurrence Id Destination Payload → IO (Option Receipt)
  /-- Check that supplied receipt evidence establishes the required effect. -/
  verify : Occurrence Id Destination Payload → Receipt → IO Bool

/-- In a finite inventory, hints supply only a priority partition. Each row
traverses one partition. Distinct rows retain their relative order within it. -/
public def prioritize {Id Destination Payload : Type} [BEq Id]
    (hints : List Id) (inventory : List (Occurrence Id Destination Payload)) :
    List (Occurrence Id Destination Payload) :=
  let isHinted := fun occurrence : Occurrence Id Destination Payload => hints.contains occurrence.id
  inventory.filter isHinted ++ inventory.filter (fun occurrence => !isHinted occurrence)

/-- Hint loss, repetition, or references to unknown keys cannot add or remove
any work from the sweep's authoritative inventory. This preserves multiplicity,
so an inventory with one row per identity still has one row per identity. -/
public theorem prioritize_perm {Id Destination Payload : Type} [BEq Id]
    (hints : List Id) (inventory : List (Occurrence Id Destination Payload)) :
    (prioritize hints inventory).Perm inventory := by
  exact List.filter_append_perm _ _

/-- Coverage by a union of historical hints does not imply coverage by
the candidates observed at those times. An early hint can precede its durable
occurrence and a subsequent wake-up can be lost. -/
public theorem historical_hints_insufficient {Event : Type} (event : Event) :
    ∃ views : Bool → Journal Event, ∃ hints : Bool → Set Event,
      (views true).pending ⊆ ⋃ time, hints time ∧
      event ∈ (views true).pending ∧
      event ∉ ⋃ time, (views time).candidates (hints time) := by
  let empty : Journal Event := ⟨∅, ∅, fun _ member => member⟩
  let views := fun time : Bool => if time then empty.record {event} else empty
  let hints : Bool → Set Event := fun time => if time then ∅ else {event}
  refine ⟨views, hints, ?_, ?_, ?_⟩
  · intro candidate pending
    have same : candidate = event := by simpa [views, Journal.record, Journal.pending, empty] using pending
    subst candidate
    exact Set.mem_iUnion.mpr ⟨false, by simp [hints]⟩
  · simp [views, Journal.record, Journal.pending, empty]
  · rintro member
    obtain ⟨time, found⟩ := Set.mem_iUnion.mp member
    cases time <;> simp [Journal.candidates, Journal.pending, empty, views, hints] at found

/-- A returned result describes what the sweep observed for one occurrence. -/
public inductive AttemptResult where
  /-- The current read already had a receipt for this binding. -/
  | alreadyAcknowledged
  /-- The current read did not match the inventoried occurrence. -/
  | staleObservation
  /-- The destination returned no evidence to acknowledge. -/
  | noReceipt
  /-- The evidence verifier declined the returned receipt. -/
  | rejectedReceipt
  /-- The journal's acknowledgement reply, including a refusal. -/
  | acknowledgement (result : WriteResult)
  deriving DecidableEq, Repr

/-- Before an effect, recheck the exact binding against current state. A
concurrent sender can still race this read. The receiver contract governs
that race and validates any authority needed at the effect. -/
public def attempt {Id Destination Payload Receipt : Type}
    [DecidableEq Destination] [DecidableEq Payload]
    (store : Store Id Destination Payload Receipt)
    (receiver : Receiver Id Destination Payload Receipt)
    (occurrence : Occurrence Id Destination Payload) : IO AttemptResult := do
  let some entry ← store.lookup occurrence.id | return .staleObservation
  if entry.binding ≠ occurrence.binding then return .staleObservation
  if entry.receipt.isSome then return .alreadyAcknowledged
  let some receipt ← receiver.deliver occurrence | return .noReceipt
  unless ← receiver.verify occurrence receipt do return .rejectedReceipt
  return .acknowledgement (← store.acknowledge occurrence receipt)

/-- Read the authoritative finite inventory, then attempt each row once in
hint order. An inventory error prevents every attempt. An individual I/O
failure leaves that effect uncertain and subsequent rows still run. A later
sweep reads the current inventory again. This sequential sweep requires
each per-row call to return or fail for later rows to make progress. -/
public def reconcile {Id Destination Payload Receipt : Type} [BEq Id]
    [DecidableEq Destination] [DecidableEq Payload]
    (store : Store Id Destination Payload Receipt)
    (receiver : Receiver Id Destination Payload Receipt) (hints : List Id) :
    BaseIO (Except IO.Error (List (Id × Except IO.Error AttemptResult))) := do
  let inventory ← store.pending.toBaseIO
  match inventory with
  | .error cause => return .error cause
  | .ok inventory =>
    return .ok (← (prioritize hints inventory).mapM fun occurrence =>
      (occurrence.id, ·) <$> (attempt store receiver occurrence).toBaseIO)

end Hydra.Controller.Notifications
