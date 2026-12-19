module

public import HydraCompletionApi.Delivery
public import Init.System.IO

/-!
# Durable notifications

A notification is an obligation owed to a named destination. The occurrence
identity binds its immutable message and names the retry at that destination.
Wake-ups can change the order in which pending occurrences are inspected.
Reading authoritative state recovers the work after a wake-up is lost.
-/

public section

namespace Hydra.Controller.Notifications

open Hydra.Delivery

/-- The effect owed under one occurrence identity. -/
structure Binding (Destination Payload : Type) where
  /-- The logical recipient of the effect. -/
  destination : Destination
  /-- The immutable input to the recipient. -/
  payload : Payload
  deriving DecidableEq

/-- One immutable occurrence in the configured journal scope. -/
structure Occurrence (Id Destination Payload : Type) where
  /-- Stable key used within the configured journal. At a shared destination
  the retry key includes this authority's namespace. -/
  id : Id
  /-- Exact destination and message for this key. -/
  binding : Binding Destination Payload
  deriving DecidableEq

/-- One committed binding and any receipt already accepted for it. -/
structure Entry (Destination Payload Receipt : Type) where
  /-- Immutable effect for the entry's identity. -/
  binding : Binding Destination Payload
  /-- The exact accepted acknowledgement, if one was recorded. -/
  receipt : Option Receipt
  deriving DecidableEq

/-- Outcome of recording an occurrence or acknowledging it. -/
inductive WriteResult where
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
structure Store (Id Destination Payload Receipt : Type) where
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
abbrev State (Id Destination Payload Receipt : Type) :=
  Id → Option (Entry Destination Payload Receipt)

/-- Interpret the durable records as the existing occurrence and
acknowledgement sets. Identity alone cannot interpret a message. -/
def State.journal (state : State Id Destination Payload Receipt) :
    Journal (Occurrence Id Destination Payload) where
  occurred := { occurrence | ∃ entry, state occurrence.id = some entry ∧
    entry.binding = occurrence.binding }
  acknowledged := { occurrence | ∃ receipt, state occurrence.id =
    some ⟨occurrence.binding, some receipt⟩ }
  known := fun _ ⟨receipt, found⟩ => ⟨⟨_, some receipt⟩, found, rfl⟩

/-- An occurrence's supplied binding is used only when its slot is fresh. -/
def State.record (state : State Id Destination Payload Receipt)
    (occurrence : Occurrence Id Destination Payload) :
    WriteResult × State Id Destination Payload Receipt :=
  match state occurrence.id with
  | none => (.recorded, Function.update state occurrence.id (some ⟨occurrence.binding, none⟩))
  | some entry => (if entry.binding = occurrence.binding then .replayed else .conflict, state)

/-- Acknowledgement validates the immutable binding first and retains the
first accepted receipt. Receipt admissibility is the caller's premise. -/
def State.acknowledge (state : State Id Destination Payload Receipt)
    (occurrence : Occurrence Id Destination Payload) (receipt : Receipt) :
    WriteResult × State Id Destination Payload Receipt :=
  match state occurrence.id with
  | none => (.unknown, state)
  | some entry =>
    if entry.binding ≠ occurrence.binding then (.conflict, state)
    else match entry.receipt with
      | none => (.recorded, Function.update state occurrence.id (some ⟨entry.binding, some receipt⟩))
      | some prior => (if prior = receipt then .replayed else .conflict, state)

end Model

/-- A delivery adapter can supply evidence of an effect already performed
under the identity. A failed send or absent receipt leaves the effect
uncertain. If retries must have one effect, the destination enforces
idempotence or durable deduplication at that effect. A receiver shared by
several journals must keep their retry key namespaces distinct. -/
structure Receiver (Id Destination Payload Receipt : Type) where
  /-- Deliver or recover evidence for the exact occurrence. -/
  deliver : Occurrence Id Destination Payload → IO (Option Receipt)
  /-- Check that supplied receipt evidence establishes the required effect. -/
  verify : Occurrence Id Destination Payload → Receipt → IO Bool

/-- In a finite inventory, hints supply only a priority partition. Each row
traverses one partition. Distinct rows retain their relative order within it. -/
def prioritize {Id Destination Payload : Type} [BEq Id]
    (hints : List Id) (inventory : List (Occurrence Id Destination Payload)) :
    List (Occurrence Id Destination Payload) :=
  let isHinted := fun occurrence : Occurrence Id Destination Payload => hints.contains occurrence.id
  inventory.filter isHinted ++ inventory.filter (fun occurrence => !isHinted occurrence)

/-- A returned result describes what the sweep observed for one occurrence. -/
inductive AttemptResult where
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
def attempt {Id Destination Payload Receipt : Type}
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
def reconcile {Id Destination Payload Receipt : Type} [BEq Id]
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
