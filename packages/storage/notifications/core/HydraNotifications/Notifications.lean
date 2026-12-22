module

public import HydraFoundationAlgebras.TwoStageLedger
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

open Hydra.Semantics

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
abbrev Entry (Destination Payload Receipt : Type) :=
  TwoStageLedger.Keyed.Entry (Binding Destination Payload) Receipt

/-- Outcome of recording an occurrence or acknowledging it. -/
abbrev WriteResult := TwoStageLedger.Keyed.WriteResult

/-- Effect-polymorphic journal operations parameterized by monad `m`. -/
structure StoreM (m : Type → Type u) (Id Destination Payload Receipt : Type) where
  /-- Bind a new key, replay its binding, or report a conflict. -/
  record : Occurrence Id Destination Payload → m WriteResult
  /-- Accept supplied evidence for the exact occurrence. -/
  acknowledge : Occurrence Id Destination Payload → Receipt → m WriteResult
  /-- Optional batched record of multiple occurrences in one transaction. -/
  recordBatch? : Option (Array (Occurrence Id Destination Payload) → m (Array WriteResult)) := none
  /-- Optional batched acknowledgement of multiple occurrences in one transaction. -/
  acknowledgeBatch? :
    Option (Array (Occurrence Id Destination Payload × Receipt) → m (Array WriteResult)) := none
  /-- Observe a retained entry at one committed state. -/
  lookup : Id → m (Option (Entry Destination Payload Receipt))
  /-- Read every unacknowledged occurrence in the configured finite scope once. -/
  pending : m (List (Occurrence Id Destination Payload))

/-- Operations at one logical journal. Each write is a comparison and effect
at one committed state. An I/O failure can leave that effect uncertain. A
backend states which reads and immutable receipts it preserves across
replacement. Neither the wake-up mechanism nor the destination's transport
participates in those writes. -/
abbrev Store (Id Destination Payload Receipt : Type) :=
  StoreM IO Id Destination Payload Receipt

/-- Record a batch of occurrences, using the store's native batch transaction
when available and falling back to sequential `record` calls otherwise. -/
def StoreM.recordBatch {m : Type → Type _} [Monad m]
    {Id Destination Payload Receipt : Type}
    (store : StoreM m Id Destination Payload Receipt)
    (rows : Array (Occurrence Id Destination Payload)) : m (Array WriteResult) := do
  if rows.isEmpty then return #[]
  match store.recordBatch? with
  | some batch => batch rows
  | none => rows.mapM store.record

/-- Acknowledge a batch of occurrences, using the store's native batch
transaction when available and falling back to sequential calls otherwise. -/
def StoreM.acknowledgeBatch {m : Type → Type _} [Monad m]
    {Id Destination Payload Receipt : Type}
    (store : StoreM m Id Destination Payload Receipt)
    (rows : Array (Occurrence Id Destination Payload × Receipt)) : m (Array WriteResult) := do
  if rows.isEmpty then return #[]
  match store.acknowledgeBatch? with
  | some batch => batch rows
  | none => rows.mapM fun (occ, r) => store.acknowledge occ r

/-- Transport a `StoreM m` along a natural transformation `f : ∀ {α}, m α → n α`. -/
@[expose] def StoreM.map {m : Type → Type _} {n : Type → Type _} {Id Destination Payload Receipt : Type}
    (f : ∀ {α}, m α → n α) (store : StoreM m Id Destination Payload Receipt) :
    StoreM n Id Destination Payload Receipt where
  record occ := f (store.record occ)
  acknowledge occ receipt := f (store.acknowledge occ receipt)
  recordBatch? := store.recordBatch?.map fun b rows => f (b rows)
  acknowledgeBatch? := store.acknowledgeBatch?.map fun b rows => f (b rows)
  lookup id := f (store.lookup id)
  pending := f store.pending

/-- Reference representation of the immutable entry at each identity. -/
abbrev State (Id Destination Payload Receipt : Type) :=
  TwoStageLedger.Keyed.State Id (Binding Destination Payload) Receipt

/-- Effect-polymorphic delivery adapter parameterized by monad `m`. -/
structure ReceiverM (m : Type → Type u) (Id Destination Payload Receipt : Type) where
  /-- Deliver or recover evidence for the exact occurrence. -/
  deliver : Occurrence Id Destination Payload → m (Option Receipt)
  /-- Check that supplied receipt evidence establishes the required effect. -/
  verify : Occurrence Id Destination Payload → Receipt → m Bool

/-- A delivery adapter can supply evidence of an effect already performed
under the identity. A failed send or absent receipt leaves the effect
uncertain. If retries must have one effect, the destination enforces
idempotence or durable deduplication at that effect. A receiver shared by
several journals must keep their retry key namespaces distinct. -/
abbrev Receiver (Id Destination Payload Receipt : Type) :=
  ReceiverM IO Id Destination Payload Receipt

/-- Transport a `ReceiverM m` along a natural transformation `f : ∀ {α}, m α → n α`. -/
@[expose] def ReceiverM.map {m : Type → Type _} {n : Type → Type _} {Id Destination Payload Receipt : Type}
    (f : ∀ {α}, m α → n α) (receiver : ReceiverM m Id Destination Payload Receipt) :
    ReceiverM n Id Destination Payload Receipt where
  deliver occ := f (receiver.deliver occ)
  verify occ receipt := f (receiver.verify occ receipt)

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
@[expose] def attempt {Id Destination Payload Receipt : Type}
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

/-- Monad-polymorphic version of `attempt`. -/
@[expose] def attemptM {m : Type → Type _} [Monad m] {Id Destination Payload Receipt : Type}
    [DecidableEq Destination] [DecidableEq Payload]
    (store : StoreM m Id Destination Payload Receipt)
    (receiver : ReceiverM m Id Destination Payload Receipt)
    (occurrence : Occurrence Id Destination Payload) : m AttemptResult := do
  let some entry ← store.lookup occurrence.id | return .staleObservation
  if entry.binding ≠ occurrence.binding then return .staleObservation
  if entry.receipt.isSome then return .alreadyAcknowledged
  let some receipt ← receiver.deliver occurrence | return .noReceipt
  unless ← receiver.verify occurrence receipt do return .rejectedReceipt
  return .acknowledgement (← store.acknowledge occurrence receipt)

/-- `attempt` agrees definitionally with `attemptM`. -/
theorem attempt_eq_attemptM {Id Destination Payload Receipt : Type}
    [DecidableEq Destination] [DecidableEq Payload]
    (store : Store Id Destination Payload Receipt)
    (receiver : Receiver Id Destination Payload Receipt)
    (occurrence : Occurrence Id Destination Payload) :
    attempt store receiver occurrence = attemptM store receiver occurrence :=
  rfl

/-- Read the authoritative finite inventory, then attempt each row once in
hint order. An inventory error prevents every attempt. An individual I/O
failure leaves that effect uncertain and subsequent rows still run. A later
sweep reads the current inventory again. This sequential sweep requires
each per-row call to return or fail for later rows to make progress. -/
@[expose] def reconcile {Id Destination Payload Receipt : Type} [BEq Id]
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

/-- Monad-polymorphic sweep in a single monad `m` without exception catching. -/
@[expose] def reconcileM {m : Type → Type _} [Monad m]
    {Id Destination Payload Receipt : Type} [BEq Id]
    [DecidableEq Destination] [DecidableEq Payload]
    (store : StoreM m Id Destination Payload Receipt)
    (receiver : ReceiverM m Id Destination Payload Receipt) (hints : List Id) :
    m (List (Id × AttemptResult)) := do
  let inventory ← store.pending
  (prioritize hints inventory).mapM fun occurrence =>
    (occurrence.id, ·) <$> attemptM store receiver occurrence

/-- Monad-polymorphic sweep parameterized by an effect catcher `catchErr : m α → n (Except ε α)`. -/
@[expose] def sweepWithM {m : Type → Type _} {n : Type → Type _} [Monad m] [Monad n] {ε : Type}
    {Id Destination Payload Receipt : Type} [BEq Id]
    [DecidableEq Destination] [DecidableEq Payload]
    (catchErr : ∀ {α}, m α → n (Except ε α))
    (store : StoreM m Id Destination Payload Receipt)
    (receiver : ReceiverM m Id Destination Payload Receipt) (hints : List Id) :
    n (Except ε (List (Id × Except ε AttemptResult))) := do
  let inventory ← catchErr store.pending
  match inventory with
  | .error cause => return .error cause
  | .ok inventory =>
    return .ok (← (prioritize hints inventory).mapM fun occurrence =>
      (occurrence.id, ·) <$> catchErr (attemptM store receiver occurrence))

/-- `reconcile` agrees definitionally with `sweepWithM EIO.toBaseIO`. -/
theorem reconcile_eq_sweepWithM {Id Destination Payload Receipt : Type} [BEq Id]
    [DecidableEq Destination] [DecidableEq Payload]
    (store : Store Id Destination Payload Receipt)
    (receiver : Receiver Id Destination Payload Receipt) (hints : List Id) :
    reconcile store receiver hints =
      sweepWithM EIO.toBaseIO store receiver hints := by
  unfold reconcile sweepWithM
  congr 1; funext inventory
  cases inventory <;> rfl

end Hydra.Controller.Notifications
