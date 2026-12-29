module

public import HydraAuthority.GrantProposal
public import HydraFoundationAlgebras.TwoStageLedger
public import Init.System.IO

/-! Durable observations of the caller's grant operations in one configured
scope. A caller prepares an exact submission before sending it and can recover
that submission after losing its process-local state. -/

namespace Hydra.Controller.GrantProposalJournal

open Hydra.Completion
open Hydra.Semantics.TwoStageLedger

/-- The committed observation of a prepare, including its exact replay. -/
public inductive Preparation where
  /-- This exact call is prepared and has no locally known receipt. -/
  | pending
  /-- The exact call was already settled with this recorded receipt. -/
  | settled (receipt : GrantRecovery.Receipt)
  /-- The generation and operation identify a different prepared call. -/
  | conflict
  deriving DecidableEq, Repr

/-- The observation of an attempt to record an authoritative reply. -/
public inductive Settlement where
  /-- The exact call and receipt are now both known, including on replay. -/
  | settled
  /-- No preparation exists for the generation and operation. -/
  | unknown
  /-- The call or a previously recorded receipt differs. -/
  | conflict
  /-- This reply contains no recorded comparison for the submitted call. -/
  | notRecorded
  deriving DecidableEq, Repr

/-- Canonical pure ledger state for grant proposals, backed by `TwoStageLedger.Keyed`. -/
public abbrev Model (OperationId Claimant Descriptor : Type) :=
  Keyed.State (Key × OperationId) (GrantRecovery.Request Claimant Descriptor) GrantRecovery.Receipt

section
variable {OperationId Claimant Descriptor : Type}
local notation "Call" => GrantProposal.Call OperationId Claimant Descriptor
local notation "State" => GrantProposal.State OperationId Claimant Descriptor

variable [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]

/-- The disposition of an exact stored call, shared by preparation and
recovery. Absence is a read result but never a successful preparation. -/
@[expose, inline] public def Preparation.observe (call : Call) : State → Option Preparation
  | .unprepared => none
  | .pending stored => some (if stored = call then .pending else .conflict)
  | .settled stored receipt => some (if stored = call then .settled receipt else .conflict)

/-- Only replay of a matching binding needs the historical receipt. -/
@[expose] public def Model.prepare (state : Model OperationId Claimant Descriptor) (call : Call) :
    Preparation × Model OperationId Claimant Descriptor :=
  let key := (call.key, call.operation)
  let (outcome, next) := state.record key call.request
  let answer : Preparation := match outcome with
    | .recorded => .pending
    | .replayed => ((state key).bind Keyed.Entry.receipt).elim .pending .settled
    | .conflict | .unknown => .conflict
  (answer, next)

/-- Pure `settle` transition via `TwoStageLedger.Keyed.State.acknowledge`. -/
@[expose] public def Model.settle (state : Model OperationId Claimant Descriptor) (call : Call)
    (result : ReservedGrant.Result) : Settlement × Model OperationId Claimant Descriptor :=
  match result with
  | .grant (.recorded receipt) =>
    let (res, next) := state.acknowledge (call.key, call.operation) call.request receipt
    let answer : Settlement := match res with
      | .recorded | .replayed => .settled
      | .unknown => .unknown
      | .conflict => .conflict
    (answer, next)
  | _ => (.notRecorded, state)

/-- A settlement readback must match the full call and receipt. -/
@[expose] public def classifySettled (call : Call) (receipt : GrantRecovery.Receipt) : State → Settlement
  | .unprepared => .unknown
  | .pending _ => .conflict
  | .settled stored prior => if stored = call ∧ prior = receipt then .settled else .conflict

end

/-- Canonical SQL text representation of a recorded grant receipt shared by SQLite and PostgreSQL. -/
@[expose] public def encodeReceipt : GrantRecovery.Receipt → String
  | .granted assignment => toString assignment
  | .rejected => "rejected"

/-- Decode the four identifiers in order before interpreting the optional
receipt. Adapters supply their identifier codec and canonical natural parser. -/
public def decodeEntry {Field : Type} (decode : Field → IO UInt64) (request generation operation claimant : Field)
    (expected : Option Nat) (descriptor : String) (receipt : Option String) (assignment : String → IO Nat) :
    IO (GrantProposal.State UInt64 UInt64 String) := do
  let call : GrantProposal.Call UInt64 UInt64 String :=
    ⟨⟨← decode request, ← decode generation⟩, ← decode operation, ⟨← decode claimant, expected, descriptor⟩⟩
  let some encoded := receipt | return .pending call
  if encoded == "rejected" then return .settled call .rejected
  return .settled call (.granted (← assignment encoded))

/-- A caller journal for exact grant recovery. The scope and operation
identities are supplied by the caller. Write errors can leave the local
commit uncertain, and an exact retry recovers the committed observation.
Journal entries say whether a receipt is known, independently of current
dispatch authority. -/
public structure Journal (OperationId Claimant Descriptor : Type) where
  /-- Atomically bind a fresh call or recover the disposition of its exact
  preparation. A different call at the same generation and operation conflicts. -/
  prepare : GrantProposal.Call OperationId Claimant Descriptor → IO Preparation
  /-- Recover the original call and any known receipt at one identity. -/
  lookup : Key → OperationId → IO (GrantProposal.State OperationId Claimant Descriptor)
  /-- Read the entire configured scope's pending calls from one committed view. -/
  pending : IO (Array (GrantProposal.Call OperationId Claimant Descriptor))
  /-- Settle an exact prepared call only with a recorded receipt. The calling
  protocol authenticates the authority and associates its reply with this call.
  Reservation refusal, a conflicting grant request, and claimant mismatch
  leave the journal unchanged. -/
  settle : GrantProposal.Call OperationId Claimant Descriptor → ReservedGrant.Result →
    IO Settlement

/-- Backend-specific SQL execution callbacks for a `Journal` whose rows are
serialized as single-line strings and parsed by `parseEntry`. -/
public structure SqlBackend (OperationId Claimant Descriptor : Type) where
  /-- Execute `prepare` (`INSERT ... ON CONFLICT DO NOTHING; SELECT ...`)
  and return the resulting serialized row. -/
  prepareSql : GrantProposal.Call OperationId Claimant Descriptor → IO String
  /-- Execute `lookup` and return the serialized row, or `""` when absent. -/
  lookupSql : Key → OperationId → IO String
  /-- Execute `pending` and return newline-delimited serialized rows. -/
  pendingSql : IO String
  /-- Execute `settle` for a recorded receipt (already encoded with
  `encodeReceipt`) and return the observed `Settlement`. -/
  settleSql : GrantProposal.Call OperationId Claimant Descriptor → GrantRecovery.Receipt →
    String → IO Settlement
  /-- Decode one serialized row returned by `prepareSql`, `lookupSql`, or `pendingSql`. -/
  parseEntry : String → IO (GrantProposal.State OperationId Claimant Descriptor)
  /-- Error message thrown when `pendingSql` returns a settled row. -/
  unexpectedPendingMessage : String := "settled call returned by pending-proposal query"
  /-- Treat an empty prepare as a missing row or pass it to the backend decoder. -/
  emptyPrepareIsUnprepared : Bool := true

/-- Keep pending rows in transport order and stop decoding at the first
bad row, without materializing a second collection of serialized entries. -/
public def fromSqlBackend {OperationId Claimant Descriptor : Type}
    [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    (backend : SqlBackend OperationId Claimant Descriptor) : Journal OperationId Claimant Descriptor where
  prepare call := do
    let answer ← backend.prepareSql call
    let state ← if backend.emptyPrepareIsUnprepared && answer.isEmpty then pure .unprepared
      else backend.parseEntry answer
    let some result := Preparation.observe call state
      | throw (IO.userError "prepared call missing from grant proposal journal")
    return result
  lookup key operation := do
    let answer ← backend.lookupSql key operation
    if answer.isEmpty then return .unprepared
    backend.parseEntry answer
  pending := do
    let answer ← backend.pendingSql
    if answer.isEmpty then return #[]
    let mut calls := #[]
    for row in answer.split '\n' do
      let .pending call ← backend.parseEntry row.copy | throw (IO.userError backend.unexpectedPendingMessage)
      calls := calls.push call
    return calls
  settle call result := do
    let .grant (.recorded receipt) := result | return .notRecorded
    backend.settleSql call receipt (encodeReceipt receipt)

end Hydra.Controller.GrantProposalJournal
