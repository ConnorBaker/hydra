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

/-- Translate a `TwoStageLedger.Keyed.WriteResult` from `record` into a `Preparation`. -/
@[expose] public def Preparation.ofWriteResult :
    Keyed.WriteResult → Option GrantRecovery.Receipt → Preparation
  | .recorded, _ => .pending
  | .replayed, none => .pending
  | .replayed, some receipt => .settled receipt
  | .conflict, _ => .conflict
  | .unknown, _ => .conflict

/-- Translate a `TwoStageLedger.Keyed.WriteResult` from `acknowledge` into a `Settlement`. -/
@[expose] public def Settlement.ofWriteResult : Keyed.WriteResult → Settlement
  | .recorded | .replayed => .settled
  | .unknown => .unknown
  | .conflict => .conflict

/-- Pure `prepare` transition via `TwoStageLedger.Keyed.State.record`. -/
@[expose] public def Model.prepare {OperationId Claimant Descriptor : Type}
    [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    (state : Model OperationId Claimant Descriptor)
    (call : GrantProposal.Call OperationId Claimant Descriptor) :
    Preparation × Model OperationId Claimant Descriptor :=
  let key := (call.key, call.operation)
  let (res, next) := state.record key call.request
  let existingReceipt := (state key).bind Keyed.Entry.receipt
  (Preparation.ofWriteResult res existingReceipt, next)

/-- Pure `settle` transition via `TwoStageLedger.Keyed.State.acknowledge`. -/
@[expose] public def Model.settle {OperationId Claimant Descriptor : Type}
    [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    (state : Model OperationId Claimant Descriptor)
    (call : GrantProposal.Call OperationId Claimant Descriptor)
    (result : ReservedGrant.Result) :
    Settlement × Model OperationId Claimant Descriptor :=
  match result with
  | .grant (.recorded receipt) =>
    let (res, next) := state.acknowledge (call.key, call.operation) call.request receipt
    (Settlement.ofWriteResult res, next)
  | _ => (.notRecorded, state)

/-- Canonical SQL text representation of a recorded grant receipt shared by SQLite and PostgreSQL. -/
@[expose] public def encodeReceipt : GrantRecovery.Receipt → String
  | .granted assignment => toString assignment
  | .rejected => "rejected"

/-- Decode a canonical SQL receipt string written by `encodeReceipt`
(`"rejected"` or a canonical decimal assignment ID). -/
public def decodeReceipt (invalidMessage : String) (encoded : String) : IO GrantRecovery.Receipt := do
  if encoded == "rejected" then return .rejected
  match encoded.toNat? with
  | some assignment =>
    if toString assignment == encoded then return .granted assignment
    else throw (IO.userError invalidMessage)
  | none => throw (IO.userError invalidMessage)

/-- Classify a stored row read back after `INSERT ... ON CONFLICT DO NOTHING`. -/
@[expose] public def classifyPrepared {OperationId Claimant Descriptor : Type}
    [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    (call : GrantProposal.Call OperationId Claimant Descriptor) :
    GrantProposal.State OperationId Claimant Descriptor → IO Preparation
  | .pending stored => return if stored = call then .pending else .conflict
  | .settled stored receipt => return if stored = call then .settled receipt else .conflict
  | .unprepared => throw (IO.userError "prepared call missing from grant proposal journal")

/-- Classify a stored row read back after a SQLite/PostgreSQL `UPDATE` in `settle`. -/
@[expose] public def classifySettled {OperationId Claimant Descriptor : Type}
    [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    (call : GrantProposal.Call OperationId Claimant Descriptor)
    (receipt : GrantRecovery.Receipt) :
    GrantProposal.State OperationId Claimant Descriptor → Settlement
  | .unprepared => .unknown
  | .pending _ => .conflict
  | .settled stored prior =>
    if stored = call ∧ prior = receipt then .settled else .conflict

/-- Decode a newline-delimited pending-proposal query reply using `parseEntry`. -/
public def parsePendingRows {OperationId Claimant Descriptor : Type}
    (answer : String) (parseEntry : String → IO (GrantProposal.State OperationId Claimant Descriptor))
    (unexpected : String := "settled call returned by pending-proposal query") :
    IO (Array (GrantProposal.Call OperationId Claimant Descriptor)) := do
  if answer.isEmpty then return #[]
  (answer.splitOn "\n").toArray.mapM fun row => do
    let .pending call ← parseEntry row | throw (IO.userError unexpected)
    return call

/-- Assemble a `GrantProposal.State` from decoded SQL fields and an optional receipt string. -/
public def buildState {OperationId Claimant Descriptor : Type}
    (key : Key) (operation : OperationId) (claimant : Claimant)
    (expected : Option Nat) (descriptor : Descriptor)
    (receipt : Option String) (parseReceipt : String → IO GrantRecovery.Receipt) :
    IO (GrantProposal.State OperationId Claimant Descriptor) := do
  let call : GrantProposal.Call OperationId Claimant Descriptor :=
    ⟨key, operation, ⟨claimant, expected, descriptor⟩⟩
  match receipt with
  | none => return .pending call
  | some encoded => return .settled call (← parseReceipt encoded)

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
  /-- Whether an empty `prepareSql` reply maps to `.unprepared` (triggering
  `classifyPrepared`'s missing-row error) or is passed to `parseEntry`. -/
  emptyPrepareIsUnprepared : Bool := true

/-- Build a `Journal` from backend-specific SQL callbacks, sharing `prepare`
classification, empty-or-parse `lookup`, `pending` row decoding, and `settle`
`.notRecorded` short-circuiting and receipt encoding. -/
public def fromSqlBackend {OperationId Claimant Descriptor : Type}
    [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    (backend : SqlBackend OperationId Claimant Descriptor) :
    Journal OperationId Claimant Descriptor where
  prepare call := do
    let answer ← backend.prepareSql call
    let state ← if backend.emptyPrepareIsUnprepared && answer.isEmpty
      then pure .unprepared
      else backend.parseEntry answer
    classifyPrepared call state
  lookup key operation := do
    let answer ← backend.lookupSql key operation
    if answer.isEmpty then return .unprepared
    backend.parseEntry answer
  pending := do
    let answer ← backend.pendingSql
    parsePendingRows answer backend.parseEntry backend.unexpectedPendingMessage
  settle call result := do
    let .grant (.recorded receipt) := result | return .notRecorded
    backend.settleSql call receipt (encodeReceipt receipt)

end Hydra.Controller.GrantProposalJournal
