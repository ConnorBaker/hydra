module

public import HydraCompletionApi.AuthorizedCompletion
public import HydraFoundationAlgebras.WithReceipts
import all HydraCompletionApi.AuthorizedCompletion

/-!
# Recoverable assignment grants

A caller that loses a grant response can repeat the same operation. The request
generation and operation identity identify the record. The record binds a
claimant, the expected assignment, a dispatch descriptor, and the original
receipt, including a refused comparison. A grant commits the assignment and its
recoverable dispatch information together.

The operation receipt is historical evidence. Current authority determines
whether it still permits a terminal decision or makes a dispatch eligible. The
claimant argument denotes the identity established by the enclosing protocol.
Delivery acknowledgement and authorization at the destination are independent
of polling for currently eligible work.
-/

namespace Hydra.Completion.GrantRecovery

open Authorized (Assignment)
open Hydra.Semantics

/-- The immutable description of one claimant's requested grant. -/
public structure Request (Claimant Descriptor : Type*) where
  /-- The identity established for the caller by the enclosing protocol. -/
  claimant : Claimant
  /-- The current assignment that the caller expects to replace, if any. -/
  expected : Option Assignment
  /-- The information the caller supplied for a later dispatch. -/
  descriptor : Descriptor
  deriving Repr

public instance {Claimant Descriptor : Type*} [DecidableEq Claimant] [DecidableEq Descriptor] :
    DecidableEq (Request Claimant Descriptor)
  | ⟨c₁, e₁, d₁⟩, ⟨c₂, e₂, d₂⟩ =>
    if hc : c₁ = c₂ then
      if he : e₁ = e₂ then
        if hd : d₁ = d₂ then isTrue (by subst hc he hd; rfl)
        else isFalse (by intro h; cases h; exact hd rfl)
      else isFalse (by intro h; cases h; exact he rfl)
    else isFalse (by intro h; cases h; exact hc rfl)

/-- The durable answer to the first use of an operation identity. -/
public inductive Receipt where
  /-- The original comparison granted this assignment. -/
  | granted (assignment : Assignment)
  /-- The original comparison did not grant an assignment. -/
  | rejected
  deriving BEq, ReflBEq, LawfulBEq, Repr

public instance : DecidableEq Receipt
  | .granted a, .granted b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse (by intro h'; cases h'; exact h rfl)
  | .rejected, .rejected => isTrue rfl
  | .granted _, .rejected | .rejected, .granted _ => isFalse (by intro h; cases h)

/-- The receipt can only be recovered by its claimant with the original request. -/
public inductive Result where
  /-- The original receipt for this claimant and request. -/
  | recorded (receipt : Receipt)
  /-- The claimant reused the identity with a different request. -/
  | conflict
  /-- The recorded operation belongs to a different claimant. -/
  | claimantMismatch
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

/-- The association retained for an operation, including a rejected comparison. -/
public abbrev Record (Claimant Descriptor : Type*) :=
  WithReceipts.Record (Request Claimant Descriptor) Receipt

@[expose] public def Record.classify {Claimant Descriptor : Type*} [DecidableEq Claimant] [DecidableEq Descriptor]
    (record : Record Claimant Descriptor) (request : Request Claimant Descriptor) : Result :=
  if request.claimant ≠ record.request.claimant then .claimantMismatch
  else if request = record.request then .recorded record.receipt
  else .conflict

/-- The immutable information needed to submit an eligible assignment. -/
public structure Dispatch (OperationId Claimant Descriptor : Type*) where
  /-- The operation that produced the grant for this request generation. -/
  operation : OperationId
  /-- The claimant bound to the assignment. -/
  claimant : Claimant
  /-- The assignment authorizing the current dispatch. -/
  assignment : Assignment
  /-- The descriptor fixed by the original grant. -/
  descriptor : Descriptor
  deriving DecidableEq, Repr

/-- Authority, original grant decisions, and the most recent successful operation
for each generation. The latter indexes into the same records used for replay. -/
public structure State (OperationId Claimant Descriptor : Type*) where
  /-- Current assignment and resolution authority for each generation. -/
  authority : Authorized.State
  /-- Immutable grant records scoped by request generation and operation identity. -/
  records : WithReceipts.Map (Key × OperationId) (Request Claimant Descriptor) Receipt
  /-- The operation identity of each generation's latest successful grant. -/
  latest : Key → Option OperationId

namespace State

variable {OperationId Claimant Descriptor : Type*}

/-- The initial state has no reservations, grants, or operation receipts. -/
@[expose] public def empty : State OperationId Claimant Descriptor :=
  ⟨Authorized.State.empty, fun _ => none, fun _ => none⟩

/-- Reserve a generation through the completion interface. -/
@[expose] public def reserve (state : State OperationId Claimant Descriptor) (key : Key) :
    State OperationId Claimant Descriptor :=
  { state with authority := state.authority.reserve key }

@[expose] public def currentRecord (state : State OperationId Claimant Descriptor) (key : Key) :
    Option (OperationId × Record Claimant Descriptor) :=
  match state.latest key with
  | none => none
  | some operation => (state.records (key, operation)).map (operation, ·)

/-- The original descriptor of a successful grant that still has pending authority. -/
@[expose] public def pendingDispatch (state : State OperationId Claimant Descriptor) (key : Key) :
    Option (Dispatch OperationId Claimant Descriptor) :=
  match state.authority key, state.currentRecord key with
  | .pending (some assignment), some (operation, record) =>
    if record.receipt = .granted assignment then
      some ⟨operation, record.request.claimant, assignment, record.request.descriptor⟩
    else none
  | _, _ => none

/-- A dispatch carries the assignment that is pending at the observation. -/
public theorem pending_dispatch_authority (state : State OperationId Claimant Descriptor) (key : Key)
    {dispatch : Dispatch OperationId Claimant Descriptor}
    (found : state.pendingDispatch key = some dispatch) :
    state.authority key = .pending (some dispatch.assignment) := by
  unfold pendingDispatch at found
  split at found
  · rename_i assignment operation record pending current
    split at found
    · cases found
      exact pending
    · contradiction
  · contradiction

variable [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]

@[expose] public def remember (state : State OperationId Claimant Descriptor) (key : Key)
    (operation : OperationId) (request : Request Claimant Descriptor) :
    Receipt × State OperationId Claimant Descriptor :=
  let decision := state.authority.assign key request.expected
  let receipt := decision.1.elim .rejected .granted
  (receipt, {
    authority := decision.2
    records := WithReceipts.updateKey state.records (key, operation) (some ⟨request, receipt⟩)
    latest := if decision.1.isSome then fun other => if other = key then some operation else state.latest other
      else state.latest
  })

/-- Observe the outcome of recovering a grant operation at the current state.
An empty result means the operation has no record at this observation.
A recorded receipt concerns the original comparison. Current assignment
authority is observed through the dispatch and resolution interfaces. -/
@[expose] public def lookupGrantReceipt (state : State OperationId Claimant Descriptor)
    (key : Key) (operation : OperationId) (request : Request Claimant Descriptor) : Option Result :=
  (state.records (key, operation)).map (fun record => Record.classify record request)

/-- A fresh call records its original answer. A prior call cannot overwrite that
record or make another comparison, even if the reservation has changed. -/
@[expose] public def grant (state : State OperationId Claimant Descriptor) (key : Key)
    (operation : OperationId) (request : Request Claimant Descriptor) :
    Result × State OperationId Claimant Descriptor :=
  match state.records (key, operation) with
  | none => (state.remember key operation request).map .recorded id
  | some record => (Record.classify record request, state)

omit [DecidableEq OperationId] in
/-- An absent lookup observes the absence of a record for this operation. -/
public theorem lookupGrantReceipt_eq_none_iff (state : State OperationId Claimant Descriptor)
    (key : Key) (operation : OperationId) (request : Request Claimant Descriptor) :
    state.lookupGrantReceipt key operation request = none ↔
      state.records (key, operation) = none := by
  cases observed : state.records (key, operation) <;> simp [lookupGrantReceipt, observed]

omit [DecidableEq OperationId] in
/-- An exact request observes the receipt stored for it. -/
public theorem lookupGrantReceipt_recorded (state : State OperationId Claimant Descriptor)
    (key : Key) (operation : OperationId) (request : Request Claimant Descriptor) (receipt : Receipt)
    (stored : state.records (key, operation) = some ⟨request, receipt⟩) :
    state.lookupGrantReceipt key operation request = some (.recorded receipt) := by
  simp [lookupGrantReceipt, stored, Record.classify]

/-- A known operation has the same lookup and replay result. A replay of that
operation leaves the state unchanged. -/
public theorem lookupGrantReceipt_agrees_with_replay (state : State OperationId Claimant Descriptor)
    (key : Key) (operation : OperationId) (request : Request Claimant Descriptor) {result : Result}
    (observed : state.lookupGrantReceipt key operation request = some result) :
    state.grant key operation request = (result, state) := by
  cases stored : state.records (key, operation) with
  | none => simp [lookupGrantReceipt, stored] at observed
  | some record =>
    simp only [lookupGrantReceipt, stored, Option.map_some, Option.some.injEq] at observed
    simp [grant, stored, observed]

/-- A worker must authenticate as the bound claimant and hold current assignment
authority. The historical record binds the claimant for terminal retries. -/
@[expose] public def resolve (state : State OperationId Claimant Descriptor) (key : Key)
    (claimant : Claimant) (assignment : Assignment) (outcome : Outcome) :
    Authorized.ResolveResult × State OperationId Claimant Descriptor :=
  match state.authority key with
  | .unknown => (.unknown, state)
  | _ =>
    if (state.currentRecord key).map (fun (_, record) => (record.request.claimant, record.receipt)) =
        some (claimant, .granted assignment) then
      (state.authority.resolve key assignment outcome).map id
        (fun authority => { state with authority := authority })
    else (.stale, state)

/-- On first use the receipt and authority state agree with compare-and-assign. -/
public theorem fresh_grant_refines (state : State OperationId Claimant Descriptor) (key : Key)
    (operation : OperationId) (request : Request Claimant Descriptor)
    (fresh : state.records (key, operation) = none) :
    let assigned := state.authority.assign key request.expected
    let granted := state.grant key operation request
    (granted.1, granted.2.authority) = (.recorded (assigned.1.elim .rejected .granted), assigned.2) := by
  simp [grant, fresh, remember]

/-- A fresh operation durably records the exact request and its first
comparison result, including a refused comparison. -/
public theorem fresh_grant_record (state : State OperationId Claimant Descriptor) (key : Key)
    (operation : OperationId) (request : Request Claimant Descriptor)
    (fresh : state.records (key, operation) = none) :
    (state.grant key operation request).2.records (key, operation) =
      some ⟨request, (state.authority.assign key request.expected).1.elim .rejected .granted⟩ := by
  simp [grant, fresh, remember, WithReceipts.updateKey]

/-- An absent receipt leaves a fresh operation able to grant work. When the
assignment comparison succeeds, the granted receipt becomes observable. -/
public theorem lookupGrantReceipt_new_grant (state : State OperationId Claimant Descriptor)
    (key : Key) (operation : OperationId) (request : Request Claimant Descriptor) (assignment : Assignment)
    (missing : state.lookupGrantReceipt key operation request = none)
    (assigned : (state.authority.assign key request.expected).1 = some assignment) :
    let committed := state.grant key operation request
    committed.1 = .recorded (.granted assignment) ∧
      committed.2.lookupGrantReceipt key operation request = some (.recorded (.granted assignment)) := by
  have fresh := (state.lookupGrantReceipt_eq_none_iff key operation request).mp missing
  have receipt := congrArg Prod.fst (state.fresh_grant_refines key operation request fresh)
  have stored := state.fresh_grant_record key operation request fresh
  simp only [assigned, Option.elim_some] at receipt stored
  exact ⟨receipt,
    (state.grant key operation request).2.lookupGrantReceipt_recorded key operation request
      (.granted assignment) stored⟩

/-- The same claimant and request recover the original receipt without a transition. -/
public theorem replay (state : State OperationId Claimant Descriptor) (key : Key)
    (operation : OperationId) (request : Request Claimant Descriptor) (receipt : Receipt)
    (recorded : state.records (key, operation) = some ⟨request, receipt⟩) :
    state.grant key operation request = (.recorded receipt, state) := by
  simp [grant, recorded, Record.classify]

/-- The owner cannot reuse an operation identity with a different expectation or descriptor. -/
public theorem conflict (state : State OperationId Claimant Descriptor) (key : Key)
    (operation : OperationId) {request : Request Claimant Descriptor} {record : Record Claimant Descriptor}
    (recorded : state.records (key, operation) = some record)
    (sameClaimant : request.claimant = record.request.claimant) (different : request ≠ record.request) :
    state.grant key operation request = (.conflict, state) := by
  simp [grant, recorded, Record.classify, sameClaimant, different]

/-- A different claimant cannot turn a recorded operation into its own receipt. -/
public theorem claimant_mismatch (state : State OperationId Claimant Descriptor) (key : Key)
    (operation : OperationId) {request : Request Claimant Descriptor} {record : Record Claimant Descriptor}
    (recorded : state.records (key, operation) = some record)
    (different : request.claimant ≠ record.request.claimant) :
    state.grant key operation request = (.claimantMismatch, state) := by
  simp [grant, recorded, Record.classify, different]

private theorem authority_assign_entry (authority : Authorized.State) (key other : Key)
    (expected : Option Assignment) :
    let decision := authority.assign key expected
    decision.2 other = if other = key then
      decision.1.elim (authority other) (fun assignment => .pending (some assignment))
      else authority other := by
  cases atKey : authority key with
  | unknown | terminal => simp [Authorized.State.assign, atKey]
  | pending current =>
    by_cases agrees : expected = current
    · by_cases same : other = key
      · subst other
        simp [Authorized.State.assign, atKey, agrees]
      · simp [Authorized.State.assign, atKey, agrees, same]
    · simp [Authorized.State.assign, atKey, agrees]

/-- The successful fresh grant leaves the operation and its original descriptor
available together with the very assignment returned to the claimant. -/
public theorem fresh_grant_dispatch (state : State OperationId Claimant Descriptor) (key : Key)
    (operation : OperationId) (request : Request Claimant Descriptor) (assignment : Assignment)
    (fresh : state.records (key, operation) = none)
    (granted : (state.authority.assign key request.expected).1 = some assignment) :
    (state.grant key operation request).2.pendingDispatch key =
      some ⟨operation, request.claimant, assignment, request.descriptor⟩ := by
  have entry := authority_assign_entry state.authority key key request.expected
  simp [granted] at entry
  simp [grant, fresh, remember, WithReceipts.updateKey, granted, pendingDispatch, currentRecord, entry]

end State

end Hydra.Completion.GrantRecovery
