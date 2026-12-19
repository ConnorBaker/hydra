module

public import HydraCompletionApi.AuthorizedCompletion
public import HydraCompletionApi.Delivery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Delivery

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
public structure Record (Claimant Descriptor : Type*) where
  /-- The original immutable grant request. -/
  request : Request Claimant Descriptor
  /-- The receipt fixed by the original comparison. -/
  receipt : Receipt
  deriving DecidableEq, Repr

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
  records : Key × OperationId → Option (Record Claimant Descriptor)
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

/-- Committed delivery occurrences are identified by generation and grant operation. -/
public def occurrences (state : State OperationId Claimant Descriptor) :
    Set (Key × OperationId) :=
  { id | ∃ request assignment, state.records id = some ⟨request, .granted assignment⟩ }

/-- Authority selects the identities eligible for dispatch. A journal can
restrict these candidates to occurrences still awaiting acknowledgement. -/
public def eligibleDispatches (state : State OperationId Claimant Descriptor) :
    Set (Key × OperationId) :=
  { id | ∃ dispatch, state.pendingDispatch id.1 = some dispatch ∧ dispatch.operation = id.2 }

/-- The current dispatch identifies the eligible operation for its generation. -/
public theorem mem_eligibleDispatches_iff (state : State OperationId Claimant Descriptor)
    (key : Key) (operation : OperationId) :
    (key, operation) ∈ state.eligibleDispatches ↔
      ∃ dispatch, state.pendingDispatch key = some dispatch ∧ dispatch.operation = operation :=
  Iff.rfl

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

/-- Polling a successful current grant produces a durable occurrence identity. -/
public theorem pending_dispatch_occurred (state : State OperationId Claimant Descriptor) (key : Key)
    (dispatch : Dispatch OperationId Claimant Descriptor)
    (pending : state.pendingDispatch key = some dispatch) :
    (key, dispatch.operation) ∈ state.occurrences := by
  unfold pendingDispatch at pending
  split at pending
  · rename_i assignment operation record entry current
    split at pending
    · rename_i granted
      cases pending
      unfold currentRecord at current
      split at current
      · contradiction
      · simp at current
        obtain ⟨found, rfl⟩ := current
        refine ⟨record.request, assignment, ?_⟩
        cases record
        simp_all
    · contradiction
  · contradiction

/-- A currently eligible dispatch is a candidate exactly while its occurrence
awaits acknowledgement. Authority is checked again at the effect. -/
public theorem pending_dispatch_candidate_iff (state : State OperationId Claimant Descriptor)
    (journal : Hydra.Delivery.Journal (Key × OperationId)) (known : journal.occurred = state.occurrences)
    (key : Key) (dispatch : Dispatch OperationId Claimant Descriptor)
    (pending : state.pendingDispatch key = some dispatch) :
    (key, dispatch.operation) ∈ journal.candidates state.eligibleDispatches ↔
      (key, dispatch.operation) ∉ journal.acknowledged := by
  have occurred := pending_dispatch_occurred state key dispatch pending
  have eligible : (key, dispatch.operation) ∈ state.eligibleDispatches := ⟨dispatch, pending, rfl⟩
  change ((key, dispatch.operation) ∈ state.eligibleDispatches ∧
    (key, dispatch.operation) ∈ journal.occurred ∧
    (key, dispatch.operation) ∉ journal.acknowledged) ↔ _
  simp [eligible, known, occurred]

variable [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]

@[expose] public def remember (state : State OperationId Claimant Descriptor) (key : Key)
    (operation : OperationId) (request : Request Claimant Descriptor) :
    Receipt × State OperationId Claimant Descriptor :=
  let decision := state.authority.assign key request.expected
  let receipt := decision.1.elim .rejected .granted
  (receipt, {
    authority := decision.2
    records := Function.update state.records (key, operation) (some ⟨request, receipt⟩)
    latest := if decision.1.isSome then Function.update state.latest key (some operation)
      else state.latest
  })

/-- Observe the outcome of recovering a grant operation at the current state.
An empty result means the operation has no record at this observation.
A recorded receipt concerns the original comparison. Current assignment
authority is observed through the dispatch and resolution interfaces. -/
@[expose] public def lookupGrantReceipt (state : State OperationId Claimant Descriptor)
    (key : Key) (operation : OperationId) (request : Request Claimant Descriptor) : Option Result :=
  (state.records (key, operation)).map (fun record => record.classify request)

/-- A fresh call records its original answer. A prior call cannot overwrite that
record or make another comparison, even if the reservation has changed. -/
@[expose] public def grant (state : State OperationId Claimant Descriptor) (key : Key)
    (operation : OperationId) (request : Request Claimant Descriptor) :
    Result × State OperationId Claimant Descriptor :=
  match state.records (key, operation) with
  | none => (state.remember key operation request).map .recorded id
  | some record => (record.classify request, state)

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
  simp [grant, fresh, remember]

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

/-- Reservation, grant, and resolution are the durable transitions. -/
public inductive Step : State OperationId Claimant Descriptor → State OperationId Claimant Descriptor → Prop
  /-- Create or retain a reservation. -/
  | reserve (state : State OperationId Claimant Descriptor) (key : Key) : Step state (state.reserve key)
  /-- Request a grant or recover its original receipt. -/
  | grant (state : State OperationId Claimant Descriptor) (key : Key)
      (operation : OperationId) (request : Request Claimant Descriptor) :
    Step state (state.grant key operation request).2
  /-- Propose or replay a terminal decision. -/
  | resolve (state : State OperationId Claimant Descriptor) (key : Key)
      (claimant : Claimant) (assignment : Assignment) (outcome : Outcome) :
    Step state (state.resolve key claimant assignment outcome).2

private theorem grant_keeps_record (state : State OperationId Claimant Descriptor) (key : Key)
    (operation : OperationId) (request : Request Claimant Descriptor) {existing : Key × OperationId}
    {record : Record Claimant Descriptor} (recorded : state.records existing = some record) :
    (state.grant key operation request).2.records existing = some record := by
  unfold grant
  split
  · rename_i fresh
    have independent : existing ≠ (key, operation) := by
      intro same
      rw [same, fresh] at recorded
      contradiction
    simpa [remember, Function.update_of_ne independent] using recorded
  · exact recorded

private theorem Step.keeps_record {before after : State OperationId Claimant Descriptor}
    (step : Step before after) {op : Key × OperationId} {record : Record Claimant Descriptor}
    (recorded : before.records op = some record) : after.records op = some record := by
  cases step with
  | reserve => exact recorded
  | grant key operation request => exact grant_keeps_record before key operation request recorded
  | resolve key claimant assignment outcome =>
    unfold State.resolve
    split
    · exact recorded
    · split <;> exact recorded

/-- A receipt and its immutable request survive every subsequent finite history. -/
public theorem records_survive_steps {before after : State OperationId Claimant Descriptor}
    (steps : Relation.ReflTransGen Step before after) {op : Key × OperationId}
    {record : Record Claimant Descriptor} (recorded : before.records op = some record) :
    after.records op = some record := by
  induction steps with
  | refl => exact recorded
  | tail _ step ih => exact step.keeps_record ih

/-- A successful observation of an operation's classification survives every
subsequent finite history. -/
public theorem lookupGrantReceipt_survives_steps {before after : State OperationId Claimant Descriptor}
    (steps : Relation.ReflTransGen Step before after) (key : Key) (operation : OperationId)
    (request : Request Claimant Descriptor) {result : Result}
    (observed : before.lookupGrantReceipt key operation request = some result) :
    after.lookupGrantReceipt key operation request = some result := by
  cases stored : before.records (key, operation) with
  | none => simp [lookupGrantReceipt, stored] at observed
  | some record =>
    unfold lookupGrantReceipt at observed ⊢
    rw [records_survive_steps steps stored, ← stored]
    exact observed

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
  simp [grant, fresh, remember, granted, pendingDispatch, currentRecord, entry]

private theorem authority_resolve_assignment (authority : Authorized.State) (key other : Key)
    (assignment : Assignment) (outcome : Outcome) :
    ((authority.resolve key assignment outcome).2 other).assignment = (authority other).assignment := by
  cases atKey : authority key with
  | unknown => simp [Authorized.State.resolve, atKey]
  | pending current =>
    by_cases authorized : some assignment = current
    · subst current
      by_cases same : other = key
      · subst other
        simp [Authorized.State.resolve, atKey, Authorized.Entry.assignment]
      · simp [Authorized.State.resolve, atKey, Function.update_of_ne same]
    · simp [Authorized.State.resolve, atKey, authorized]
  | terminal assigned recorded =>
    by_cases same : assignment = assigned <;> simp [Authorized.State.resolve, atKey, same]

private theorem authority_reserve_assignment (authority : Authorized.State) (key other : Key) :
    ((authority.reserve key) other).assignment = (authority other).assignment := by
  cases atKey : authority key with
  | unknown =>
    by_cases same : other = key
    · subst other
      simp [Authorized.State.reserve, atKey, Authorized.Entry.assignment]
    · simp [Authorized.State.reserve, atKey, Function.update_of_ne same]
  | pending | terminal => simp [Authorized.State.reserve, atKey]

/-- Every assigned generation has a recoverable operation record for that assignment,
including after the generation becomes terminal. -/
public def Recoverable (state : State OperationId Claimant Descriptor) : Prop :=
  ∀ key assignment, (state.authority key).assignment = some assignment →
    ∃ operation request,
      state.latest key = some operation ∧
        state.records (key, operation) = some ⟨request, .granted assignment⟩

private theorem recoverable_grant (before : State OperationId Claimant Descriptor)
    (recoverable : before.Recoverable) (key : Key) (operation : OperationId)
    (request : Request Claimant Descriptor) : (before.grant key operation request).2.Recoverable := by
  cases existing : before.records (key, operation) with
  | some record =>
    have unchanged : (before.grant key operation request).2 = before := by
      simp [grant, existing]
    rw [unchanged]
    exact recoverable
  | none =>
    intro other assignment assigned
    by_cases same : other = key
    · subst other
      cases decision : (before.authority.assign key request.expected).1 with
      | none =>
        have sameEntry := authority_assign_entry before.authority key key request.expected
        simp [decision] at sameEntry
        have assignedBefore : (before.authority key).assignment = some assignment := by
          simpa [grant, existing, remember, sameEntry] using assigned
        obtain ⟨oldOperation, oldRequest, latest, recorded⟩ := recoverable key assignment assignedBefore
        exact ⟨oldOperation, oldRequest, by simp [grant, existing, remember, decision, latest],
          grant_keeps_record before key operation request recorded⟩
      | some granted =>
        have newEntry := authority_assign_entry before.authority key key request.expected
        simp [decision] at newEntry
        have sameAssignment : granted = assignment := by
          simpa [grant, existing, remember, newEntry, Authorized.Entry.assignment] using assigned
        subst assignment
        exact ⟨operation, request, by simp [grant, existing, remember, decision],
          by simp [grant, existing, remember, decision]⟩
    · have sameEntry := authority_assign_entry before.authority key other request.expected
      simp [same] at sameEntry
      have assignedBefore : (before.authority other).assignment = some assignment := by
        simpa [grant, existing, remember, sameEntry] using assigned
      obtain ⟨oldOperation, oldRequest, latest, recorded⟩ := recoverable other assignment assignedBefore
      refine ⟨oldOperation, oldRequest, ?_, grant_keeps_record before key operation request recorded⟩
      cases decision : (before.authority.assign key request.expected).1 with
      | none => simp [grant, existing, remember, decision, latest]
      | some => simp [grant, existing, remember, decision, Function.update_of_ne same, latest]

private theorem Step.recoverable {before after : State OperationId Claimant Descriptor}
    (step : Step before after) (recoverable : before.Recoverable) : after.Recoverable := by
  cases step with
  | reserve target =>
    intro key assignment assigned
    exact recoverable key assignment (by
      simpa [State.reserve, authority_reserve_assignment] using assigned)
  | grant key operation request => exact recoverable_grant before recoverable key operation request
  | resolve target claimant assigned outcome =>
    unfold State.resolve
    split
    · exact recoverable
    · split
      · intro key assignment current
        exact recoverable key assignment (by simpa [authority_resolve_assignment] using current)
      · exact recoverable

omit [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor] in
private theorem recoverable_empty : (empty : State OperationId Claimant Descriptor).Recoverable := by
  intro key assignment impossible
  simp [empty, Authorized.State.empty, Authorized.Entry.assignment] at impossible

private theorem recoverable_of_steps {state : State OperationId Claimant Descriptor}
    (steps : Relation.ReflTransGen Step empty state) : state.Recoverable := by
  induction steps with
  | refl => exact recoverable_empty
  | tail _ step ih => exact step.recoverable ih

/-- After any finite history from empty, a current pending assignment has a
dispatch derived from its original operation receipt. -/
public theorem pending_dispatch_of_steps {state : State OperationId Claimant Descriptor}
    (steps : Relation.ReflTransGen Step empty state) (key : Key) (assignment : Assignment)
    (pending : state.authority key = .pending (some assignment)) :
    ∃ operation request,
      state.records (key, operation) = some ⟨request, .granted assignment⟩ ∧
      state.pendingDispatch key = some ⟨operation, request.claimant, assignment, request.descriptor⟩ := by
  obtain ⟨operation, request, latest, recorded⟩ := recoverable_of_steps steps key assignment (by
    simp [pending, Authorized.Entry.assignment])
  exact ⟨operation, request, recorded, by simp [pendingDispatch, pending, currentRecord, latest, recorded]⟩

private theorem Step.authority_steps {before after : State OperationId Claimant Descriptor}
    (step : Step before after) :
    Relation.ReflTransGen Authorized.State.Step before.authority after.authority := by
  cases step with
  | reserve key => exact .single (.reserve before.authority key)
  | grant key operation request =>
    unfold State.grant
    split
    · exact .single (.assign before.authority key request.expected)
    · exact .refl
  | resolve key claimant assignment outcome =>
    unfold State.resolve
    split
    · exact .refl
    · split
      · exact .single (.resolve before.authority key assignment outcome)
      · exact .refl

/-- A finite history projects to a finite authority history, omitting steps
whose effect is only to read or reject a recorded operation. -/
public theorem authority_steps {before after : State OperationId Claimant Descriptor}
    (steps : Relation.ReflTransGen Step before after) :
    Relation.ReflTransGen Authorized.State.Step before.authority after.authority := by
  induction steps with
  | refl => exact .refl
  | tail _ step ih => exact ih.trans step.authority_steps

/-- A superseded worker can recover its original successful receipt without
regaining the ability to commit a terminal decision. -/
public theorem replay_superseded {before after : State OperationId Claimant Descriptor}
    (steps : Relation.ReflTransGen Step before after) (key : Key) (operation : OperationId)
    (request : Request Claimant Descriptor) (outcome : Outcome) {old newer : Assignment}
    (recorded : before.records (key, operation) = some ⟨request, .granted old⟩)
    (assigned : (before.authority key).assignment = some newer) (superseded : old < newer) :
    after.grant key operation request = (.recorded (.granted old), after) ∧
    after.resolve key request.claimant old outcome = (.stale, after) := by
  refine ⟨replay after key operation request (.granted old) (records_survive_steps steps recorded), ?_⟩
  have stale := Authorized.State.stale_through_steps (authority_steps steps) key assigned superseded outcome
  cases entry : after.authority key with
  | unknown => simp [Authorized.State.resolve, entry] at stale
  | pending | terminal =>
    simp only [resolve, entry]
    split
    · rw [stale]
      rfl
    · rfl

end State

end Hydra.Completion.GrantRecovery
