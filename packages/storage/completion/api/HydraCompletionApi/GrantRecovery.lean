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
  deriving DecidableEq, Repr

/-- The durable answer to the first use of an operation identity. -/
public inductive Receipt where
  /-- The original comparison granted this assignment. -/
  | granted (assignment : Assignment)
  /-- The original comparison did not grant an assignment. -/
  | rejected
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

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

/-- Check the claimant first. With that equality in hand only expectation
and descriptor remain to decide equality of the entire request. -/
@[expose] public def Record.classify {Claimant Descriptor : Type*} [DecidableEq Claimant] [DecidableEq Descriptor]
    (record : Record Claimant Descriptor) (request : Request Claimant Descriptor) : Result :=
  if same : request.claimant = record.request.claimant then
    letI : Decidable (request = record.request) := decidable_of_iff
      (request.expected = record.request.expected ∧ request.descriptor = record.request.descriptor)
      ((and_iff_right same).symm.trans (Request.mk.injEq ..).symm.to_iff)
    if request = record.request then .recorded record.receipt else .conflict
  else .claimantMismatch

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
for each generation, parameterized over the terminal outcome type. The latter
indexes into the same records used for replay. -/
public structure State (OperationId Claimant Descriptor : Type*)
    (Outcome : Type* := by exact Hydra.Completion.Outcome) where
  /-- Current assignment and resolution authority for each generation. -/
  authority : Authorized.State Outcome
  /-- Immutable grant records scoped by request generation and operation identity. -/
  records : WithReceipts.Map (Key × OperationId) (Request Claimant Descriptor) Receipt
  /-- The operation identity of each generation's latest successful grant. -/
  latest : Key → Option OperationId

namespace State

variable {OperationId Claimant Descriptor Outcome : Type*}

/-- Observe the exact decision without exposing assignment turnover or grant receipts. -/
@[expose] public def read (s : State OperationId Claimant Descriptor Outcome) (key : Key) :
    Observation Outcome := s.authority.read key

/-- Functorial projection on the terminal outcomes recorded in the authority. -/
@[expose] public def map {Outcome' : Type*} (f : Outcome → Outcome')
    (s : State OperationId Claimant Descriptor Outcome) :
    State OperationId Claimant Descriptor Outcome' :=
  { s with authority := s.authority.map f }

/-- Forgetting distinctions between outcomes commutes with observing a generation. -/
public theorem read_map {Outcome' : Type*} (f : Outcome → Outcome')
    (s : State OperationId Claimant Descriptor Outcome) (key : Key) :
    (s.map f).read key = (s.read key).map f := by
  change ((s.authority key).map f).observe = (s.authority key).observe.map f
  cases s.authority key <;> rfl

/-- The initial state has no reservations, grants, or operation receipts. -/
@[expose] public def empty : State OperationId Claimant Descriptor Outcome :=
  ⟨Authorized.State.empty, fun _ => none, fun _ => none⟩

/-- Reserve a generation through the completion interface. -/
@[expose] public def reserve (state : State OperationId Claimant Descriptor Outcome) (key : Key) :
    State OperationId Claimant Descriptor Outcome :=
  { state with authority := state.authority.reserve key }

/-- Mapping outcomes commutes with reservation. -/
public theorem map_reserve {Outcome' : Type*} (f : Outcome → Outcome')
    (state : State OperationId Claimant Descriptor Outcome) (key : Key) :
    (state.reserve key).map f = (state.map f).reserve key := by
  simp [map, reserve, Authorized.State.map_reserve]

/-- Keep the operation and full request together until projecting a dispatch
or checking a guard. The join alone does not establish current authority. -/
@[expose, inline] public def currentRecord (state : State OperationId Claimant Descriptor Outcome)
    (key : Key) : Option (OperationId × Record Claimant Descriptor) :=
  match state.latest key with
  | none => none
  | some operation => (state.records (key, operation)).map (operation, ·)

/-- Match the receipt against the assignment from the selected authority
phase. A stale row cannot authorize that phase, even off reachable paths. -/
@[expose, inline, simp] public def dispatchAt (assignment : Assignment) :
    Option (OperationId × Record Claimant Descriptor) → Option (Dispatch OperationId Claimant Descriptor)
  | some (op, ⟨req, .granted stamp⟩) =>
    if stamp = assignment then some ⟨op, req.claimant, assignment, req.descriptor⟩ else none
  | none | some (_, ⟨_, .rejected⟩) => none

/-- The original descriptor of a successful grant that still has pending authority. -/
@[expose] public def pendingDispatch (state : State OperationId Claimant Descriptor Outcome)
    (key : Key) : Option (Dispatch OperationId Claimant Descriptor) :=
  match state.authority key with
  | .pending (some a) => dispatchAt a (state.currentRecord key)
  | _ => none

section Pending

variable {Op Claimant Work Decision : Type*} {s : State Op Claimant Work Decision} {k : Key} {d : Dispatch Op Claimant Work}

public theorem currentRecord_eq_some {op : Op} {row : Record Claimant Work} :
    s.currentRecord k = some (op, row) ↔ s.latest k = some op ∧ s.records (k, op) = some row := by
  cases latest : s.latest k <;> simp [currentRecord, latest, Option.map_eq_some_iff]
  grind

/-- Dispatch eligibility identifies the current operation and its exact original terms. -/
public theorem pending_iff_record :
    s.pendingDispatch k = some d ↔ s.authority k = .pending (some d.assignment) ∧
      s.latest k = some d.operation ∧ ∃ expected, s.records (k, d.operation) =
        some ⟨⟨d.claimant, expected, d.descriptor⟩, .granted d.assignment⟩ := by
  constructor
  · intro current; unfold pendingDispatch dispatchAt at current
    split at current; swap; contradiction
    rename_i auth; split at current <;> try contradiction
    rename_i _ req stamp found; split at current; swap; contradiction
    subst stamp; cases current
    obtain ⟨latest, stored⟩ := currentRecord_eq_some.mp found
    exact ⟨auth, latest, req.expected, stored⟩
  · rintro ⟨pending, latest, _, stored⟩; simp [pendingDispatch, currentRecord, pending, latest, stored]

end Pending

/-- A dispatch carries the assignment that is pending at the observation. -/
public theorem pending_dispatch_authority (state : State OperationId Claimant Descriptor Outcome)
    (key : Key) {dispatch : Dispatch OperationId Claimant Descriptor}
    (found : state.pendingDispatch key = some dispatch) :
    state.authority key = .pending (some dispatch.assignment) :=
  (pending_iff_record.mp found).1

variable [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]

@[expose] public def remember (state : State OperationId Claimant Descriptor Outcome) (key : Key)
    (operation : OperationId) (request : Request Claimant Descriptor) :
    Receipt × State OperationId Claimant Descriptor Outcome :=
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
@[expose] public def lookupGrantReceipt (state : State OperationId Claimant Descriptor Outcome)
    (key : Key) (operation : OperationId) (request : Request Claimant Descriptor) : Option Result :=
  (state.records (key, operation)).map (fun record => Record.classify record request)

/-- A fresh call records its original answer. A prior call cannot overwrite that
record or make another comparison, even if the reservation has changed. -/
@[expose] public def grant (state : State OperationId Claimant Descriptor Outcome) (key : Key)
    (operation : OperationId) (request : Request Claimant Descriptor) :
    Result × State OperationId Claimant Descriptor Outcome :=
  match state.records (key, operation) with
  | none => (state.remember key operation request).map .recorded id
  | some record => (Record.classify record request, state)

/-- Mapping outcomes commutes with grant operations. -/
public theorem map_grant {Outcome' : Type*} (f : Outcome → Outcome')
    (state : State OperationId Claimant Descriptor Outcome) (key : Key)
    (operation : OperationId) (request : Request Claimant Descriptor) :
    (state.grant key operation request).map id (map f) =
      (state.map f).grant key operation request := by
  cases stored : state.records (key, operation) <;>
    simp only [grant, map, stored, remember, ← Authorized.State.map_assign, Prod.map, id_eq]

omit [DecidableEq OperationId] in
/-- An absent lookup observes the absence of a record for this operation. -/
public theorem lookupGrantReceipt_eq_none_iff
    (state : State OperationId Claimant Descriptor Outcome)
    (key : Key) (operation : OperationId) (request : Request Claimant Descriptor) :
    state.lookupGrantReceipt key operation request = none ↔
      state.records (key, operation) = none :=
  Option.map_eq_none_iff

omit [DecidableEq OperationId] in
/-- An exact request observes the receipt stored for it. -/
public theorem lookupGrantReceipt_recorded
    (state : State OperationId Claimant Descriptor Outcome)
    (key : Key) (operation : OperationId) (request : Request Claimant Descriptor) (receipt : Receipt)
    (stored : state.records (key, operation) = some ⟨request, receipt⟩) :
    state.lookupGrantReceipt key operation request = some (.recorded receipt) := by
  simp [lookupGrantReceipt, stored, Record.classify]

omit [DecidableEq OperationId] in
/-- Only the exact stored request returns its receipt, including a refused assignment. -/
public theorem record_of_lookup {state : State OperationId Claimant Descriptor Outcome}
    {key : Key} {op : OperationId} {req : Request Claimant Descriptor} {receipt : Receipt}
    (seen : state.lookupGrantReceipt key op req = some (.recorded receipt)) :
    state.records (key, op) = some ⟨req, receipt⟩ := by
  obtain ⟨⟨_, _⟩, found, classified⟩ := Option.map_eq_some_iff.mp seen
  unfold Record.classify at classified
  split_ifs at classified
  cases classified; exact ‹req = _› ▸ found

/-- A known operation has the same lookup and replay result. A replay of that
operation leaves the state unchanged. -/
public theorem lookupGrantReceipt_agrees_with_replay
    (state : State OperationId Claimant Descriptor Outcome)
    (key : Key) (operation : OperationId) (request : Request Claimant Descriptor) {result : Result}
    (observed : state.lookupGrantReceipt key operation request = some result) :
    state.grant key operation request = (result, state) := by
  obtain ⟨_, found, rfl⟩ := Option.map_eq_some_iff.mp observed
  simp [grant, found]

/-- On first use the receipt and authority state agree with compare-and-assign. -/
public theorem fresh_grant_refines (state : State OperationId Claimant Descriptor Outcome)
    (key : Key) (operation : OperationId) (request : Request Claimant Descriptor)
    (fresh : state.records (key, operation) = none) :
    let assigned := state.authority.assign key request.expected
    let granted := state.grant key operation request
    (granted.1, granted.2.authority) = (.recorded (assigned.1.elim .rejected .granted), assigned.2) := by
  simp [grant, fresh, remember]

/-- Comparison or replay cannot change even an empty slot at another address. -/
public theorem records_other (state : State OperationId Claimant Descriptor Outcome) (key : Key)
    (operation : OperationId) (request : Request Claimant Descriptor) {other : Key × OperationId}
    (distinct : other ≠ (key, operation)) :
    (state.grant key operation request).2.records other = state.records other := by
  unfold grant; split
  · exact ite_eq_right distinct
  · rfl

/-- A fresh operation durably records the exact request and its first
comparison result, including a refused comparison. -/
public theorem fresh_grant_record (state : State OperationId Claimant Descriptor Outcome)
    (key : Key) (operation : OperationId) (request : Request Claimant Descriptor)
    (fresh : state.records (key, operation) = none) :
    (state.grant key operation request).2.records (key, operation) =
      some ⟨request, (state.authority.assign key request.expected).1.elim .rejected .granted⟩ := by
  simp [grant, fresh, remember, WithReceipts.updateKey]

/-- An absent receipt leaves a fresh operation able to grant work. When the
assignment comparison succeeds, the granted receipt becomes observable. -/
public theorem lookupGrantReceipt_new_grant
    (state : State OperationId Claimant Descriptor Outcome)
    (key : Key) (operation : OperationId) (request : Request Claimant Descriptor)
    (assignment : Assignment)
    (missing : state.lookupGrantReceipt key operation request = none)
    (assigned : (state.authority.assign key request.expected).1 = some assignment) :
    let committed := state.grant key operation request
    committed.1 = .recorded (.granted assignment) ∧
      committed.2.lookupGrantReceipt key operation request = some (.recorded (.granted assignment)) := by
  have fresh := (state.lookupGrantReceipt_eq_none_iff key operation request).mp missing
  simp [grant, fresh, remember, assigned, lookupGrantReceipt, WithReceipts.updateKey, Record.classify]

/-- The same claimant and request recover the original receipt without a transition. -/
public theorem replay (state : State OperationId Claimant Descriptor Outcome) (key : Key)
    (operation : OperationId) (request : Request Claimant Descriptor) (receipt : Receipt)
    (recorded : state.records (key, operation) = some ⟨request, receipt⟩) :
    state.grant key operation request = (.recorded receipt, state) :=
  state.lookupGrantReceipt_agrees_with_replay key operation request
    (state.lookupGrantReceipt_recorded key operation request receipt recorded)

/-- The owner cannot reuse an operation identity with a different expectation or descriptor. -/
public theorem conflict (state : State OperationId Claimant Descriptor Outcome) (key : Key)
    (operation : OperationId) {request : Request Claimant Descriptor}
    {record : Record Claimant Descriptor}
    (recorded : state.records (key, operation) = some record)
    (sameClaimant : request.claimant = record.request.claimant) (different : request ≠ record.request) :
    state.grant key operation request = (.conflict, state) := by
  simp [grant, recorded, Record.classify, sameClaimant, different]

/-- A different claimant cannot turn a recorded operation into its own receipt. -/
public theorem claimant_mismatch (state : State OperationId Claimant Descriptor Outcome)
    (key : Key) (operation : OperationId) {request : Request Claimant Descriptor}
    {record : Record Claimant Descriptor}
    (recorded : state.records (key, operation) = some record)
    (different : request.claimant ≠ record.request.claimant) :
    state.grant key operation request = (.claimantMismatch, state) := by
  simp [grant, recorded, Record.classify, different]

public theorem authority_assign_entry (authority : Authorized.State Outcome) (key other : Key)
    (expected : Option Assignment) :
    let decision := authority.assign key expected
    decision.2 other = if other = key then
      decision.1.elim (authority other) (fun assignment => .pending (some assignment))
      else authority other := by
  unfold Authorized.State.assign
  split
  · split <;> simp [Function.update_apply]
  · simp

/-- The successful fresh grant leaves the operation and its original descriptor
available together with the very assignment returned to the claimant. -/
public theorem fresh_grant_dispatch (state : State OperationId Claimant Descriptor Outcome)
    (key : Key) (operation : OperationId) (request : Request Claimant Descriptor)
    (assignment : Assignment)
    (fresh : state.records (key, operation) = none)
    (granted : (state.authority.assign key request.expected).1 = some assignment) :
    (state.grant key operation request).2.pendingDispatch key =
      some ⟨operation, request.claimant, assignment, request.descriptor⟩ := by
  have entry := authority_assign_entry state.authority key key request.expected
  simp [granted] at entry
  simp [grant, fresh, remember, WithReceipts.updateKey, granted, pendingDispatch, currentRecord, entry]

section Resolve

variable [DecidableEq Outcome]

omit [DecidableEq OperationId] [DecidableEq Descriptor] in
/-- A worker must authenticate as the bound claimant and hold current assignment
authority. The historical record binds the claimant for terminal retries. -/
@[expose] public def resolve (state : State OperationId Claimant Descriptor Outcome) (key : Key)
    (claimant : Claimant) (assignment : Assignment) (outcome : Outcome) :
    Authorized.ResolveResult × State OperationId Claimant Descriptor Outcome :=
  match state.authority key with
  | .unknown => (.unknown, state)
  | _ =>
    if (state.currentRecord key).map (fun (_, record) => (record.request.claimant, record.receipt)) =
        some (claimant, .granted assignment) then
      (state.authority.resolve key assignment outcome).map id
        (fun authority => { state with authority := authority })
    else (.stale, state)

omit [DecidableEq OperationId] [DecidableEq Descriptor] in
/-- Whether a guarded resolution commits is unaffected by mapping outcomes. -/
public theorem resolve_committed_map_iff {Outcome' : Type*} [DecidableEq Outcome']
    (f : Outcome → Outcome') (state : State OperationId Claimant Descriptor Outcome) (key : Key)
    (claimant : Claimant) (assignment : Assignment) (outcome : Outcome) :
    ((state.map f).resolve key claimant assignment (f outcome)).1 = .committed ↔
      (state.resolve key claimant assignment outcome).1 = .committed := by
  have hcur : (state.map f).currentRecord key = state.currentRecord key := rfl
  have hauth : (state.map f).authority key = (state.authority key).map f := rfl
  unfold resolve; rw [hcur, hauth]
  cases state.authority key <;> simp only [Authorized.Entry.map] <;>
    split <;> first | exact Authorized.State.resolve_committed_map_iff .. | exact Iff.rfl

omit [DecidableEq OperationId] [DecidableEq Descriptor] in
/-- Mapping outcomes commutes with the post-state of guarded resolution. -/
public theorem map_resolve_snd {Outcome' : Type*} [DecidableEq Outcome']
    (f : Outcome → Outcome') (state : State OperationId Claimant Descriptor Outcome) (key : Key)
    (claimant : Claimant) (assignment : Assignment) (outcome : Outcome) :
    (state.resolve key claimant assignment outcome).2.map f =
      ((state.map f).resolve key claimant assignment (f outcome)).2 := by
  have hcur : (state.map f).currentRecord key = state.currentRecord key := rfl
  have hauth : (state.map f).authority key = (state.authority key).map f := rfl
  unfold resolve; rw [hcur, hauth]
  cases state.authority key <;> simp only [Authorized.Entry.map] <;>
    split <;>
    first
    | exact congrArg (fun a => { state with authority := a })
        (Authorized.State.map_resolve_snd f state.authority key assignment outcome)
    | rfl

omit [DecidableEq OperationId] [DecidableEq Descriptor] in
/-- A positive guard response requires the latest grant of this claimant and
assignment. The resolve arguments alone do not identify the operation. -/
public theorem positive_grant {s : State OperationId Claimant Descriptor Outcome}
    {key : Key} {claimant : Claimant} {assignment : Assignment} {d : Outcome}
    (positive : (s.resolve key claimant assignment d).1 = .committed ∨
      (s.resolve key claimant assignment d).1 = .alreadyCommitted) :
    ∃ op request, s.latest key = some op ∧
      s.records (key, op) = some ⟨request, .granted assignment⟩ ∧ request.claimant = claimant := by
  have eligible : (s.currentRecord key).map (fun (_, r) => (r.request.claimant, r.receipt)) =
      some (claimant, .granted assignment) := by
    by_contra refused
    cases known : s.authority key <;> simp [resolve, known, refused] at positive
  rcases found : s.currentRecord key with _ | ⟨op, row⟩ <;> simp [found] at eligible
  obtain ⟨latest, stored⟩ := currentRecord_eq_some.mp found
  exact ⟨op, row.request, latest, by rw [stored, ← eligible.2], eligible.1⟩

omit [DecidableEq OperationId] [DecidableEq Descriptor] in
/-- Commit and exact replay both expose the entire decision at that assignment. -/
public theorem positive_terminal {s : State OperationId Claimant Descriptor Outcome}
    {key : Key} {claimant : Claimant} {assignment : Assignment} {d : Outcome}
    (positive : (s.resolve key claimant assignment d).1 = .committed ∨
      (s.resolve key claimant assignment d).1 = .alreadyCommitted) :
    (s.resolve key claimant assignment d).2.authority key = .terminal assignment d := by
  unfold resolve at positive ⊢
  split at positive; · simp at positive
  split at positive; swap; simp at positive
  rename_i eligible
  simp only [eligible, ↓reduceIte, Prod.map, id_eq, Authorized.State.resolve] at positive ⊢
  split at positive; · simp at positive
  · split at positive; swap; simp at positive
    rename_i current; simp [current]
  · split at positive; swap; simp at positive
    split at positive; swap; simp at positive
    rename_i entry same equal; simp [entry, same, equal]

omit [DecidableEq OperationId] [DecidableEq Descriptor] in
public theorem positive_read {s : State OperationId Claimant Descriptor Outcome}
    {key : Key} {claimant : Claimant} {assignment : Assignment} {d : Outcome}
    (positive : (s.resolve key claimant assignment d).1 = .committed ∨
      (s.resolve key claimant assignment d).1 = .alreadyCommitted) :
    (s.resolve key claimant assignment d).2.read key = .terminal d :=
  congrArg Authorized.Entry.observe (positive_terminal positive)

/-- Reservation, grant, and resolution are the durable transitions. -/
public inductive Step :
    State OperationId Claimant Descriptor Outcome →
    State OperationId Claimant Descriptor Outcome → Prop where
  /-- Create or retain a reservation. -/
  | reserve (state : State OperationId Claimant Descriptor Outcome) (key : Key) :
    Step state (state.reserve key)
  /-- Request a grant or recover its original receipt. -/
  | grant (state : State OperationId Claimant Descriptor Outcome) (key : Key)
      (operation : OperationId) (request : Request Claimant Descriptor) :
    Step state (state.grant key operation request).2
  /-- Propose or replay a terminal decision. -/
  | resolve (state : State OperationId Claimant Descriptor Outcome) (key : Key)
      (claimant : Claimant) (assignment : Assignment) (outcome : Outcome) :
    Step state (state.resolve key claimant assignment outcome).2

/-- A finite history projects to a finite authority history, omitting steps
whose effect is only to read or reject a recorded operation. -/
public theorem authority_steps {before after : State OperationId Claimant Descriptor Outcome}
    (steps : Relation.ReflTransGen Step before after) :
    Relation.ReflTransGen (Authorized.State.Step (Outcome := Outcome)) before.authority after.authority := by
  refine Relation.ReflTransGen.lift' (r := Step) (p := Authorized.State.Step)
    State.authority ?_ before after steps
  intro _ _ step
  cases step with
  | reserve => exact .single (.reserve _ _)
  | grant key _ request =>
    unfold State.grant
    split
    · exact .single (.assign _ key request.expected)
    · exact .refl
  | resolve key _ assignment outcome =>
    unfold State.resolve
    split
    · exact .refl
    · split
      · exact .single (.resolve _ key assignment outcome)
      · exact .refl

/-- Erasing information from decisions preserves legal histories, though a
replay that conflicts before erasure can agree afterwards. -/
public theorem map_steps {Outcome' : Type*} [DecidableEq Outcome'] (f : Outcome → Outcome')
    {before after : State OperationId Claimant Descriptor Outcome}
    (steps : Relation.ReflTransGen Step before after) :
    Relation.ReflTransGen Step (before.map f) (after.map f) := by
  refine Relation.ReflTransGen.lift (r := Step) (p := Step) (map f) ?_ before after steps
  intro s _ step
  unfold Function.onFun
  cases step with
  | reserve key => rw [map_reserve]; exact .reserve _ key
  | grant key op req =>
    rw [show (s.grant key op req).2.map f = ((s.map f).grant key op req).2 from
      congrArg Prod.snd (s.map_grant f key op req)]
    exact .grant _ key op req
  | resolve key who a d => rw [map_resolve_snd]; exact .resolve _ key who a (f d)

/-- Terminal reads are immutable across every later step, including hidden commits. -/
public theorem retained {s t : State OperationId Claimant Descriptor Outcome}
    {key : Key} {d : Outcome} (steps : Relation.ReflTransGen Step s t)
    (observed : s.read key = .terminal d) : t.read key = .terminal d :=
  Authorized.State.decisions_subset_steps (authority_steps steps) (a := (key, d)) observed

end Resolve

end State

end Hydra.Completion.GrantRecovery
