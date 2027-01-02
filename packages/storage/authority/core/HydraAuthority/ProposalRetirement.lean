module

public import HydraAuthority.GrantProposal
public import HydraFoundationAlgebras.WithReceipts
import HydraCompletionApi.GrantRecovery
import HydraCompletionApi.ReservedGrant

/-! Retirement fences an exact prepared submission at the same authority that
can grant it. A successful retirement records that the operation can never
acquire a new hold. If a grant comparison already occurred, retirement instead
returns its retained outcome. This operation says nothing about quiescence of
an execution that won a grant. -/

namespace Hydra.ProposalRetirement

open Hydra.Completion
open Hydra.Semantics.WithReceipts (Map updateKey)

/-- Combined immutable decision map: `Sum.inl ()` records a retirement, and
`Sum.inr receipt` records a grant comparison receipt. Storing both in one map
makes retirement/comparison overlap impossible by construction. -/
public abbrev LedgerMap (Operation Claimant Allocation Claim Work : Type*) :=
  Map (Key × Operation)
    (GrantRecovery.Request Claimant (ReservedGrant.Placement Allocation Claim Work))
    (Unit ⊕ GrantRecovery.Receipt)

/-- The authority's reservation state and a single combined map of immutable
retirements and grant comparison receipts. -/
public structure State (Allocation Context Operation Claimant Claim Work : Type*) where
  /-- Capacity and placement policy context. -/
  reservation : Reservation.State Allocation Context
  /-- Current assignment authority. -/
  assigned : Authorized.State
  /-- Latest successful operation identity for each generation. -/
  latest : Key → Option Operation
  /-- Single immutable map holding retirements (`Sum.inl ()`) and grant receipts (`Sum.inr r`). -/
  decisions : LedgerMap Operation Claimant Allocation Claim Work

/-- A recorded decision or a binding conflict at a known operation key. -/
public inductive Observation where
  /-- The first grant comparison, interpreted for the supplied binding. -/
  | comparison (result : GrantRecovery.Result)
  /-- An exact retirement, which excludes grant under this operation key. -/
  | retired
  /-- The retirement at the key belongs to a different request. -/
  | conflict
  deriving DecidableEq, Repr

/-- A fresh retirement can be withheld by the current authority. -/
public inductive Retirement where
  /-- Fresh retirement was declined. This records no decision. -/
  | declined
  /-- A decision or binding conflict is known. -/
  | observed (result : Observation)
  deriving DecidableEq, Repr

/-- The outcomes of submitting an exact grant request to this authority. -/
public inductive Submission where
  /-- The retirement record rules out this grant. -/
  | retired
  /-- This request differs from the binding already retired at its key. -/
  | conflict
  /-- The ordinary reservation and grant operation decided the submission. -/
  | grant (result : ReservedGrant.Result)
  deriving DecidableEq, Repr

section

variable {Allocation Context Operation Claimant Claim Work Resource Quantity : Type*}

local notation "S" => State Allocation Context Operation Claimant Claim Work
local notation "Call" => GrantProposal.Call Operation Claimant
  (ReservedGrant.Placement Allocation Claim Work)

local notation "Authority" => ReservedGrant.State Allocation Context Operation Claimant Claim Work

/-- Project the grant-comparison slice of `decisions` into a `GrantRecovery.State`. -/
@[expose] public def State.completionSlice (state : S) :
    GrantRecovery.State Operation Claimant (ReservedGrant.Placement Allocation Claim Work) where
  authority := state.assigned
  records := fun key => match state.decisions key with
    | some ⟨req, .inr receipt⟩ => some ⟨req, receipt⟩
    | _ => none
  latest := state.latest

/-- Project the authority view as a `ReservedGrant.State`. -/
@[expose] public def State.authority (state : S) : Authority :=
  ⟨state.reservation, state.completionSlice⟩

/-- Project the retirement slice of `decisions`. -/
@[expose] public def State.retirements (state : S) (key : Key × Operation) :
    Option (GrantRecovery.Request Claimant (ReservedGrant.Placement Allocation Claim Work)) :=
  match state.decisions key with
  | some ⟨req, .inl ()⟩ => some req
  | _ => none

/-- A generation and operation identity form one retirement and grant key. -/
public def address (call : Call) : Key × Operation := (call.key, call.operation)

/-- Start before any retirement, retaining every comparison including refusals. -/
public def State.initial (authority : Authority) : S where
  reservation := authority.reservation
  assigned := authority.completion.authority
  latest := authority.completion.latest
  decisions := fun key => (authority.completion.records key).map fun r => ⟨r.request, .inr r.receipt⟩

variable [DecidableEq Claimant] [DecidableEq Allocation] [DecidableEq Claim]
  [DecidableEq Work]

/-- Absence is an observation of the current state. It gives no fence against
an earlier submission that can still reach the authority. -/
public def lookup (state : S) (call : Call) : Option Observation :=
  (state.decisions (address call)).map fun row =>
    match row.receipt with
    | .inl () => if row.request = call.request then .retired else .conflict
    | .inr receipt => .comparison (GrantRecovery.Record.classify ⟨row.request, receipt⟩ call.request)

private theorem lookup_missing (state : S) (call : Call) :
    lookup state call = none ↔ state.decisions (address call) = none :=
  Option.map_eq_none_iff

private theorem grant_missing {state : S} {call : Call} (missing : lookup state call = none) :
    state.authority.completion.records (call.key, call.operation) = none := by
  change state.completionSlice.records (address call) = none
  simp [State.completionSlice, (lookup_missing ..).mp missing]

private theorem lookup_retirement {state : S} (call : Call) {request}
    (stored : state.retirements (address call) = some request) :
    lookup state call = some (if request = call.request then .retired else .conflict) := by
  unfold State.retirements at stored
  split at stored <;> cases stored
  rename_i found
  rw [lookup, found]; rfl

variable [DecidableEq Operation]

/-- Retire an exact operation under the current policy. The authority checks
for a known decision before testing permission to make a fresh retirement.
The caller identity in the request is assumed established by the interface. -/
public def retire (state : S) (call : Call) (permitted : Bool) : Retirement × S :=
  match lookup state call with
  | some seen => (.observed seen, state)
  | none =>
    if permitted then
      let decisions := updateKey state.decisions (address call) (some ⟨call.request, .inl ()⟩)
      (.observed .retired, { state with decisions })
    else (.declined, state)

private theorem fresh_retirement_state (state : S) (call : Call) (missing : lookup state call = none) :
    retire state call true = (.observed .retired,
      { state with decisions := updateKey state.decisions (address call) (some ⟨call.request, .inl ()⟩) }) := by
  simp [retire, missing]

/-- Recording or replaying retirement leaves the whole reservation and
assignment authority intact, including every hold. -/
public theorem retire_preserves_authority (state : S) (call : Call) (permitted : Bool) :
    (retire state call permitted).2.authority = state.authority := by
  unfold retire
  split
  · rfl
  · rename_i missing
    split
    · dsimp only [State.authority, State.completionSlice]
      congr 2; funext key
      by_cases eq : key = address call <;> simp [updateKey, eq, (lookup_missing _ _).mp missing]
    · rfl

/-- Declining a fresh retirement supplies no evidence that submission is fenced. -/
public theorem retirement_declined (state : S) (call : Call) (missing : lookup state call = none) :
    retire state call false = (.declined, state) := by
  simp [retire, missing]

/-- If `lookup` already finds a decision, `retire` observes it without changing state. -/
public theorem retire_of_lookup_some (state : S) (call : Call) (permitted : Bool) {seen : Observation}
    (found : lookup state call = some seen) :
    retire state call permitted = (.observed seen, state) := by
  simp [retire, found]

/-- A fresh authorized retirement records the exact binding. An exact retry
observes the same retirement even if permission for a fresh retirement changes. -/
public theorem retire_fresh (state : S) (call : Call) (missing : lookup state call = none) :
    let retired := retire state call true
    retired.1 = .observed .retired ∧
      lookup retired.2 call = some .retired ∧
      ∀ permitted, retire retired.2 call permitted = (.observed .retired, retired.2) := by
  have seen : lookup (retire state call true).2 call = some .retired := by
    rw [fresh_retirement_state state call missing]; simp [lookup, updateKey]
  exact ⟨congrArg Prod.fst (fresh_retirement_state state call missing), seen,
    fun p => retire_of_lookup_some _ _ p seen⟩

/-- A later retirement action preserves every previously bound retirement. -/
public theorem retire_preserves_existing (state : S) (call : Call) (permitted : Bool)
    (key : Key × Operation)
    (binding : GrantRecovery.Request Claimant (ReservedGrant.Placement Allocation Claim Work))
    (recorded : state.retirements key = some binding) :
    (retire state call permitted).2.retirements key = some binding := by
  unfold retire
  split
  · exact recorded
  · rename_i missing
    split
    · have kept := Hydra.Semantics.WithReceipts.preserves_insert ((lookup_missing _ _).mp missing)
        ⟨call.request, .inl ()⟩
      unfold State.retirements at recorded
      split at recorded <;> cases recorded
      rename_i stored
      simp [State.retirements, kept _ _ stored]
    · exact recorded

variable [Fintype Resource] [AddCommMonoid Quantity] [LE Quantity] [DecidableLE Quantity]
variable (limit : Context → Resource → Quantity)
  (charge : Context → Allocation → Resource → Quantity)
  (authorize eligible :
    Reservation.State Allocation Context → Reservation.Proposal Allocation (Key × Claimant × Claim) → Prop)
  [DecidableRel authorize] [DecidableRel eligible]

/-- A single lookup handles both kinds of replay. Only a fresh comparison
can change authority; retain its actual reply, including rejection, without
reading back or copying an earlier receipt on every retry. -/
public def submit (state : S) (call : Call) : Submission × S :=
  match seen : lookup state call with
  | some .retired => (.retired, state)
  | some .conflict => (.conflict, state)
  | some (.comparison result) => (.grant (.grant result), state)
  | none =>
    match state.authority.reserveFresh limit charge authorize eligible
        call.key call.operation call.request (grant_missing seen) with
    | none => (.grant .reservationRefused, state)
    | some (receipt, next) =>
      (.grant (.grant (.recorded receipt)),
        ⟨next.reservation, next.completion.authority, next.completion.latest,
          updateKey state.decisions (address call) (some ⟨call.request, .inr receipt⟩)⟩)

/-- A retired operation cannot grant even if a delayed call reaches the
authority after the placement becomes eligible. The whole state is preserved. -/
public theorem submit_retired (state : S) (call : Call)
    (retired : lookup state call = some .retired) :
    submit limit charge authorize eligible state call = (.retired, state) := by
  unfold submit
  split <;> rename_i seen <;> cases retired.symm.trans seen
  rfl

/-- Reusing a retired operation key with a changed binding neither replays a
retirement nor attempts a fresh grant. -/
public theorem changed_retirement_conflicts (state : S) (call changed : Call)
    (sameKey : address changed = address call)
    (stored : state.retirements (address call) = some call.request)
    (different : call.request ≠ changed.request) :
    lookup state changed = some .conflict ∧
      submit limit charge authorize eligible state changed = (.conflict, state) := by
  have conflict := lookup_retirement changed (sameKey.symm ▸ stored)
  simp only [different, ↓reduceIte] at conflict
  refine ⟨conflict, ?_⟩
  unfold submit
  split <;> rename_i seen <;> cases conflict.symm.trans seen
  rfl

/-- Grant operations do not change the retirement map. -/
public theorem submit_preserves_retirements (state : S) (call : Call) :
    (submit limit charge authorize eligible state call).2.retirements = state.retirements := by
  unfold submit
  split <;> try rfl
  rename_i missing
  split <;> try rfl
  funext key
  by_cases eq : key = address call <;>
    simp [State.retirements, updateKey, eq, (lookup_missing _ _).mp missing]

/-- Erasing retirements commutes with the entire submission when no fence
applies, including replays, conflicts and both kinds of refusal. -/
private theorem submit_authority_of_not_retired (state : S) (call : Call)
    (notRetired : state.retirements (address call) = none) :
    let submitted := submit limit charge authorize eligible state call
    let grant := state.authority.reserveGrant limit charge authorize eligible call.key call.operation call.request
    submitted.1 = .grant grant.1 ∧ submitted.2.authority = grant.2 := by
  dsimp only; unfold submit
  cases stored : state.decisions (address call) with
  | some row =>
    rcases row with ⟨request, _ | receipt⟩
    · simp [State.retirements, stored] at notRetired
    · split <;> rename_i seen <;> simp [lookup, stored] at seen
      simp [ReservedGrant.State.reserveGrant, State.authority, State.completionSlice,
        show (call.key, call.operation) = address call from rfl, stored, seen]
  | none =>
    have missing := (lookup_missing _ _).mpr stored
    have fresh := grant_missing missing
    split <;> rename_i seen <;> cases missing.symm.trans seen
    simp only [ReservedGrant.State.reserveGrant, dite_eq_left fresh, ReservedGrant.State.reserveFresh_eq]
    cases fits : (state.authority.reservation.reserve limit charge authorize eligible
      (ReservedGrant.State.reservationProposal call.key call.request)).1 with
    | false => simp
    | true =>
      simp [State.authority, State.completionSlice, GrantRecovery.State.grant,
        show (call.key, call.operation) = address call from rfl, stored, GrantRecovery.State.remember]
      funext key; by_cases h : key = address call <;> simp [updateKey, h]

/-- If the grant commits first, a later retirement observes its original
receipt and leaves its hold in place. -/
public theorem grant_then_retire (state : S) (call : Call) (assignment : Authorized.Assignment)
    (missing : lookup state call = none)
    (ready : state.authority.reservation.admissible limit charge authorize eligible
      (ReservedGrant.State.reservationProposal call.key call.request))
    (assigned : (state.authority.completion.authority.assign call.key call.request.expected).1 =
      some assignment) :
    let submitted := submit limit charge authorize eligible state call
    submitted.1 = .grant (.grant (.recorded (.granted assignment))) ∧
      lookup submitted.2 call = some (.comparison (.recorded (.granted assignment))) ∧
      (∀ permitted, retire submitted.2 call permitted =
        (.observed (.comparison (.recorded (.granted assignment))), submitted.2)) ∧
      submitted.2.authority.reservation = { state.authority.reservation with
        held := state.authority.reservation.held ∪ call.request.descriptor.allocations.toFinset } ∧
      submitted.2.authority.completion.pendingDispatch call.key =
        some ⟨call.operation, call.request.claimant, assignment, call.request.descriptor⟩ := by
  have noDec := (lookup_missing state call).mp missing
  have notRetired : state.retirements (address call) = none := by simp [State.retirements, noDec]
  have fresh := grant_missing missing
  have accepted := (state.authority.fresh_grant_iff limit charge authorize eligible
    call.key call.operation call.request assignment fresh).mpr ⟨ready, assigned⟩
  obtain ⟨answer, authEq⟩ := submit_authority_of_not_retired limit charge authorize eligible state call notRetired
  rw [accepted] at answer
  have seen : lookup (submit limit charge authorize eligible state call).2 call =
      some (.comparison (.recorded (.granted assignment))) := by
    have fits := (state.authority.reservation.reserve_succeeds_iff limit charge authorize eligible _).mpr ready
    unfold submit; split <;> rename_i seen <;> cases missing.symm.trans seen
    simp [fits, assigned, lookup, updateKey, GrantRecovery.Record.classify]
  obtain ⟨held, dispatch⟩ := state.authority.fresh_grant_installs limit charge authorize eligible
    call.key call.operation call.request assignment fresh accepted
  exact ⟨answer, seen,
    fun permitted => retire_of_lookup_some _ _ permitted seen,
    by rw [authEq]; exact held,
    by rw [authEq]; exact dispatch⟩

/-- If retirement commits first, any delayed original remains fenced.
A separately keyed replacement can still win under the ordinary guards
in the same generation. Its grant leaves the old retirement readable. -/
public theorem retire_then_alternative (state : S) (old replacement : Call)
    (oldMissing : lookup state old = none) (replacementMissing : lookup state replacement = none)
    (sameGeneration : replacement.key = old.key) (differentOperation : replacement.operation ≠ old.operation)
    (assignment : Authorized.Assignment)
    (ready : state.authority.reservation.admissible limit charge authorize eligible
      (ReservedGrant.State.reservationProposal replacement.key replacement.request))
    (assigned : (state.authority.completion.authority.assign
      replacement.key replacement.request.expected).1 = some assignment) :
    let retired := (retire state old true).2
    let changed := submit limit charge authorize eligible retired replacement
    submit limit charge authorize eligible retired old = (.retired, retired) ∧
      changed.1 = .grant (.grant (.recorded (.granted assignment))) ∧
      lookup changed.2 old = some .retired ∧
      changed.2.authority.reservation = { state.authority.reservation with
        held := state.authority.reservation.held ∪ replacement.request.descriptor.allocations.toFinset } ∧
      changed.2.authority.completion.pendingDispatch old.key =
        some ⟨replacement.operation, replacement.request.claimant, assignment,
          replacement.request.descriptor⟩ := by
  have different : address replacement ≠ address old :=
    fun same => differentOperation (congrArg Prod.snd same)
  have stillMissing : lookup (retire state old true).2 replacement = none := by
    apply (lookup_missing _ _).mpr
    rw [fresh_retirement_state state old oldMissing]
    simp [updateKey, different, (lookup_missing _ _).mp replacementMissing]
  obtain ⟨installed, _, _, held, dispatch⟩ := grant_then_retire limit charge authorize eligible (retire state old true).2
    replacement assignment stillMissing
    (by simpa [retire_preserves_authority] using ready)
    (by simpa [retire_preserves_authority] using assigned)
  have retired := (retire_fresh state old oldMissing).2.1
  have preservesOld :
      lookup (submit limit charge authorize eligible (retire state old true).2 replacement).2 old =
        some .retired := by
    have stored : (submit limit charge authorize eligible (retire state old true).2 replacement).2.retirements
        (address old) = some old.request := by
      rw [submit_preserves_retirements, fresh_retirement_state state old oldMissing]
      simp [State.retirements, updateKey]
    simpa using lookup_retirement old stored
  exact ⟨submit_retired limit charge authorize eligible _ old retired, installed,
    preservesOld, by simpa [retire_preserves_authority] using held,
    by simpa only [sameGeneration] using dispatch⟩

end

end Hydra.ProposalRetirement
