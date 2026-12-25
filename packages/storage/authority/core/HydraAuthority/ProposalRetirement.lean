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

/-- Project the grant-comparison slice of `decisions` into a `GrantRecovery.State`. -/
@[expose] public def State.completionSlice
    {Allocation Context Operation Claimant Claim Work : Type*}
    (state : State Allocation Context Operation Claimant Claim Work) :
    GrantRecovery.State Operation Claimant (ReservedGrant.Placement Allocation Claim Work) where
  authority := state.assigned
  records := fun key =>
    match state.decisions key with
    | some ⟨req, .inr receipt⟩ => some ⟨req, receipt⟩
    | _ => none
  latest := state.latest

/-- Project the authority view as a `ReservedGrant.State`. -/
@[expose] public def State.authority
    {Allocation Context Operation Claimant Claim Work : Type*}
    (state : State Allocation Context Operation Claimant Claim Work) :
    ReservedGrant.State Allocation Context Operation Claimant Claim Work where
  reservation := state.reservation
  completion := state.completionSlice

/-- Project the retirement slice of `decisions`. -/
@[expose] public def State.retirements
    {Allocation Context Operation Claimant Claim Work : Type*}
    (state : State Allocation Context Operation Claimant Claim Work) :
    Key × Operation → Option
      (GrantRecovery.Request Claimant (ReservedGrant.Placement Allocation Claim Work)) :=
  fun key =>
    match state.decisions key with
    | some ⟨req, .inl ()⟩ => some req
    | _ => none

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

/-- A generation and operation identity form one retirement and grant key. -/
public def address (call : Call) : Key × Operation := (call.key, call.operation)

variable [DecidableEq Claimant] [DecidableEq Allocation] [DecidableEq Claim]
  [DecidableEq Work]

/-- Absence is an observation of the current state. It gives no fence against
an earlier submission that can still reach the authority. -/
public def lookup (state : S) (call : Call) : Option Observation :=
  match state.retirements (address call) with
  | some original => some (if original = call.request then .retired else .conflict)
  | none => (state.authority.completion.lookupGrantReceipt
      call.key call.operation call.request).map .comparison

/-- A retirement and a grant comparison cannot both occupy one operation key.
With a single `WithReceipts.Map`, this holds unconditionally by construction. -/
public def Coherent (state : S) : Prop :=
  ∀ key, (state.retirements key).isSome → state.authority.completion.records key = none

variable [DecidableEq Operation]

/-- Start with the supplied authority and an empty retirement history. This
constructor starts a model scope before any retirement in that scope. -/
public def State.initial (authority : ReservedGrant.State Allocation Context Operation Claimant Claim Work) :
    S where
  reservation := authority.reservation
  assigned := authority.completion.authority
  latest := authority.completion.latest
  decisions := fun key =>
    match authority.completion.records key with
    | some ⟨req, receipt⟩ => some ⟨req, .inr receipt⟩
    | none => none

/-- Retire an exact operation under the current policy. The authority checks
for a known decision before testing permission to make a fresh retirement.
The caller identity in the request is assumed established by the interface. -/
public def retire (state : S) (call : Call) (permitted : Bool) : Retirement × S :=
  match lookup state call with
  | some seen => (.observed seen, state)
  | none =>
    if permitted then
      (.observed .retired,
        { state with decisions := updateKey state.decisions (address call) (some ⟨call.request, .inl ()⟩) })
    else (.declined, state)

omit [DecidableEq Operation] in
private theorem lookup_missing (state : S) (call : Call) :
    lookup state call = none ↔ state.decisions (address call) = none := by
  have haddr : (call.key, call.operation) = address call := rfl
  unfold lookup State.retirements State.authority State.completionSlice
  dsimp only [GrantRecovery.State.lookupGrantReceipt, GrantRecovery.StateOf.lookupGrantReceipt]
  rw [haddr]
  cases state.decisions (address call) with
  | none => simp
  | some entry =>
    rcases entry with ⟨req, receipt | receipt⟩
    · simp
    · simp only [GrantRecovery.Record.classify]
      by_cases h1 : call.request.claimant ≠ req.claimant <;> simp [h1]

private theorem fresh_retirement_state (state : S) (call : Call) (missing : lookup state call = none) :
    retire state call true = (.observed .retired,
      { state with decisions := updateKey state.decisions (address call) (some ⟨call.request, .inl ()⟩) }) := by
  simp [retire, missing]

/-- Recording or replaying retirement leaves the whole reservation and
assignment authority intact, including every hold. -/
public theorem retire_preserves_authority (state : S) (call : Call) (permitted : Bool) :
    (retire state call permitted).2.authority = state.authority := by
  cases seen : lookup state call with
  | some _ => simp [retire, seen]
  | none =>
    cases permitted with
    | false => simp [retire, seen]
    | true =>
      rw [fresh_retirement_state state call seen]
      have absent : state.decisions (address call) = none := (lookup_missing state call).mp seen
      cases state with
      | mk reservation assigned latest decisions =>
        change ReservedGrant.State.mk reservation
          { authority := assigned
            records := fun key =>
              match updateKey decisions (address call) (some ⟨call.request, .inl ()⟩) key with
              | some ⟨req, .inr receipt⟩ => some ⟨req, receipt⟩
              | _ => none
            latest := latest } = _
        dsimp only [State.authority, State.completionSlice] at absent ⊢
        congr 2
        funext key
        by_cases eq : key = address call
        · subst eq
          simp [updateKey, absent]
        · rw [show updateKey decisions (address call) (some ⟨call.request, .inl ()⟩) key = decisions key
            by dsimp only [updateKey]; exact ite_eq_right eq]
          rfl

/-- Declining a fresh retirement supplies no evidence that submission is fenced. -/
public theorem retirement_declined (state : S) (call : Call) (missing : lookup state call = none) :
    retire state call false = (.declined, state) := by
  simp [retire, missing]

/-- A fresh authorized retirement records the exact binding. An exact retry
observes the same retirement even if permission for a fresh retirement changes. -/
public theorem retire_fresh (state : S) (call : Call) (missing : lookup state call = none) :
    let retired := retire state call true
    retired.1 = .observed .retired ∧
      lookup retired.2 call = some .retired ∧
      ∀ permitted, retire retired.2 call permitted = (.observed .retired, retired.2) := by
  have seen : lookup (retire state call true).2 call = some .retired := by
    rw [fresh_retirement_state state call missing]
    simp [lookup, State.retirements, updateKey]
  exact ⟨congrArg Prod.fst (fresh_retirement_state state call missing), seen,
    fun permitted => by rw [retire, seen]⟩

/-- A later retirement action preserves every previously bound retirement. -/
public theorem retire_preserves_existing (state : S) (call : Call) (permitted : Bool)
    (key : Key × Operation)
    (binding : GrantRecovery.Request Claimant (ReservedGrant.Placement Allocation Claim Work))
    (recorded : state.retirements key = some binding) :
    (retire state call permitted).2.retirements key = some binding := by
  cases seen : lookup state call with
  | some _ => simpa [retire, seen] using recorded
  | none =>
    cases permitted with
    | false => simpa [retire, seen] using recorded
    | true =>
      rw [fresh_retirement_state state call seen]
      have different : key ≠ address call := by
        intro same
        have absent : state.decisions (address call) = none := (lookup_missing state call).mp seen
        rw [same] at recorded
        simp [State.retirements, absent] at recorded
      simpa [State.retirements, updateKey, different] using recorded

variable [Fintype Resource] [AddCommMonoid Quantity] [LE Quantity] [DecidableLE Quantity]
variable (limit : Context → Resource → Quantity)
  (charge : Context → Allocation → Resource → Quantity)
  (authorize eligible :
    Reservation.State Allocation Context → Reservation.Proposal Allocation (Key × Claimant × Claim) → Prop)
  [DecidableRel authorize] [DecidableRel eligible]

/-- Recheck a retirement at the effect boundary, before trying any reservation
or assignment change. Other requests use the ordinary atomic grant operation. -/
public def submit (state : S) (call : Call) : Submission × S :=
  match state.retirements (address call) with
  | some original => (if original = call.request then .retired else .conflict, state)
  | none =>
    let (result, nextAuth) := state.authority.reserveGrant limit charge authorize eligible
      call.key call.operation call.request
    let decisions := match nextAuth.completion.records (address call) with
      | some ⟨req, receipt⟩ => updateKey state.decisions (address call) (some ⟨req, .inr receipt⟩)
      | none => state.decisions
    (.grant result, ⟨nextAuth.reservation, nextAuth.completion.authority, nextAuth.completion.latest, decisions⟩)

/-- A retired operation cannot grant even if a delayed call reaches the
authority after the placement becomes eligible. The whole state is preserved. -/
public theorem submit_retired (state : S) (call : Call)
    (retired : lookup state call = some .retired) :
    submit limit charge authorize eligible state call = (.retired, state) := by
  cases tombstone : state.retirements (address call) with
  | none => cases recorded :
      state.authority.completion.lookupGrantReceipt call.key call.operation call.request <;>
        simp [lookup, tombstone, recorded] at retired
  | some original =>
    by_cases exactBinding : original = call.request
    · simp [submit, tombstone, exactBinding]
    · simp [lookup, tombstone, exactBinding] at retired

/-- Reusing a retired operation key with a changed binding neither replays a
retirement nor attempts a fresh grant. -/
public theorem changed_retirement_conflicts (state : S) (call changed : Call)
    (sameKey : address changed = address call)
    (stored : state.retirements (address call) = some call.request)
    (different : call.request ≠ changed.request) :
    lookup state changed = some .conflict ∧
      submit limit charge authorize eligible state changed = (.conflict, state) := by
  simp [lookup, submit, sameKey, stored, different]

omit [DecidableEq Claimant] [DecidableEq Allocation] [DecidableEq Claim] [DecidableEq Work]
  [DecidableEq Operation] in
/-- Every state backed by a single `WithReceipts.Map` is unconditionally coherent. -/
public theorem state_coherent (state : S) : Coherent state := by
  intro key present
  unfold State.retirements at present
  unfold State.authority State.completionSlice
  cases h : state.decisions key with
  | none => simp [h] at present
  | some entry =>
    rcases entry with ⟨req, receipt | receipt⟩
    · simp [h]
    · simp [h] at present

omit [DecidableEq Claimant] [DecidableEq Allocation] [DecidableEq Claim] [DecidableEq Work]
  [DecidableEq Operation] in
/-- An initial state has no contradictory retirement records. -/
public theorem initial_coherent
    (authority : ReservedGrant.State Allocation Context Operation Claimant Claim Work) :
    Coherent (State.initial authority) :=
  state_coherent _

/-- An authorized fresh retirement fills a key that has no comparison record. -/
public theorem retire_preserves_coherence (state : S) (call : Call) (permitted : Bool)
    (_coherent : Coherent state) : Coherent (retire state call permitted).2 :=
  state_coherent _

/-- Grant operations do not change the retirement map. -/
public theorem submit_preserves_retirements (state : S) (call : Call) :
    (submit limit charge authorize eligible state call).2.retirements = state.retirements := by
  unfold submit
  cases retired : state.retirements (address call) with
  | some _ => rfl
  | none =>
    funext key
    dsimp only
    by_cases eq : key = address call
    · subst eq
      simp only [State.retirements] at retired ⊢
      cases h : (state.authority.reserveGrant limit charge authorize eligible
          call.key call.operation call.request).2.completion.records (address call) with
      | none => rfl
      | some entry =>
        rcases entry with ⟨req, receipt⟩
        simp [updateKey, retired]
    · simp only [State.retirements]
      cases h : (state.authority.reserveGrant limit charge authorize eligible
          call.key call.operation call.request).2.completion.records (address call) with
      | none => rfl
      | some entry =>
        rcases entry with ⟨req, receipt⟩
        dsimp only
        rw [show updateKey state.decisions (address call) (some ⟨req, .inr receipt⟩) key = state.decisions key
          by dsimp only [updateKey]; exact ite_eq_right eq]

/-- Ordinary granting preserves every retirement and cannot introduce a
comparison at a retired key. -/
public theorem submit_preserves_coherence (state : S) (call : Call) (_coherent : Coherent state) :
    Coherent (submit limit charge authorize eligible state call).2 :=
  state_coherent _

private theorem submit_authority_of_not_retired (state : S) (call : Call)
    (notRetired : state.retirements (address call) = none) :
    (submit limit charge authorize eligible state call).2.authority =
      (state.authority.reserveGrant limit charge authorize eligible
        call.key call.operation call.request).2 := by
  simp only [submit, notRetired, State.authority]
  have grant_records_other : ∀ (other : Key × Operation), other ≠ address call →
      (state.authority.reserveGrant limit charge authorize eligible
        call.key call.operation call.request).2.completion.records other =
      state.authority.completion.records other := by
    intro other distinct
    have unchanged :
        (state.authority.completion.grant call.key call.operation call.request).2.records other =
          state.authority.completion.records other := by
      cases existing : state.authority.completion.records (call.key, call.operation) with
      | none => simp [GrantRecovery.StateOf.grant, GrantRecovery.StateOf.remember, existing,
          Hydra.Semantics.WithReceipts.updateKey, show other ≠ (call.key, call.operation) from distinct]
      | some _ => simp [GrantRecovery.StateOf.grant, existing]
    unfold ReservedGrant.State.reserveGrant
    split
    · rfl
    · dsimp only
      split
      · split <;> exact unchanged
      · rfl
  let nextAuth := (state.authority.reserveGrant limit charge authorize eligible
    call.key call.operation call.request).2
  change ReservedGrant.State.mk nextAuth.reservation
    { authority := nextAuth.completion.authority
      records := fun key =>
        match (match nextAuth.completion.records (address call) with
          | some ⟨req, receipt⟩ => updateKey state.decisions (address call) (some ⟨req, .inr receipt⟩)
          | none => state.decisions) key with
        | some ⟨req, .inr receipt⟩ => some ⟨req, receipt⟩
        | _ => none
      latest := nextAuth.completion.latest } = nextAuth
  have hnext : ∀ key,
      (match (match nextAuth.completion.records (address call) with
        | some ⟨req, receipt⟩ => updateKey state.decisions (address call) (some ⟨req, .inr receipt⟩)
        | none => state.decisions) key with
      | some ⟨req, .inr receipt⟩ => some ⟨req, receipt⟩
      | _ => none) = nextAuth.completion.records key := by
    intro key
    by_cases eq : key = address call
    · subst eq
      cases rec : nextAuth.completion.records (address call) with
      | none =>
        have absent : state.authority.completion.records (address call) = none := by
          change (state.authority.reserveGrant limit charge authorize eligible
            call.key call.operation call.request).2.completion.records (address call) = none at rec
          unfold ReservedGrant.State.reserveGrant at rec
          cases h : state.authority.completion.records (call.key, call.operation) with
          | none => exact h
          | some _ => simp [address, h] at rec
        have noDec : state.decisions (address call) = none := by
          cases hd : state.decisions (address call) with
          | none => rfl
          | some entry =>
            rcases entry with ⟨req, r | r⟩
            · simp [State.retirements, hd] at notRetired
            · have hrec : state.authority.completion.records (address call) = none := absent
              dsimp only [State.authority, State.completionSlice] at hrec
              rw [hd] at hrec
              cases hrec
        simp [noDec]
      | some entry =>
        rcases entry with ⟨req, receipt⟩
        simp [updateKey]
    · have hrec : nextAuth.completion.records key = state.authority.completion.records key :=
        grant_records_other key eq
      rw [hrec]
      dsimp only [State.authority, State.completionSlice]
      cases nextAuth.completion.records (address call) with
      | none => rfl
      | some entry =>
        rcases entry with ⟨req, receipt⟩
        dsimp only
        rw [show updateKey state.decisions (address call) (some ⟨req, .inr receipt⟩) key = state.decisions key
          by dsimp only [updateKey]; exact ite_eq_right eq]
        rfl
  have hrec_eq : (fun key =>
      match (match nextAuth.completion.records (address call) with
        | some ⟨req, receipt⟩ => updateKey state.decisions (address call) (some ⟨req, .inr receipt⟩)
        | none => state.decisions) key with
      | some ⟨req, .inr receipt⟩ => some ⟨req, receipt⟩
      | _ => none) = nextAuth.completion.records := funext hnext
  rw [hrec_eq]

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
      (∀ permitted, retire submitted.2 call permitted =
        (.observed (.comparison (.recorded (.granted assignment))), submitted.2)) ∧
      submitted.2.authority.reservation.held =
        state.authority.reservation.held ∪ call.request.descriptor.allocations.toFinset ∧
      submitted.2.authority.completion.pendingDispatch call.key =
        some ⟨call.operation, call.request.claimant, assignment, call.request.descriptor⟩ := by
  have noDec : state.decisions (address call) = none := (lookup_missing state call).mp missing
  have notRetired : state.retirements (address call) = none := by simp [State.retirements, noDec]
  have fresh : state.authority.completion.records (call.key, call.operation) = none := by
    dsimp only [State.authority, State.completionSlice]
    rw [show (call.key, call.operation) = address call from rfl, noDec]
  have accepted := (state.authority.fresh_grant_iff limit charge authorize eligible
    call.key call.operation call.request assignment fresh).mpr ⟨ready, assigned⟩
  have fits := (state.authority.reservation.reserve_succeeds_iff limit charge authorize eligible
    (ReservedGrant.State.reservationProposal call.key call.request)).mpr ready
  have compared : (state.authority.completion.grant call.key call.operation call.request).1 =
      .recorded (.granted assignment) := by
    simpa [assigned] using congrArg Prod.fst
      (state.authority.completion.fresh_grant_refines call.key call.operation call.request fresh)
  have retained :
      (state.authority.reserveGrant limit charge authorize eligible call.key call.operation
        call.request).2.completion.records (address call) = some ⟨call.request, .granted assignment⟩ := by
    simpa [address, ReservedGrant.State.reserveGrant, fits, compared,
      show state.authority.completion.records (call.key, call.operation) = none from fresh, assigned] using
      state.authority.completion.fresh_grant_record call.key call.operation call.request fresh
  have authEq := submit_authority_of_not_retired limit charge authorize eligible state call notRetired
  have seen : lookup (submit limit charge authorize eligible state call).2 call =
      some (.comparison (.recorded (.granted assignment))) := by
    rw [lookup, submit_preserves_retirements, notRetired, authEq]
    exact congrArg (Option.map Observation.comparison)
      (GrantRecovery.State.lookupGrantReceipt_recorded _ _ _ _ _ retained)
  obtain ⟨held, dispatch⟩ := state.authority.fresh_grant_installs limit charge authorize eligible
    call.key call.operation call.request assignment fresh accepted
  exact ⟨by simpa [submit, notRetired] using congrArg Submission.grant accepted,
    by simp [retire, seen],
    by rw [authEq]; exact congrArg Reservation.State.held held,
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
      changed.2.authority.reservation.held =
        state.authority.reservation.held ∪ replacement.request.descriptor.allocations.toFinset ∧
      changed.2.authority.completion.pendingDispatch old.key =
        some ⟨replacement.operation, replacement.request.claimant, assignment,
          replacement.request.descriptor⟩ := by
  have different : address replacement ≠ address old := by
    intro same
    exact differentOperation (congrArg Prod.snd same)
  have replNoDec : state.decisions (address replacement) = none :=
    (lookup_missing state replacement).mp replacementMissing
  have stillMissing : lookup (retire state old true).2 replacement = none := by
    rw [fresh_retirement_state state old oldMissing]
    apply (lookup_missing _ _).mpr
    simp [updateKey, different, replNoDec]
  have installed := grant_then_retire limit charge authorize eligible (retire state old true).2
    replacement assignment stillMissing
    (by simpa [retire_preserves_authority] using ready)
    (by simpa [retire_preserves_authority] using assigned)
  have retired := (retire_fresh state old oldMissing).2.1
  have preservesOld :
      lookup (submit limit charge authorize eligible (retire state old true).2 replacement).2 old =
        some .retired := by
    unfold lookup
    rw [submit_preserves_retirements, fresh_retirement_state state old oldMissing]
    simp [State.retirements, updateKey]
  exact ⟨submit_retired limit charge authorize eligible _ old retired, installed.1,
    preservesOld, by simpa [retire_preserves_authority] using installed.2.2.1,
    by simpa only [sameGeneration] using installed.2.2.2⟩

end

end Hydra.ProposalRetirement
