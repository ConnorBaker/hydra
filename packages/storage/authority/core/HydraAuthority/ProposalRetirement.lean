module

public import HydraAuthority.GrantProposal
import HydraCompletionApi.GrantRecovery
import HydraCompletionApi.ReservedGrant

/-! Retirement fences an exact prepared submission at the same authority that
can grant it. A successful retirement records that the operation can never
acquire a new hold. If a grant comparison already occurred, retirement instead
returns its retained outcome. This operation says nothing about quiescence of
an execution that won a grant. -/

namespace Hydra.ProposalRetirement

open Hydra.Completion

/-- The authority's reservation state and durable retirement records. An
implementation protects both over the operation's promised replay interval. -/
public structure State (Allocation Context Operation Claimant Claim Work : Type*) where
  /-- The current reservation and assignment authority. -/
  authority : ReservedGrant.State Allocation Context Operation Claimant Claim Work
  /-- Exact request bindings for retired operation keys. -/
  retirements : Key × Operation → Option
    (GrantRecovery.Request Claimant (ReservedGrant.Placement Allocation Claim Work))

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

/-- A retirement and a grant comparison cannot both occupy one operation key. -/
public def Coherent (state : S) : Prop :=
  ∀ key, (state.retirements key).isSome → state.authority.completion.records key = none

variable [DecidableEq Operation]

/-- Start with the supplied authority and an empty retirement history. This
constructor starts a model scope before any retirement in that scope. -/
public def State.initial (authority : ReservedGrant.State Allocation Context Operation Claimant Claim Work) :
    S :=
  ⟨authority, fun _ => none⟩

/-- Retire an exact operation under the current policy. The authority checks
for a known decision before testing permission to make a fresh retirement.
The caller identity in the request is assumed established by the interface. -/
public def retire (state : S) (call : Call) (permitted : Bool) : Retirement × S :=
  match lookup state call with
  | some seen => (.observed seen, state)
  | none =>
    if permitted then
      (.observed .retired,
        { state with retirements := Function.update state.retirements (address call) (some call.request) })
    else (.declined, state)

omit [DecidableEq Operation] in
private theorem lookup_missing (state : S) (call : Call) :
    lookup state call = none ↔
      state.retirements (address call) = none ∧
      state.authority.completion.records (address call) = none := by
  cases recorded : state.retirements (address call) with
  | some _ => simp [lookup, recorded]
  | none =>
    rw [lookup, recorded]
    simpa only [true_and, Option.map_eq_none_iff, address] using
      state.authority.completion.lookupGrantReceipt_eq_none_iff call.key call.operation call.request

private theorem fresh_retirement_state (state : S) (call : Call) (missing : lookup state call = none) :
    retire state call true = (.observed .retired,
      { state with retirements := Function.update state.retirements (address call) (some call.request) }) := by
  simp [retire, missing]

/-- Recording or replaying retirement leaves the whole reservation and
assignment authority intact, including every hold. -/
public theorem retire_preserves_authority (state : S) (call : Call) (permitted : Bool) :
    (retire state call permitted).2.authority = state.authority := by
  cases seen : lookup state call <;> cases permitted <;> simp [retire, seen]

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
    simp [lookup]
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
        rw [same, ((lookup_missing state call).mp seen).1] at recorded
        contradiction
      simpa [Function.update_of_ne different] using recorded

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
    let (result, authority) := state.authority.reserveGrant limit charge authorize eligible
      call.key call.operation call.request
    (.grant result, { state with authority })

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
/-- An initial state has no contradictory retirement records. -/
public theorem initial_coherent
    (authority : ReservedGrant.State Allocation Context Operation Claimant Claim Work) :
    Coherent (State.initial authority) := by
  intro key present
  simp [State.initial] at present

/-- An authorized fresh retirement fills a key that has no comparison record. -/
public theorem retire_preserves_coherence (state : S) (call : Call) (permitted : Bool)
    (coherent : Coherent state) : Coherent (retire state call permitted).2 := by
  cases observed : lookup state call with
  | some _ => simpa [retire, observed] using coherent
  | none =>
    cases permitted with
    | false => simpa [retire, observed] using coherent
    | true =>
      rw [fresh_retirement_state state call observed]
      intro key present
      by_cases same : key = address call
      · simpa [same] using ((lookup_missing state call).mp observed).2
      · exact coherent key (by simpa [Function.update_of_ne same] using present)

private theorem grant_records_other
    (authority : ReservedGrant.State Allocation Context Operation Claimant Claim Work)
    (call : Call) (other : Key × Operation) (distinct : other ≠ address call) :
    (authority.reserveGrant limit charge authorize eligible
      call.key call.operation call.request).2.completion.records other = authority.completion.records other := by
  have unchanged :
      (authority.completion.grant call.key call.operation call.request).2.records other =
        authority.completion.records other := by
    have different : other ≠ (call.key, call.operation) := distinct
    cases existing : authority.completion.records (call.key, call.operation) with
    | none => simp [GrantRecovery.State.grant, GrantRecovery.State.remember, existing,
        Hydra.Semantics.WithReceipts.updateKey, different]
    | some _ => simp [GrantRecovery.State.grant, existing]
  unfold ReservedGrant.State.reserveGrant
  split
  · rfl
  · dsimp only
    split
    · split <;> exact unchanged
    · rfl

/-- Grant operations do not change the retirement map. -/
public theorem submit_preserves_retirements (state : S) (call : Call) :
    (submit limit charge authorize eligible state call).2.retirements = state.retirements := by
  unfold submit
  split <;> rfl

/-- Ordinary granting preserves every retirement and cannot introduce a
comparison at a retired key. -/
public theorem submit_preserves_coherence (state : S) (call : Call) (coherent : Coherent state) :
    Coherent (submit limit charge authorize eligible state call).2 := by
  cases retired : state.retirements (address call) with
  | some prior =>
    simpa [submit, retired] using coherent
  | none =>
    intro key present
    have distinct : key ≠ address call := by
      intro same
      simp [submit, retired, same] at present
    simpa [submit, retired, grant_records_other limit charge authorize eligible
      state.authority call key distinct] using
      coherent key (by simpa [submit, retired] using present)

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
  obtain ⟨notRetired, fresh⟩ := (lookup_missing state call).mp missing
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
  have seen : lookup (submit limit charge authorize eligible state call).2 call =
      some (.comparison (.recorded (.granted assignment))) := by
    simp [submit, lookup, notRetired]
    exact GrantRecovery.State.lookupGrantReceipt_recorded _ _ _ _ _ retained
  obtain ⟨held, dispatch⟩ := state.authority.fresh_grant_installs limit charge authorize eligible
    call.key call.operation call.request assignment fresh accepted
  exact ⟨by simpa [submit, notRetired] using congrArg Submission.grant accepted,
    by simp [retire, seen], by simpa [submit, notRetired] using congrArg Reservation.State.held held,
    by simpa [submit, notRetired] using dispatch⟩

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
  obtain ⟨notRetired, fresh⟩ := (lookup_missing state replacement).mp replacementMissing
  have stillMissing : lookup (retire state old true).2 replacement = none := by
    rw [fresh_retirement_state state old oldMissing]
    apply (lookup_missing _ _).mpr
    exact ⟨by simpa [Function.update_of_ne different] using notRetired, fresh⟩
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
    simp
  exact ⟨submit_retired limit charge authorize eligible _ old retired, installed.1,
    preservesOld, by simpa [retire_preserves_authority] using installed.2.2.1,
    by simpa only [sameGeneration] using installed.2.2.2⟩

end

end Hydra.ProposalRetirement
