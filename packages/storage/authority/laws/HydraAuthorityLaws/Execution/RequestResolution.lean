module

public import HydraCompletionApi.EvidencedCompletion
public import HydraAuthorityLaws.Execution.StandingPolicy

/-!
# Evidence for resolving a request generation

A report is evidence about one originating grant. The request policy classifies
the observation before the completion authority checks that grant. A caller's
withdrawal is about its own demand and can be used before assigning any worker.
-/

namespace Hydra.RequestResolution

open Completion

/-- The immutable demand of one generation, including optional freshness conditions. -/
public structure Request (Principal Intent Time : Type*) where
  /-- The original request generation. -/
  key : Key
  /-- The principal that owns this demand. -/
  principal : Principal
  /-- The intended answer, such as a selected output and destination. -/
  intent : Intent
  /-- An inclusive lower bound on the requested input observation. -/
  inputNotBefore : Option Time := none
  /-- An independent inclusive lower bound on a witnessed execution start. -/
  startNotBefore : Option Time := none

/-- The attribution checked for a worker observation. The provenance can retain
the exact input and execution occurrence even when the request permits reuse. -/
public structure Attempt (Claimant Provenance Time : Type*) where
  /-- The generation that issued this grant. -/
  key : Key
  /-- The claimant whose grant supplied the observation. -/
  claimant : Claimant
  /-- The assignment within that generation. -/
  assignment : Authorized.Assignment
  /-- The original evidence that the request's policy will interpret. -/
  provenance : Provenance
  /-- The time of the input observation the answer cites. -/
  observedInputAt : Time
  /-- The time of the original execution, when the evidence establishes it. -/
  startedAt : Option Time

/-- A typed report can offer positive or definitive negative evidence. An
unconfirmed observation supplies neither, even if it carries a diagnostic. -/
public inductive WorkerObservation (Reference Failure : Type*) where
  /-- The claimed evidence of fulfillment. -/
  | success (reference : Reference)
  /-- Evidence of a terminal failure or an established refusal before execution. -/
  | failure (reason : Failure)
  /-- The caller did not learn a terminal outcome. -/
  | unconfirmed

/-- A claimed outcome before the request policy and completion guard check it. -/
public def WorkerObservation.proposal : WorkerObservation Reference Failure →
    Option (Evidenced.Decision Reference)
  | .success reference => some (.succeeded reference)
  | .failure _ => some .failed
  | .unconfirmed => none

/-- The application decides which original evidence establishes fulfillment or
definitive failure for this request. A transport diagnostic alone does not
establish either observation. -/
public structure Policy (Principal Intent Claimant Provenance Time Reference Failure : Type*) where
  /-- Interpret positive evidence under the request's intended answer and provenance. -/
  acceptsOutput : Request Principal Intent Time → Attempt Claimant Provenance Time →
    Reference → Prop
  /-- Interpret negative evidence. This can admit a proven refusal before launch. -/
  establishesFailure : Request Principal Intent Time → Attempt Claimant Provenance Time →
    Failure → Prop

namespace Request

variable {Principal Intent Claimant Provenance Time Reference Failure : Type*}
variable [Preorder Time]

/-- Restrictions on a successful result concern the cited observation and, if
requested, an independently witnessed execution start. -/
public def fresh (request : Request Principal Intent Time)
    (attempt : Attempt Claimant Provenance Time) : Prop :=
  (∀ cutoff, request.inputNotBefore = some cutoff → cutoff ≤ attempt.observedInputAt) ∧
  (∀ cutoff, request.startNotBefore = some cutoff →
    ∃ started, attempt.startedAt = some started ∧ cutoff ≤ started)

/-- Interpret worker evidence for its original generation. Ordinary freshness
requirements constrain success. The failure policy has its own evidence rule. -/
public def admits (request : Request Principal Intent Time)
    (policy : Policy Principal Intent Claimant Provenance Time Reference Failure)
    (attempt : Attempt Claimant Provenance Time) (observed : WorkerObservation Reference Failure) : Prop :=
  attempt.key = request.key ∧
    match observed with
    | .success reference => request.fresh attempt ∧ policy.acceptsOutput request attempt reference
    | .failure reason => policy.establishesFailure request attempt reason
    | .unconfirmed => False

/-- Apply the evidence policy before choosing a proposal. Authority to commit
it is checked in the completion history. -/
public noncomputable def propose (request : Request Principal Intent Time)
    (policy : Policy Principal Intent Claimant Provenance Time Reference Failure)
    (attempt : Attempt Claimant Provenance Time) (observed : WorkerObservation Reference Failure) :
    Option (Evidenced.Decision Reference) := by
  classical
  exact if request.admits policy attempt observed then observed.proposal else none

public theorem propose_eq_some_iff (request : Request Principal Intent Time)
    (policy : Policy Principal Intent Claimant Provenance Time Reference Failure)
    (attempt : Attempt Claimant Provenance Time) (observed : WorkerObservation Reference Failure)
    (decision : Evidenced.Decision Reference) :
    request.propose policy attempt observed = some decision ↔
      request.admits policy attempt observed ∧ observed.proposal = some decision := by
  classical
  by_cases admitted : request.admits policy attempt observed <;> simp [propose, admitted]

/-- Close a generation through the evidenced authority using the claimant and
assignment that originated the admitted report. Abstention leaves the state
untouched and produces no completion receipt. -/
public noncomputable def resolve (request : Request Principal Intent Time)
    (policy : Policy Principal Intent Claimant Provenance Time Reference Failure)
    (attempt : Attempt Claimant Provenance Time) (observed : WorkerObservation Reference Failure)
    {OperationId Descriptor : Type*} [DecidableEq Claimant] [DecidableEq Reference]
    (state : Evidenced.State OperationId Claimant Descriptor Reference) :
    Option Authorized.ResolveResult × Evidenced.State OperationId Claimant Descriptor Reference :=
  match request.propose policy attempt observed with
  | none => (none, state)
  | some decision => (state.resolve attempt.key attempt.claimant attempt.assignment decision).map some id

/-- A lost or ambiguous reply cannot create a terminal decision or a receipt,
even for the currently assigned worker. -/
public theorem resolve_unconfirmed (request : Request Principal Intent Time)
    (policy : Policy Principal Intent Claimant Provenance Time Reference Failure)
    (attempt : Attempt Claimant Provenance Time) {OperationId Descriptor : Type*}
    [DecidableEq Claimant] [DecidableEq Reference]
    (state : Evidenced.State OperationId Claimant Descriptor Reference) :
    request.resolve policy attempt .unconfirmed state = (none, state) := by
  simp [resolve, propose, admits]

/-- Reusing an observation as if it were about a different generation does
not even reach the completion guard. -/
public theorem resolve_wrong_generation (request : Request Principal Intent Time)
    (policy : Policy Principal Intent Claimant Provenance Time Reference Failure)
    (attempt : Attempt Claimant Provenance Time) (observed : WorkerObservation Reference Failure)
    {OperationId Descriptor : Type*} [DecidableEq Claimant] [DecidableEq Reference]
    (state : Evidenced.State OperationId Claimant Descriptor Reference)
    (different : attempt.key ≠ request.key) :
    request.resolve policy attempt observed state = (none, state) := by
  simp [resolve, propose, admits, different]

/-- Admitted evidence composes with the guarded commit. The authority keeps
both the successful decision and the exact reference that the policy approved. -/
public theorem resolve_committed (request : Request Principal Intent Time)
    (policy : Policy Principal Intent Claimant Provenance Time Reference Failure)
    (attempt : Attempt Claimant Provenance Time) (observed : WorkerObservation Reference Failure)
    (decision : Evidenced.Decision Reference) {OperationId Descriptor : Type*}
    [DecidableEq Claimant] [DecidableEq Reference]
    (state : Evidenced.State OperationId Claimant Descriptor Reference)
    (admitted : request.admits policy attempt observed)
    (proposal : observed.proposal = some decision)
    (commit : (state.authority.resolve attempt.key attempt.claimant attempt.assignment decision.status).1 =
      .committed) :
    let result := request.resolve policy attempt observed state
    result.1 = some .committed ∧ result.2.read request.key = .terminal decision := by
  have same := admitted.1
  have offered := (request.propose_eq_some_iff policy attempt observed decision).2 ⟨admitted, proposal⟩
  rw [resolve, offered, ← same]
  have recorded := state.resolve_committed attempt.key attempt.claimant attempt.assignment decision commit
  simp [Prod.map, recorded.1, recorded.2]

/-- A correct assignment guard cannot compensate for misclassifying a cut as
definitive failure. If the adapter offers an admitted failure instead of the
unconfirmed observation, the current grant can commit a different read. -/
public theorem misclassified_cut_changes_pending (request : Request Principal Intent Time)
    (policy : Policy Principal Intent Claimant Provenance Time Reference Failure)
    (attempt : Attempt Claimant Provenance Time) (reason : Failure) {OperationId Descriptor : Type*}
    [DecidableEq Claimant] [DecidableEq Reference]
    (state : Evidenced.State OperationId Claimant Descriptor Reference)
    (pending : state.read request.key = .pending)
    (admitted : request.admits policy attempt (.failure reason))
    (commit : (state.authority.resolve attempt.key attempt.claimant attempt.assignment
      (Evidenced.Decision.failed : Evidenced.Decision Reference).status).1 = .committed) :
    (request.resolve policy attempt .unconfirmed state).2.read request.key = .pending ∧
      (request.resolve policy attempt (.failure reason) state).2.read request.key = .terminal .failed := by
  refine ⟨by simpa [resolve_unconfirmed] using pending, ?_⟩
  exact (request.resolve_committed policy attempt (.failure reason) .failed state admitted rfl commit).2

omit [Preorder Time] in
/-- A principal can withdraw its own exact generation before any worker assignment. -/
public def authorizesWithdrawal (request : Request Principal Intent Time)
    (key : Key) (principal : Principal) : Prop :=
  key = request.key ∧ principal = request.principal

omit [Preorder Time] in
/-- Withdrawal changes active demand only. It neither stops a running process
nor removes an accepted publication. -/
public noncomputable def withdraw (request : Request Principal Intent Time)
    (key : Key) (principal : Principal) (active : Set Key) : Set Key := by
  classical
  exact if request.authorizesWithdrawal key principal then active \ {key} else active

omit [Preorder Time] in
/-- A withdrawal without authority leaves the current demand intact. -/
public theorem withdrawal_without_authority (request : Request Principal Intent Time)
    (key : Key) (principal : Principal) (active : Set Key)
    (refused : ¬ request.authorizesWithdrawal key principal) :
    request.withdraw key principal active = active := by
  simp [withdraw, refused]

omit [Preorder Time] in
/-- An authorized withdrawal removes exactly its own generation from the
reasons for work. -/
public theorem withdrawal_reasons {Work : Type*} (request : Request Principal Intent Time)
    (key : Key) (principal : Principal) (active : Set Key) (supports : SetRel Key Work) (work : Work)
    (authorized : request.authorizesWithdrawal key principal) :
    StandingPolicy.reasons supports (request.withdraw key principal active) work =
      StandingPolicy.reasons supports active work \ {key} := by
  simp only [withdraw, authorized, ↓reduceIte, StandingPolicy.reasons_withdraw]

omit [Preorder Time] in
/-- An authorized withdrawal leaves the work supported by a different active
generation, even when both generations used the same execution. -/
public theorem withdrawal_preserves_other_reason {Work : Type*}
    (request : Request Principal Intent Time) (key : Key) (principal : Principal)
    (active : Set Key) (supports : SetRel Key Work) (work : Work) (other : Key)
    (authorized : request.authorizesWithdrawal key principal)
    (different : other ≠ key)
    (remaining : other ∈ StandingPolicy.reasons supports active work) :
    work ∈ supports.image (request.withdraw key principal active) := by
  rw [StandingPolicy.mem_image_iff_reasons, request.withdrawal_reasons key principal active supports work authorized]
  exact ⟨other, remaining, by simpa only [Set.mem_singleton_iff] using different⟩

/-- Even identical positive evidence can justify a request for a fresh input
observation while failing the stronger request for a fresh execution. -/
public theorem fresh_input_does_not_imply_fresh_execution :
    let request : Request Unit Unit Nat := ⟨⟨0, 0⟩, (), (), some 2, none⟩
    let attempt : Attempt Unit Unit Nat := ⟨request.key, (), 0, (), 2, some 1⟩
    let policy : Policy Unit Unit Unit Unit Nat Unit Unit := ⟨fun _ _ _ => True, fun _ _ _ => False⟩
    request.admits policy attempt (.success ()) ∧
      ¬ ({ request with startNotBefore := some 2 } : Request Unit Unit Nat).admits policy attempt (.success ()) := by
  simp [admits, fresh]

end Request

end Hydra.RequestResolution
