module

public import HydraCompletionApi.EvidencedCompletion
public import HydraFoundation.Demand
public import HydraStoreApi.Evaluation
public import Mathlib.Basic.Rel
public import Mathlib.Order.Defs.PartialOrder
import Mathlib.Data.Set.Insert
import Mathlib.Order.Basic
import all HydraCompletionApi.EvidencedCompletion
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Completion

/-! # Standing evaluation demand, shared work, and request resolution
Standing evaluation obligations, run reuse, withdrawal and shared work attribution,
evidenced completion resolution, and request interpretation refinement. -/

namespace Hydra.StandingDemand

variable {Request Id Key Provenance Name Job Diagnostic : Type*}

/-- A policy specifies the permitted pairs of evaluation source occurrence and
effective inputs for each accepted request identity. Evidence is supplied as a
set of evaluation results that qualify for this contract. A citation keeps the
source occurrence of the result it cites. -/
public def discharged (permitted : Request → Set (Id × Key)) :
    Demand (Evaluation.Result Id Key Provenance Name Job Diagnostic) Request :=
  fun results => {request | ∃ result ∈ results, (result.source.id, result.source.effectiveInputs) ∈ permitted request}

/-- The accepted requests for which no qualifying result is known. -/
public def outstanding (permitted : Request → Set (Id × Key)) (accepted : Set Request)
    (results : Set (Evaluation.Result Id Key Provenance Name Job Diagnostic)) : Set Request :=
  accepted \ discharged permitted results

end Hydra.StandingDemand

namespace Hydra.StandingPolicy

variable {Request Work : Type*}

/-- The active request generations that justify this work item. -/
public def reasons (supports : SetRel Request Work) (active : Set Request) (work : Work) : Set Request :=
  active ∩ supports.preimage {work}

public theorem mem_reasons_iff {supports : SetRel Request Work} {active : Set Request} {work : Work} {request : Request} :
    request ∈ reasons supports active work ↔ request ∈ active ∧ (request, work) ∈ supports := by
  simp [reasons, SetRel.mem_preimage]
/-- The work justified by active generations is the relational image.
Membership means that at least one reason remains. -/
public theorem mem_image_iff_reasons {supports : SetRel Request Work} {active : Set Request} {work : Work} :
    work ∈ supports.image active ↔ (reasons supports active work).Nonempty := by
  simp only [SetRel.mem_image, Set.nonempty_def, mem_reasons_iff]
/-- Withdrawing generations removes precisely their own reasons for each work item. -/
private theorem reasons_withdraw (supports : SetRel Request Work) (active withdrawn : Set Request) (work : Work) :
    reasons supports (active \ withdrawn) work = reasons supports active work \ withdrawn := by
  ext request; simp only [mem_reasons_iff, Set.mem_sdiff]; tauto
/-- A previously justified item loses its last reason exactly when every
active generation justifying it was withdrawn. -/
public theorem work_removed_iff (supports : SetRel Request Work) (active withdrawn : Set Request) (work : Work) :
    work ∈ supports.image active \ supports.image (active \ withdrawn) ↔
      (reasons supports active work).Nonempty ∧ reasons supports active work ⊆ withdrawn := by
  rw [Set.mem_sdiff, mem_image_iff_reasons, mem_image_iff_reasons, reasons_withdraw,
    Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty]

end Hydra.StandingPolicy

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
public def WorkerObservation.proposal : WorkerObservation Reference Failure → Option (Evidenced.Decision Reference)
  | .success reference => some (.succeeded reference)
  | .failure _ => some .failed
  | .unconfirmed => none

/-- The application decides which original evidence establishes fulfillment or
definitive failure for this request. A transport diagnostic alone does not
establish either observation. -/
public structure Policy (Principal Intent Claimant Provenance Time Reference Failure : Type*) where
  /-- Interpret positive evidence under the request's intended answer and provenance. -/
  acceptsOutput : Request Principal Intent Time → Attempt Claimant Provenance Time → Reference → Prop
  /-- Interpret negative evidence. This can admit a proven refusal before launch. -/
  establishesFailure : Request Principal Intent Time → Attempt Claimant Provenance Time → Failure → Prop

namespace Request

variable {Principal Intent Claimant Provenance Time Reference Failure : Type*} [Preorder Time]

/-- Restrictions on a successful result concern the cited observation and, if
requested, an independently witnessed execution start. -/
public def fresh (request : Request Principal Intent Time) (attempt : Attempt Claimant Provenance Time) : Prop :=
  (∀ cutoff, request.inputNotBefore = some cutoff → cutoff ≤ attempt.observedInputAt) ∧
  (∀ cutoff, request.startNotBefore = some cutoff → ∃ started, attempt.startedAt = some started ∧ cutoff ≤ started)

/-- Interpret worker evidence for its original generation. Ordinary freshness
requirements constrain success. The failure policy has its own evidence rule. -/
public def admits (request : Request Principal Intent Time)
    (policy : Policy Principal Intent Claimant Provenance Time Reference Failure)
    (attempt : Attempt Claimant Provenance Time) (observed : WorkerObservation Reference Failure) : Prop :=
  attempt.key = request.key ∧ match observed with
    | .success reference => request.fresh attempt ∧ policy.acceptsOutput request attempt reference
    | .failure reason => policy.establishesFailure request attempt reason
    | .unconfirmed => False

/-- Apply the evidence policy before choosing a proposal. Authority to commit
it is checked in the completion history. -/
public noncomputable def propose (request : Request Principal Intent Time)
    (policy : Policy Principal Intent Claimant Provenance Time Reference Failure)
    (attempt : Attempt Claimant Provenance Time) (observed : WorkerObservation Reference Failure) :
    Option (Evidenced.Decision Reference) := by
  classical exact if request.admits policy attempt observed then observed.proposal else none

public theorem propose_eq_some_iff (request : Request Principal Intent Time)
    (policy : Policy Principal Intent Claimant Provenance Time Reference Failure)
    (attempt : Attempt Claimant Provenance Time) (observed : WorkerObservation Reference Failure)
    (decision : Evidenced.Decision Reference) :
    request.propose policy attempt observed = some decision ↔
      request.admits policy attempt observed ∧ observed.proposal = some decision := by
  classical by_cases admitted : request.admits policy attempt observed <;> simp [propose, admitted]

/-- Close a generation through the evidenced authority using the claimant and
assignment that originated the admitted report. Abstention leaves the state
untouched and produces no completion receipt. -/
public noncomputable def resolve (request : Request Principal Intent Time)
    (policy : Policy Principal Intent Claimant Provenance Time Reference Failure)
    (attempt : Attempt Claimant Provenance Time) (observed : WorkerObservation Reference Failure)
    {OperationId Descriptor : Type*} [DecidableEq Claimant] [DecidableEq Reference]
    (state : GrantRecovery.State OperationId Claimant Descriptor (Evidenced.Decision Reference)) :
    Option Authorized.ResolveResult × GrantRecovery.State OperationId Claimant Descriptor (Evidenced.Decision Reference) :=
  match request.propose policy attempt observed with
  | none => (none, state)
  | some decision => (state.resolve attempt.key attempt.claimant attempt.assignment decision).map some id

/-- A lost or ambiguous reply cannot create a terminal decision or a receipt,
even for the currently assigned worker. -/
public theorem resolve_unconfirmed (request : Request Principal Intent Time)
    (policy : Policy Principal Intent Claimant Provenance Time Reference Failure)
    (attempt : Attempt Claimant Provenance Time) {OperationId Descriptor : Type*}
    [DecidableEq Claimant] [DecidableEq Reference]
    (state : GrantRecovery.State OperationId Claimant Descriptor (Evidenced.Decision Reference)) :
    request.resolve policy attempt .unconfirmed state = (none, state) := by simp [resolve, propose, admits]
/-- Admitted evidence composes with the guarded commit. The authority keeps
both the successful decision and the exact reference that the policy approved. -/
public theorem resolve_committed (request : Request Principal Intent Time)
    (policy : Policy Principal Intent Claimant Provenance Time Reference Failure)
    (attempt : Attempt Claimant Provenance Time) (observed : WorkerObservation Reference Failure)
    (decision : Evidenced.Decision Reference) {OperationId Descriptor : Type*}
    [DecidableEq Claimant] [DecidableEq Reference]
    (state : GrantRecovery.State OperationId Claimant Descriptor (Evidenced.Decision Reference))
    (admitted : request.admits policy attempt observed) (proposal : observed.proposal = some decision)
    (commit : ((state.map Evidenced.Decision.status).resolve attempt.key attempt.claimant attempt.assignment decision.status).1 = .committed) :
    let result := request.resolve policy attempt observed state
    result.1 = some .committed ∧ result.2.read request.key = .terminal decision := by
  rw [resolve, (request.propose_eq_some_iff policy attempt observed decision).2 ⟨admitted, proposal⟩, ← admitted.1]
  have recorded := state.resolve_committed attempt.key attempt.claimant attempt.assignment decision commit
  simp [Prod.map, recorded.1, recorded.2]
omit [Preorder Time] in
/-- A principal can withdraw its own exact generation before any worker assignment. -/
public def authorizesWithdrawal (request : Request Principal Intent Time) (key : Key) (principal : Principal) : Prop :=
  key = request.key ∧ principal = request.principal

omit [Preorder Time] in
/-- Withdrawal changes active demand only. It neither stops a running process
nor removes an accepted publication. -/
public noncomputable def withdraw (request : Request Principal Intent Time)
    (key : Key) (principal : Principal) (active : Set Key) : Set Key := by
  classical exact if request.authorizesWithdrawal key principal then active \ {key} else active

omit [Preorder Time] in
/-- An authorized withdrawal removes exactly its own generation from the
reasons for work. -/
public theorem withdrawal_reasons {Work : Type*} (request : Request Principal Intent Time)
    (key : Key) (principal : Principal) (active : Set Key) (supports : SetRel Key Work) (work : Work)
    (authorized : request.authorizesWithdrawal key principal) :
    StandingPolicy.reasons supports (request.withdraw key principal active) work =
      StandingPolicy.reasons supports active work \ {key} := by
  simp only [withdraw, authorized, ↓reduceIte, StandingPolicy.reasons_withdraw]

/-- The provider may abstain. Every offered receipt
must match the original interpretation, including refusal by the guard.
A withdrawal may remove only demand the original owner could withdraw. -/
@[expose] public def NoExtra [DecidableEq Claimant] [DecidableEq Reference]
    (provider : Request Principal Intent Time)
    (rules : Policy Principal Intent Claimant Provenance Time Reference Failure)
    (original : Request Principal Intent Time)
    (policy : Policy Principal Intent Claimant Provenance Time Reference Failure) : Prop :=
  (∀ key owner active, original.withdraw key owner active ⊆ provider.withdraw key owner active) ∧
  ∀ (attempt : Attempt Claimant Provenance Time) (observed : WorkerObservation Reference Failure)
    (OperationId Descriptor : Type) (state : GrantRecovery.State OperationId Claimant Descriptor (Evidenced.Decision Reference)),
    (provider.resolve rules attempt observed state).1 = none ∨
      (provider.resolve rules attempt observed state).1 = (original.resolve policy attempt observed state).1

/-- Compare positive evidence only where both provider freshness checks
pass. Definitive failure has a separate rule, including before execution. -/
@[expose] public def Restricts (provider : Request Principal Intent Time)
    (rules : Policy Principal Intent Claimant Provenance Time Reference Failure)
    (original : Request Principal Intent Time)
    (policy : Policy Principal Intent Claimant Provenance Time Reference Failure) : Prop :=
  provider.key = original.key ∧ provider.principal = original.principal ∧
  ∀ attempt : Attempt Claimant Provenance Time, attempt.key = provider.key →
    (∀ ref, provider.fresh attempt → rules.acceptsOutput provider attempt ref →
      original.fresh attempt ∧ policy.acceptsOutput original attempt ref) ∧
    (∀ reason, rules.establishesFailure provider attempt reason → policy.establishesFailure original attempt reason)

variable {provider middle original : Request Principal Intent Time}
  {rules interim policy : Policy Principal Intent Claimant Provenance Time Reference Failure}

/-- Restricting an already restricted interpretation is safe. -/
public theorem Restricts.trans (first : provider.Restricts rules middle interim)
    (second : middle.Restricts interim original policy) : provider.Restricts rules original policy := by
  refine ⟨first.1.trans second.1, first.2.1.trans second.2.1, fun a eq => ?_⟩
  obtain ⟨pos, neg⟩ := first.2.2 a eq; obtain ⟨out, fail⟩ := second.2.2 a (eq.trans first.1)
  exact ⟨fun r h ok => (pos r h ok).elim (out r), fun r h => fail r (neg r h)⟩
end Request

end Hydra.RequestResolution
