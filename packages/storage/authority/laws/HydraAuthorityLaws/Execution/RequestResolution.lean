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

/-- Combining evidence batches leaves outstanding exactly the requests neither
batch discharges. Each result retains the correlation between its occurrence
and its effective inputs. -/
public theorem outstanding_union (permitted : Request → Set (Id × Key)) (accepted : Set Request)
    (left right : Set (Evaluation.Result Id Key Provenance Name Job Diagnostic)) :
    outstanding permitted accepted (left ∪ right) =
      outstanding permitted accepted left ∩ outstanding permitted accepted right := by
  ext request; simp only [outstanding, discharged, Set.mem_sdiff, Set.mem_ofPred_eq,
    Set.mem_union, Set.mem_inter_iff, or_and_right, exists_or, not_or]; tauto
/-- A result for the later revision meets both recheck cutoffs. Requiring the
same cutoffs and each request's pinned revision leaves the earlier request
outstanding. Here `false` names the first trigger and its revision, and `true`
names the second trigger and its revision. -/
public theorem one_observation_distinguishes_standing_policies :
    let laterResult : Evaluation.Result Nat Bool Unit Unit Unit Unit :=
      ⟨⟨1, true, ()⟩, ⟨fun _ => some (.ok ()), Set.univ⟩⟩
    outstanding (fun trigger : Bool => {source : Nat × Bool | (if trigger then 1 else 0) ≤ source.1})
      Set.univ {laterResult} = ∅ ∧
    outstanding (fun trigger : Bool => {source : Nat × Bool |
      (if trigger then 1 else 0) ≤ source.1 ∧ source.2 = trigger}) Set.univ {laterResult} = {false} := by
  dsimp only; constructor <;> ext trigger <;> cases trigger <;> simp [outstanding, discharged, Set.mem_singleton_iff]

end Hydra.StandingDemand

namespace Hydra.JobsetRun

open Hydra.Evaluation (Result)
open Hydra.StandingDemand (discharged outstanding)

variable {Request Id Key Provenance Name Job Diagnostic : Type*}

/-- Reusing every admitted discharge of one request for another is valid
exactly when every possible result that qualifies for the first also qualifies
for the second. The implication can hold even if no result yet exists. -/
public theorem discharge_implication_iff (permitted : Request → Set (Id × Key))
    (possible : Set (Result Id Key Provenance Name Job Diagnostic)) (current incoming : Request) :
    (∀ observed ⊆ possible, current ∈ discharged permitted observed → incoming ∈ discharged permitted observed) ↔
    (∀ result ∈ possible, (result.source.id, result.source.effectiveInputs) ∈ permitted current →
      (result.source.id, result.source.effectiveInputs) ∈ permitted incoming) :=
  ⟨fun imp r adm q => have ⟨_, only, nq⟩ := imp {r} (Set.singleton_subset_iff.mpr adm) ⟨r, Set.mem_singleton r, q⟩
    Set.mem_singleton_iff.mp only ▸ nq,
   fun imp _ sub ⟨r, seen, q⟩ => ⟨r, seen, imp r (sub seen) q⟩⟩
/-- A qualifying evidence batch for one fixed source discharges exactly the
requests permitting that source when the batch is nonempty. -/
public theorem outstanding_at_fixed_source (permitted : Request → Set (Id × Key)) (accepted : Set Request)
    (results : Set (Result Id Key Provenance Name Job Diagnostic)) (source : Id × Key)
    (fixed : ∀ result ∈ results, (result.source.id, result.source.effectiveInputs) = source) :
    outstanding permitted accepted results = accepted \ {request | results.Nonempty ∧ source ∈ permitted request} :=
  congrArg (accepted \ ·) (Set.ext fun _ =>
    ⟨fun ⟨r, s, q⟩ => ⟨⟨r, s⟩, fixed r s ▸ q⟩, fun ⟨⟨r, s⟩, p⟩ => ⟨r, s, (fixed r s).symm ▸ p⟩⟩)
/-- Evidence from a run at a fixed source can meet an earlier recheck covered
by that source and still leave a later accepted recheck outstanding. This
holds even when the effective revision is permitted by both requests. -/
public theorem earlier_run_leaves_recheck_outstanding [Preorder Id]
    (cutoff : Request → Id) (inputs : Request → Set Key) (accepted : Set Request)
    (results : Set (Result Id Key Provenance Name Job Diagnostic)) (source : Id × Key)
    (fixed : ∀ result ∈ results, (result.source.id, result.source.effectiveInputs) = source)
    (evidence : results.Nonempty) (current incoming : Request)
    (currentAccepted : current ∈ accepted) (incomingAccepted : incoming ∈ accepted)
    (meetsCurrent : cutoff current ≤ source.1) (currentInput : source.2 ∈ inputs current)
    (beforeIncoming : source.1 < cutoff incoming) :
    let permitted := fun request => {pair : Id × Key | cutoff request ≤ pair.1 ∧ pair.2 ∈ inputs request}
    let remaining := outstanding permitted accepted results
    current ∈ accepted \ remaining ∧ incoming ∈ remaining := by
  intro permitted remaining
  change current ∈ accepted \ outstanding permitted accepted results ∧ incoming ∈ outstanding permitted accepted results
  rw [outstanding_at_fixed_source permitted accepted results source fixed]
  exact ⟨⟨currentAccepted, fun s => s.2 ⟨evidence, meetsCurrent, currentInput⟩⟩,
    ⟨incomingAccepted, fun a => (not_le_of_gt beforeIncoming) a.2.1⟩⟩

end Hydra.JobsetRun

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
public theorem reasons_withdraw (supports : SetRel Request Work) (active withdrawn : Set Request) (work : Work) :
    reasons supports (active \ withdrawn) work = reasons supports active work \ withdrawn := by
  ext request; simp only [mem_reasons_iff, Set.mem_sdiff]; tauto
/-- A previously justified item loses its last reason exactly when every
active generation justifying it was withdrawn. -/
public theorem work_removed_iff (supports : SetRel Request Work) (active withdrawn : Set Request) (work : Work) :
    work ∈ supports.image active \ supports.image (active \ withdrawn) ↔
      (reasons supports active work).Nonempty ∧ reasons supports active work ⊆ withdrawn := by
  rw [Set.mem_sdiff, mem_image_iff_reasons, mem_image_iff_reasons, reasons_withdraw,
    Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty]

variable {Id Key Provenance Name Job Diagnostic : Type*}

/-- Accepted requests that still need evidence determine the standing work
obligations at this observation. -/
public abbrev outstandingWork (supports : SetRel Request Work) (permitted : Request → Set (Id × Key))
    (accepted : Set Request) (observed : Set (Evaluation.Result Id Key Provenance Name Job Diagnostic)) : Set Work :=
  supports.image (StandingDemand.outstanding permitted accepted observed)

/-- Withdrawal and reconciliation commute at the level of request identities.
Qualifying evidence and prior request attribution are unchanged. -/
public theorem outstanding_withdraw (permitted : Request → Set (Id × Key)) (accepted withdrawn : Set Request)
    (observed : Set (Evaluation.Result Id Key Provenance Name Job Diagnostic)) :
    StandingDemand.outstanding permitted (accepted \ withdrawn) observed =
      StandingDemand.outstanding permitted accepted observed \ withdrawn := by
  simp only [StandingDemand.outstanding, Set.sdiff_sdiff, Set.union_comm]
/-- A withdrawal can remove standing work only by removing every one of its
outstanding reasons at the same evidence observation. -/
public theorem outstandingWork_removed_iff (supports : SetRel Request Work)
    (permitted : Request → Set (Id × Key)) (accepted withdrawn : Set Request)
    (observed : Set (Evaluation.Result Id Key Provenance Name Job Diagnostic)) (work : Work) :
    work ∈ outstandingWork supports permitted accepted observed \
      outstandingWork supports permitted (accepted \ withdrawn) observed ↔
      let priorReasons := reasons supports (StandingDemand.outstanding permitted accepted observed) work
      priorReasons.Nonempty ∧ priorReasons ⊆ withdrawn := by
  simp only [outstandingWork, outstanding_withdraw]
  exact work_removed_iff supports (StandingDemand.outstanding permitted accepted observed) withdrawn work
/-- Combining two evidence batches retains work with an accepted reason
that survives both batches. The common reason is one request generation. -/
public theorem mem_outstandingWork_union_iff (supports : SetRel Request Work)
    (permitted : Request → Set (Id × Key)) (accepted : Set Request)
    (left right : Set (Evaluation.Result Id Key Provenance Name Job Diagnostic)) (work : Work) :
    work ∈ outstandingWork supports permitted accepted (left ∪ right) ↔
      (reasons supports (StandingDemand.outstanding permitted accepted left) work ∩
        reasons supports (StandingDemand.outstanding permitted accepted right) work).Nonempty := by
  simp only [outstandingWork, StandingDemand.outstanding_union, mem_image_iff_reasons,
    Set.nonempty_def, Set.mem_inter_iff, mem_reasons_iff]
  exact ⟨fun ⟨r, ⟨l, ri⟩, j⟩ => ⟨r, ⟨l, j⟩, ri, j⟩, fun ⟨r, ⟨l, j⟩, ri, _⟩ => ⟨r, ⟨l, ri⟩, j⟩⟩
/-- Two generations can justify the same item. Each evidence batch can
leave a different reason active, while the union discharges both. -/
public theorem work_projection_loses_reconciliation :
    let evidence (id : Bool) : Evaluation.Result Bool Unit Unit Unit Unit Unit :=
      ⟨⟨id, (), ()⟩, ⟨fun _ => some (.ok ()), Set.univ⟩⟩
    let permitted (request : Bool) : Set (Bool × Unit) := {(request, ())}
    let supports : SetRel Bool Unit := Set.univ
    () ∈ outstandingWork supports permitted Set.univ {evidence false} ∧
      () ∈ outstandingWork supports permitted Set.univ {evidence true} ∧
      () ∉ outstandingWork supports permitted Set.univ ({evidence false} ∪ {evidence true}) := by
  simp only [outstandingWork, SetRel.mem_image, StandingDemand.outstanding, StandingDemand.discharged,
    Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_univ, Set.mem_singleton_iff, Set.mem_union, true_and, and_true]
  refine ⟨⟨true, fun ⟨_, rfl, inc⟩ => Bool.noConfusion (Prod.mk.inj inc).1⟩,
    ⟨false, fun ⟨_, rfl, inc⟩ => Bool.noConfusion (Prod.mk.inj inc).1⟩, fun ⟨req, still⟩ => ?_⟩
  cases req <;> first | exact still ⟨_, Or.inl rfl, rfl⟩ | exact still ⟨_, Or.inr rfl, rfl⟩
/-- Equal active generations and equal work sets can have different results
after withdrawal. An implementation must retain evidence of who justifies
the work to preserve this operation. -/
public theorem work_projection_loses_withdrawal :
    let shared : SetRel Bool Bool := {(false, false), (true, false), (true, true)}
    let separate : SetRel Bool Bool := {(false, false), (true, true)}
    shared.image Set.univ = separate.image Set.univ ∧
      false ∈ shared.image (Set.univ \ {false}) ∧ false ∉ separate.image (Set.univ \ {false}) := by
  refine ⟨?_, SetRel.mem_image.mpr ⟨true, by simp, by simp⟩, fun ⟨r, _, _⟩ => by cases r <;> simp_all⟩
  ext w; rw [SetRel.mem_image, SetRel.mem_image]
  exact ⟨fun _ => ⟨w, Set.mem_univ _, by cases w <;> simp⟩,
    fun ⟨r, a, s⟩ => ⟨r, a, by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at s; exact s.elim Or.inl (Or.inr ∘ Or.inr)⟩⟩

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
    request.resolve policy attempt .unconfirmed state = (none, state) := by simp [resolve, propose, admits]
/-- Reusing an observation as if it were about a different generation does
not even reach the completion guard. -/
public theorem resolve_wrong_generation (request : Request Principal Intent Time)
    (policy : Policy Principal Intent Claimant Provenance Time Reference Failure)
    (attempt : Attempt Claimant Provenance Time) (observed : WorkerObservation Reference Failure)
    {OperationId Descriptor : Type*} [DecidableEq Claimant] [DecidableEq Reference]
    (state : Evidenced.State OperationId Claimant Descriptor Reference) (different : attempt.key ≠ request.key) :
    request.resolve policy attempt observed state = (none, state) := by simp [resolve, propose, admits, different]
/-- Admitted evidence composes with the guarded commit. The authority keeps
both the successful decision and the exact reference that the policy approved. -/
public theorem resolve_committed (request : Request Principal Intent Time)
    (policy : Policy Principal Intent Claimant Provenance Time Reference Failure)
    (attempt : Attempt Claimant Provenance Time) (observed : WorkerObservation Reference Failure)
    (decision : Evidenced.Decision Reference) {OperationId Descriptor : Type*}
    [DecidableEq Claimant] [DecidableEq Reference]
    (state : Evidenced.State OperationId Claimant Descriptor Reference)
    (admitted : request.admits policy attempt observed) (proposal : observed.proposal = some decision)
    (commit : (state.authority.resolve attempt.key attempt.claimant attempt.assignment decision.status).1 = .committed) :
    let result := request.resolve policy attempt observed state
    result.1 = some .committed ∧ result.2.read request.key = .terminal decision := by
  rw [resolve, (request.propose_eq_some_iff policy attempt observed decision).2 ⟨admitted, proposal⟩, ← admitted.1]
  have recorded := state.resolve_committed attempt.key attempt.claimant attempt.assignment decision commit
  simp [Prod.map, recorded.1, recorded.2]
/-- A correct assignment guard cannot compensate for misclassifying a cut as
definitive failure. If the adapter offers an admitted failure instead of the
unconfirmed observation, the current grant can commit a different read. -/
public theorem misclassified_cut_changes_pending (request : Request Principal Intent Time)
    (policy : Policy Principal Intent Claimant Provenance Time Reference Failure)
    (attempt : Attempt Claimant Provenance Time) (reason : Failure) {OperationId Descriptor : Type*}
    [DecidableEq Claimant] [DecidableEq Reference]
    (state : Evidenced.State OperationId Claimant Descriptor Reference) (pending : state.read request.key = .pending)
    (admitted : request.admits policy attempt (.failure reason))
    (commit : (state.authority.resolve attempt.key attempt.claimant attempt.assignment
      (Evidenced.Decision.failed : Evidenced.Decision Reference).status).1 = .committed) :
    (request.resolve policy attempt .unconfirmed state).2.read request.key = .pending ∧
      (request.resolve policy attempt (.failure reason) state).2.read request.key = .terminal .failed :=
  ⟨by simpa [resolve_unconfirmed] using pending,
   (request.resolve_committed policy attempt (.failure reason) .failed state admitted rfl commit).2⟩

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
/-- A withdrawal without authority leaves the current demand intact. -/
public theorem withdrawal_without_authority (request : Request Principal Intent Time)
    (key : Key) (principal : Principal) (active : Set Key) (refused : ¬ request.authorizesWithdrawal key principal) :
    request.withdraw key principal active = active := by simp [withdraw, refused]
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
    (authorized : request.authorizesWithdrawal key principal) (different : other ≠ key)
    (remaining : other ∈ StandingPolicy.reasons supports active work) :
    work ∈ supports.image (request.withdraw key principal active) := by
  rw [StandingPolicy.mem_image_iff_reasons, request.withdrawal_reasons key principal active supports work authorized]
  exact ⟨other, remaining, by simpa using different⟩
/-- Even identical positive evidence can justify a request for a fresh input
observation while failing the stronger request for a fresh execution. -/
public theorem fresh_input_does_not_imply_fresh_execution :
    let request : Request Unit Unit Nat := ⟨⟨0, 0⟩, (), (), some 2, none⟩
    let attempt : Attempt Unit Unit Nat := ⟨request.key, (), 0, (), 2, some 1⟩
    let policy : Policy Unit Unit Unit Unit Nat Unit Unit := ⟨fun _ _ _ => True, fun _ _ _ => False⟩
    request.admits policy attempt (.success ()) ∧
      ¬ ({ request with startNotBefore := some 2 } : Request Unit Unit Nat).admits policy attempt (.success ()) := by
  simp [admits, fresh]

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
    (OperationId Descriptor : Type) (state : Evidenced.State OperationId Claimant Descriptor Reference),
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
/-- One-sided restriction preserves every withdrawal, including refusal.
This part of the request can therefore be substituted throughout a replay
even though the provider may abstain on a completion. -/
public theorem Restricts.withdraw_eq (h : provider.Restricts rules original policy) :
    provider.withdraw = original.withdraw := by
  obtain ⟨key, owner, _⟩ := h; funext k p active
  have same : provider.authorizesWithdrawal k p ↔ original.authorizesWithdrawal k p := by
    simp [authorizesWithdrawal, key, owner]
  by_cases allowed : provider.authorizesWithdrawal k p
  · simp [withdraw, allowed, same.mp allowed]
  · simp [withdraw, allowed, mt same.mpr allowed]

variable [DecidableEq Claimant] [DecidableEq Reference]

private theorem receipt_iff (r : Request Principal Intent Time)
    (p : Policy Principal Intent Claimant Provenance Time Reference Failure)
    (a : Attempt Claimant Provenance Time) (o : WorkerObservation Reference Failure)
    (s : Evidenced.State Unit Claimant Unit Reference) :
    (r.resolve p a o s).1 ≠ none ↔ r.admits p a o := by
  classical by_cases ok : r.admits p a o
  · cases o with | unconfirmed => simp [admits] at ok | success | failure => simp [resolve, propose, ok, WorkerObservation.proposal]
  · simp [resolve, propose, ok]

private theorem NoExtra.admits (h : provider.NoExtra rules original policy)
    (a : Attempt Claimant Provenance Time) (o : WorkerObservation Reference Failure)
    (ok : provider.admits rules a o) : original.admits policy a o := by
  let s : Evidenced.State Unit Claimant Unit Reference := .empty
  have receipt := (receipt_iff provider rules a o s).mpr ok
  rcases h.2 a o Unit Unit s with missed | eq
  · exact False.elim (receipt missed)
  · exact (receipt_iff original policy a o s).mp (eq ▸ receipt)

/-- Comparing withdrawals and optional receipts suffices to recover the
authority and the evidence tests. A probe on an empty history distinguishes
abstention from an attempted but refused commit. -/
public theorem noExtra_iff :
    provider.NoExtra rules original policy ↔ provider.Restricts rules original policy := by
  constructor
  · intro h
    have owner : original.authorizesWithdrawal provider.key provider.principal := by
      by_contra denied
      have inc := h.1 provider.key provider.principal {provider.key}
      rw [withdrawal_without_authority _ _ _ _ denied] at inc
      have mem := inc (Set.mem_singleton provider.key); simp [withdraw, authorizesWithdrawal] at mem
    exact ⟨owner.1, owner.2, fun a eq =>
      ⟨fun r fresh ok => (h.admits a (.success r) ⟨eq, fresh, ok⟩).2,
       fun f ok => (h.admits a (.failure f) ⟨eq, ok⟩).2⟩⟩
  · refine fun h => ⟨fun _ _ _ => by rw [h.withdraw_eq], fun a o _ _ state => ?_⟩
    by_cases ok : provider.admits rules a o
    · obtain ⟨pos, neg⟩ := h.2.2 a ok.1
      have yes : original.admits policy a o := ⟨ok.1.trans h.1, match o with
        | .success r => pos r ok.2.1 ok.2.2 | .failure f => neg f ok.2 | .unconfirmed => ok.2⟩
      exact Or.inr (by simp [resolve, propose, ok, yes])
    · exact Or.inl (by simp [resolve, propose, ok])
/-- Agreement both ways preserves the full transition for every choice of
operation and descriptor. Thus the next comparison can again start from a
common authority. A one-sided restriction can leave a request pending. -/
public theorem resolve_eq_of_mutual {OperationId Descriptor : Type*}
    (forward : provider.NoExtra rules original policy) (back : original.NoExtra policy provider rules)
    (a : Attempt Claimant Provenance Time) (o : WorkerObservation Reference Failure)
    (state : Evidenced.State OperationId Claimant Descriptor Reference) :
    provider.resolve rules a o state = original.resolve policy a o state := by
  by_cases yes : provider.admits rules a o <;> simp [resolve, propose, yes,
    by first | exact forward.admits a o yes | exact mt (back.admits a o) yes]
/-- The same current claimant and assignment can authorize an answer
under a relaxed start cutoff. Changing the owner under the same key
also changes which withdrawal removes the reason for work. -/
public theorem same_grant_changes_decision :
    let k : Key := ⟨0, 0⟩
    let original : Request Bool Unit Nat := ⟨k, false, (), some 2, some 2⟩
    let provider : Request Bool Unit Nat := { original with principal := true, startNotBefore := none }
    let initial : Evidenced.State Unit Unit Unit Bool := .empty
    let s := ((initial.reserve k).grant k () ⟨(), none, ()⟩).2
    let a : Attempt Unit Unit Nat := ⟨k, (), 0, (), 2, some 1⟩
    let rules : Policy Bool Unit Unit Unit Nat Bool Unit := ⟨fun _ _ ref => ref = true, fun _ _ _ => False⟩
    let accepted := provider.resolve rules a (.success true) s
    original.withdraw k true {k} = {k} ∧ provider.withdraw k true {k} = ∅ ∧
      original.resolve rules a (.success true) s = (none, s) ∧ s.read k = .pending ∧
      accepted.1 = some .committed ∧ accepted.2.read k = .terminal (.succeeded true) := by
  intro k original provider initial s a rules
  have yes : provider.admits rules a (.success true) := by simp [admits, fresh, provider, original, a, rules]
  have no : ¬ original.admits rules a (.success true) := by simp [admits, fresh, original, a]
  simp only [resolve, propose, yes, no, ↓reduceIte]
  refine ⟨?_, ?_, trivial, rfl, rfl, rfl⟩ <;> simp [withdraw, authorizesWithdrawal, original, provider]
/-- Comparing one call at a common prestate does not suffice across a
sequence. Abstaining on a failure permits a later success that conflicts
with the original decision. No assumption about consistent reports is made. -/
public theorem abstention_changes_history :
    let req : Request Unit Unit Nat := ⟨⟨1, 0⟩, (), (), none, none⟩
    let original : Policy Unit Unit Unit Unit Nat Bool Unit := ⟨fun _ _ _ => True, fun _ _ _ => True⟩
    let strict := { original with establishesFailure := fun _ _ _ => False }
    let a : Attempt Unit Unit Nat := ⟨req.key, (), 0, (), 10, none⟩
    let initial : Evidenced.State Unit Unit Unit Bool := .empty
    let s := ((initial.reserve req.key).grant req.key () ⟨(), none, ()⟩).2
    let fail := fun p => req.resolve p a (.failure ()) s
    let next := fun p => req.resolve p a (.success true) (fail p).2
    req.NoExtra strict req original ∧ (fail original).1 = some .committed ∧ (fail strict).1 = none ∧
      (next strict).1 = some .committed ∧ (next original).1 = some .conflict ∧
      (next strict).2.read req.key = .terminal (.succeeded true) ∧
      (next original).2.read req.key = .terminal .failed := by
  intro req original strict a initial s fail next
  rw [noExtra_iff]
  simp [next, fail, resolve, propose, admits, fresh, Restricts, original, strict, a, req, WorkerObservation.proposal]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Request

end Hydra.RequestResolution
