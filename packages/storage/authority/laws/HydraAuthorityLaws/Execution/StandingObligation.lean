module

public import HydraAuthorityLaws.Execution.RequestResolution
public import HydraSemantics.TwoStageLedger
public import HydraAuthority.WorkerExecution
import all HydraAuthority.WorkerExecution
import all HydraAuthorityLaws.Execution.RequestResolution
import all HydraCompletionApi.EvidencedCompletion
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Completion

/-! One-shot realization and delivery obligations selected from qualified
evaluation reports. A reason is a subscriber generation together with the
exact occurrence. The shared work relation can map several outputs, sources
or destinations to the same execution. -/

namespace Hydra.StandingObligation

open Completion (Key)
open RequestResolution (Request)
open WorkerExecution (Phase Event)
open Hydra.Semantics
open Hydra.Semantics.TwoStageLedger (Journal Change)

section Selection

variable {Id Input Provenance Name Job Diagnostic Output Destination : Type*}

/-- Retry identity for one requested effect under a source-pair policy.
The source identifier must distinguish all occurrences the policy counts. -/
public structure Citation (Id Input Name Job Output Destination : Type*) where
  /-- Original source occurrence paired with its effective inputs. -/
  source : Id × Input
  /-- Name in that discovery. -/
  name : Name
  /-- The actual job returned at the name. -/
  job : Job
  /-- One selected output of this job. -/
  output : Output
  /-- Destination bound by this standing policy. -/
  destination : Destination

/-- Select one generation's exact requested outputs from qualifying evidence.
The selector fixes permitted sources, names, outputs and destinations. -/
public def select
    (wants : Key → Id × Input → Name → Output → Destination → Prop) (outputs : Job → Set Output)
    (results : Set (Evaluation.Result Id Input Provenance Name Job Diagnostic)) :
    Set (Key × Citation Id Input Name Job Output Destination) :=
  {p | wants p.1 p.2.source p.2.name p.2.output p.2.destination ∧
    p.2.output ∈ outputs p.2.job ∧ ∃ r ∈ results,
      (r.source.id, r.source.effectiveInputs) = p.2.source ∧ r.discovery.lookup p.2.name = .present p.2.job}

/-- One and the same result must supply the exact pair and the positive
job. Missing coverage alone does not block a reported job. -/
public theorem select_iff
    {wants : Key → Id × Input → Name → Output → Destination → Prop} {outputs : Job → Set Output}
    {results : Set (Evaluation.Result Id Input Provenance Name Job Diagnostic)}
    {key : Key} {c : Citation Id Input Name Job Output Destination} :
    (key,c) ∈ select wants outputs results ↔
      wants key c.source c.name c.output c.destination ∧ c.output ∈ outputs c.job ∧
        ∃ r ∈ results, (r.source.id, r.source.effectiveInputs) = c.source ∧
          r.discovery.report c.name = some (.ok c.job) := by
  simp only [select, Set.mem_ofPred_eq, Evaluation.Discovery.lookup_present_iff]

end Selection

variable {Occurrence Work Principal Intent : Type*}

/-- A half-open service window per immutable reason, and every execution
that the policy protects on its behalf. -/
public structure Policy (Occurrence Work : Type*) where
  /-- First eligible observation. -/
  opens : Key × Occurrence → Nat
  /-- First observation beyond the promise. -/
  expires : Key × Occurrence → Nat
  /-- The complete sharing relation for the scoped work identities. -/
  supports : SetRel (Key × Occurrence) Work

/-- Recovered, unacknowledged occurrences in the current service window
justify every associated work item. Withdrawal is applied separately. -/
public def owing (policy : Policy Occurrence Work)
    (journal : TwoStageLedger.Journal (Key × Occurrence)) (now : Nat) : SetRel Key Work :=
  {p | ∃ c, (p.1,c) ∈ journal.recover.pending ∧
    policy.opens (p.1,c) ≤ now ∧ now < policy.expires (p.1,c) ∧ ((p.1,c),p.2) ∈ policy.supports}

variable {policy : Policy Occurrence Work} {journal : TwoStageLedger.Journal (Key × Occurrence)}
  {now : Nat} {active : Set Key} {key : Key} {c : Occurrence} {work : Work}

/-- Exact recovery at the effect from the underlying occurrence and receipt
records. A receipt for another subscriber or output cannot stand in. -/
private theorem reason_iff :
    key ∈ StandingPolicy.reasons (owing policy journal now) active work ↔
      key ∈ active ∧ ∃ c, (key,c) ∈ journal.occurred ∧ (key,c) ∉ journal.acknowledged ∧
        policy.opens (key,c) ≤ now ∧ now < policy.expires (key,c) ∧ ((key,c),work) ∈ policy.supports := by
  simp only [StandingPolicy.mem_reasons_iff, owing, TwoStageLedger.Journal.recover,
    TwoStageLedger.Journal.pending, Set.mem_ofPred_eq, Set.mem_sdiff, and_assoc]
/-- Record or retry a selected batch. Previously accepted receipts survive. -/
private theorem pending_record {batch : Set (Key × Occurrence)} :
    (key,c) ∈ (journal.record batch).recover.pending ↔
      ((key,c) ∈ journal.occurred ∨ (key,c) ∈ batch) ∧ (key,c) ∉ journal.acknowledged := Iff.rfl

/-- Recheck the complete relation at the execution boundary. Permission
includes any independent requirements for interrupting this execution. -/
public noncomputable def reconcile (permission : Prop) (supports : SetRel Key Work)
    (active : Set Key) (work : Work) (phase : Phase) : Phase := by
  classical exact if permission ∧ work ∉ supports.image active then phase.advance (.revoke : Event Unit) else phase

private theorem reconcile_pending_iff (permission : Prop) (supports : SetRel Key Work) (active : Set Key) (work : Work) :
    reconcile permission supports active work .pending = .quiescent ↔ permission ∧ work ∉ supports.image active := by
  classical unfold reconcile; split <;> simp_all [Phase.advance]

variable {Time : Type*} {request : Request Principal Intent Time} {principal : Principal}
  {permission : Prop} {supports : SetRel Key Work}

/-- A pending permission is retired after authorized withdrawal exactly
when no other subscriber remains and the separate permission holds.
The withdrawn generation need not itself have supported this execution. -/
public theorem retire_iff (authorized : request.authorizesWithdrawal key principal) :
    reconcile permission supports (request.withdraw key principal active) work .pending = .quiescent ↔
      permission ∧ StandingPolicy.reasons supports active work ⊆ {key} := by
  rw [reconcile_pending_iff, StandingPolicy.mem_image_iff_reasons,
    request.withdrawal_reasons key principal active supports work authorized,
    Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty]
/-- Re-recording a delayed report cannot reactivate a withdrawn generation. -/
public theorem withdrawn (authorized : request.authorizesWithdrawal key principal) (batch : Set (Key × Occurrence)) :
    key ∉ StandingPolicy.reasons (owing policy (journal.record batch) now) (request.withdraw key principal active) work := by
  rw [request.withdrawal_reasons key principal active _ _ authorized]; exact fun h => h.2 rfl
/-- At expiry all reasons for this execution may have lapsed even if
a delayed batch has just been recorded. No acknowledgement is fabricated. -/
public theorem expired {batch : Set (Key × Occurrence)}
    (lapsed : ∀ k x, ((k,x),work) ∈ policy.supports → policy.expires (k,x) ≤ now)
    (selected : (key,c) ∈ batch) (unpaid : (key,c) ∉ journal.acknowledged) :
    (key,c) ∈ (journal.record batch).recover.pending ∧ work ∉ (owing policy (journal.record batch) now).image active :=
  ⟨pending_record.mpr ⟨Or.inr selected, unpaid⟩, fun h => by
    obtain ⟨_, r⟩ := StandingPolicy.mem_image_iff_reasons.mp h
    obtain ⟨_, x, _, _, _, before, cover⟩ := reason_iff.mp r
    exact before.not_ge (lapsed _ x cover)⟩

section Discovery

variable {Id Input Provenance Name Job Diagnostic Output Destination : Type*}
  {wants : Key → Id × Input → Name → Output → Destination → Prop} {outputs : Job → Set Output}
  {results : Set (Evaluation.Result Id Input Provenance Name Job Diagnostic)}
  {citation : Citation Id Input Name Job Output Destination}

end Discovery

/-- Live reasons for this execution are indexed by subscriber and
occurrence. Several such reasons can belong to one generation. -/
public def liveReasons (policy : Policy Occurrence Work)
    (journal : TwoStageLedger.Journal (Key × Occurrence)) (now : Nat)
    (active : Set Key) (work : Work) : Set (Key × Occurrence) :=
  {r | r.1 ∈ active ∧ r ∈ journal.recover.pending ∧
    policy.opens r ≤ now ∧ now < policy.expires r ∧ (r, work) ∈ policy.supports}

/-- Fix the cut and allow interruption. A receipt batch permits retirement
exactly when it covers every live reason. Unknown receipts have no effect. -/
private theorem retire_after_ack_iff (receipts : Set (Key × Occurrence)) :
    reconcile True (owing policy (journal.acknowledge receipts) now) active work .pending =
        .quiescent ↔ liveReasons policy journal now active work ⊆ receipts := by
  rw [reconcile_pending_iff, true_and, StandingPolicy.mem_image_iff_reasons]
  simp only [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem,
    StandingPolicy.mem_reasons_iff, owing, TwoStageLedger.Journal.recover_acknowledge,
    TwoStageLedger.Queue.acknowledge, Set.mem_ofPred_eq, Set.mem_sdiff, liveReasons, Set.subset_def]
  exact ⟨fun h ⟨k, c⟩ ⟨m, p, w⟩ => by_contra fun u => h k ⟨m, c, ⟨p, u⟩, w⟩,
    fun h k ⟨m, c, ⟨p, u⟩, w⟩ => u (h (k, c) ⟨m, p, w⟩)⟩
/-- At a fixed observation, a recovered check permits no premature
retirement after any withdrawals and acknowledgments exactly when it
preserves each live reason for this execution. Extra reasons are safe for
this implication. Necessity allows arbitrary sets of matching receipts. -/
public theorem retirement_safe_iff
    (policy index : Policy Occurrence Work) (original recovered : TwoStageLedger.Journal (Key × Occurrence))
    (now : Nat) (active : Set Key) (work : Work) :
    (∀ survivors ⊆ active, ∀ receipts,
      reconcile True (owing index (recovered.acknowledge receipts) now) survivors work .pending = .quiescent →
      reconcile True (owing policy (original.acknowledge receipts) now) survivors work .pending = .quiescent) ↔
    liveReasons policy original now active work ⊆ liveReasons index recovered now active work := by
  simp only [retire_after_ack_iff]
  exact ⟨fun safe => safe active .rfl _ .rfl, fun cover _ sub _ done _ ⟨r, l⟩ => done ⟨r, (cover ⟨sub r, l⟩).2⟩⟩

section Replay

open TwoStageLedger (Journal Change)

/-- A receipt in the original journal makes an occurrence irrelevant to
premature interruption. Otherwise the recovered journal must agree on both
prior recording and the absence of a receipt. -/
@[expose] public def MatchesUnpaid {E : Type*} (original recovered : Journal E) (e : E) : Prop :=
  e ∉ original.acknowledged → e ∉ recovered.acknowledged ∧ (e ∈ original.occurred ↔ e ∈ recovered.occurred)

/-- Common changes preserve the one-sided test, including a receipt
attempt that each journal checks against its own recorded occurrences. -/
public theorem MatchesUnpaid.replay {E : Type*} {original recovered : Journal E} {e : E}
    (same : MatchesUnpaid original recovered e) (changes : List (Change E)) :
    MatchesUnpaid (changes.foldl Change.journal original) (changes.foldl Change.journal recovered) e := by
  induction changes generalizing original recovered with
  | nil => exact same
  | cons change _ ih =>
    apply ih; cases change with
    | record => exact fun u => have ⟨a, r⟩ := same u; ⟨a, or_congr r .rfl⟩
    | acknowledge => exact fun u => have ⟨a, r⟩ := same (u ∘ .inl);
        ⟨fun h => h.elim a fun g => u (.inr ⟨g.1, r.mpr g.2⟩), r⟩

/-- A narrower contract permits an acknowledgment batch only after all
its occurrences have been recorded in the original journal. -/
@[expose] public def KnownReceipts {E : Type*} (journal : Journal E) : List (Change E) → Prop
  | [] => True
  | .record entries :: rest => KnownReceipts (journal.record entries) rest
  | .acknowledge receipts :: rest => receipts ⊆ journal.occurred ∧ KnownReceipts (journal.acknowledge receipts) rest

end Replay

end Hydra.StandingObligation
