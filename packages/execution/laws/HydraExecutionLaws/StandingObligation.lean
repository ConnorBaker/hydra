module

public import HydraExecutionLaws.RequestResolution
public import HydraCompletionApi.Delivery
public import HydraAuthority.WorkerExecution
import all HydraCompletionApi.Delivery
import all HydraAuthority.WorkerExecution
import all HydraExecutionLaws.RequestResolution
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
    (wants : Key → Id × Input → Name → Output → Destination → Prop)
    (outputs : Job → Set Output)
    (results : Set (Evaluation.Result Id Input Provenance Name Job Diagnostic)) :
    Set (Key × Citation Id Input Name Job Output Destination) :=
  {p | wants p.1 p.2.source p.2.name p.2.output p.2.destination ∧
    p.2.output ∈ outputs p.2.job ∧ ∃ r ∈ results,
      (r.source.id, r.source.effectiveInputs) = p.2.source ∧
      r.discovery.lookup p.2.name = .present p.2.job}

/-- One and the same result must supply the exact pair and the positive
job. Missing coverage alone does not block a reported job. -/
public theorem select_iff
    {wants : Key → Id × Input → Name → Output → Destination → Prop}
    {outputs : Job → Set Output}
    {results : Set (Evaluation.Result Id Input Provenance Name Job Diagnostic)}
    {key : Key} {c : Citation Id Input Name Job Output Destination} :
    (key,c) ∈ select wants outputs results ↔
      wants key c.source c.name c.output c.destination ∧ c.output ∈ outputs c.job ∧
        ∃ r ∈ results, (r.source.id, r.source.effectiveInputs) = c.source ∧
          r.discovery.report c.name = some (.ok c.job) := by
  simp only [select, Set.mem_ofPred_eq, Evaluation.Discovery.lookup_present_iff]

/-- Replacing evidence for one positive binding preserves that selection
exactly when the new source pair and reported job still match. -/
public theorem replacement_iff
    {wants : Key → Id × Input → Name → Output → Destination → Prop}
    {outputs : Job → Set Output}
    {results : Set (Evaluation.Result Id Input Provenance Name Job Diagnostic)}
    {key : Key} {c : Citation Id Input Name Job Output Destination}
    (old : (key,c) ∈ select wants outputs results)
    (new : Evaluation.Result Id Input Provenance Name Job Diagnostic) :
    (key,c) ∈ select wants outputs {new} ↔
      (new.source.id, new.source.effectiveInputs) = c.source ∧
        new.discovery.report c.name = some (.ok c.job) := by
  obtain ⟨allowed, offered, _⟩ := select_iff.mp old
  simp [select_iff, allowed, offered]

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
    (journal : Delivery.Journal (Key × Occurrence)) (now : Nat) : SetRel Key Work :=
  {p | ∃ c, (p.1,c) ∈ journal.recover.pending ∧
    policy.opens (p.1,c) ≤ now ∧ now < policy.expires (p.1,c) ∧ ((p.1,c),p.2) ∈ policy.supports}

variable {policy : Policy Occurrence Work} {journal : Delivery.Journal (Key × Occurrence)}
  {now : Nat} {active : Set Key} {key : Key} {c : Occurrence} {work : Work}

/-- Exact recovery at the effect from the underlying occurrence and receipt
records. A receipt for another subscriber or output cannot stand in. -/
public theorem reason_iff :
    key ∈ StandingPolicy.reasons (owing policy journal now) active work ↔
      key ∈ active ∧ ∃ c, (key,c) ∈ journal.occurred ∧ (key,c) ∉ journal.acknowledged ∧
        policy.opens (key,c) ≤ now ∧ now < policy.expires (key,c) ∧
        ((key,c),work) ∈ policy.supports := by
  simp only [StandingPolicy.mem_reasons_iff, owing, Delivery.Journal.recover,
    Delivery.Journal.pending, Set.mem_ofPred_eq, Set.mem_sdiff, and_assoc]

/-- Record or retry a selected batch. Previously accepted receipts survive. -/
public theorem pending_record {batch : Set (Key × Occurrence)} :
    (key,c) ∈ (journal.record batch).recover.pending ↔
      ((key,c) ∈ journal.occurred ∨ (key,c) ∈ batch) ∧ (key,c) ∉ journal.acknowledged :=
  Iff.rfl

/-- Recovery after one acknowledgement removes only that exact event. -/
public theorem pending_ack {event : Key × Occurrence} :
    (key,c) ∈ (journal.acknowledge {event}).recover.pending ↔
      (key,c) ∈ journal.recover.pending ∧ (key,c) ≠ event := by
  simp only [Delivery.Journal.recover_acknowledge, Delivery.Queue.acknowledge,
    Set.mem_sdiff, Set.mem_singleton_iff]

/-- Recheck the complete relation at the execution boundary. Permission
includes any independent requirements for interrupting this execution. -/
public noncomputable def reconcile (permission : Prop) (supports : SetRel Key Work)
    (active : Set Key) (work : Work) (phase : Phase) : Phase := by
  classical
  exact if permission ∧ work ∉ supports.image active then phase.advance (.revoke : Event Unit)
    else phase

variable {Time : Type*} {request : Request Principal Intent Time} {principal : Principal}
  {permission : Prop} {supports : SetRel Key Work}

/-- A pending permission is retired after authorized withdrawal exactly
when no other subscriber remains and the separate permission holds.
The withdrawn generation need not itself have supported this execution. -/
public theorem retire_iff (authorized : request.authorizesWithdrawal key principal) :
    reconcile permission supports (request.withdraw key principal active) work .pending =
        .quiescent ↔
      permission ∧ StandingPolicy.reasons supports active work ⊆ {key} := by
  classical
  unfold reconcile
  simp only [StandingPolicy.mem_image_iff_reasons,
    request.withdrawal_reasons key principal active supports work authorized,
    Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty]
  simp [Phase.advance]

/-- Acknowledging and then withdrawing one subscriber leaves another
subscriber's live occurrence effective. The two occurrences may coincide. -/
public theorem other_retained {other : Key} {ack : Occurrence}
    (authorized : request.authorizesWithdrawal key principal)
    (different : other ≠ key) (live : other ∈ active)
    (pending : (other,c) ∈ journal.recover.pending)
    (opened : policy.opens (other,c) ≤ now) (unexpired : now < policy.expires (other,c))
    (shared : ((other,c),work) ∈ policy.supports) (phase : Phase) :
    reconcile permission (owing policy (journal.acknowledge {(key,ack)}) now)
      (request.withdraw key principal active) work phase = phase := by
  have protectedWork : work ∈ (owing policy (journal.acknowledge {(key,ack)}) now).image
      (request.withdraw key principal active) := by
    apply request.withdrawal_preserves_other_reason key principal active _ work other authorized different
    exact StandingPolicy.mem_reasons_iff.mpr ⟨live, c,
      pending_ack.mpr ⟨pending, fun eq => different (congrArg Prod.fst eq)⟩,
      opened, unexpired, shared⟩
  simp [reconcile, protectedWork]

/-- Re-recording a delayed report cannot reactivate a withdrawn generation. -/
public theorem withdrawn (authorized : request.authorizesWithdrawal key principal)
    (batch : Set (Key × Occurrence)) :
    key ∉ StandingPolicy.reasons (owing policy (journal.record batch) now)
      (request.withdraw key principal active) work := by
  rw [request.withdrawal_reasons key principal active _ _ authorized]
  exact fun h => h.2 rfl

/-- At expiry all reasons for this execution may have lapsed even if
a delayed batch has just been recorded. No acknowledgement is fabricated. -/
public theorem expired {batch : Set (Key × Occurrence)}
    (lapsed : ∀ k x, ((k,x),work) ∈ policy.supports → policy.expires (k,x) ≤ now)
    (selected : (key,c) ∈ batch) (unpaid : (key,c) ∉ journal.acknowledged) :
    (key,c) ∈ (journal.record batch).recover.pending ∧
      work ∉ (owing policy (journal.record batch) now).image active := by
  refine ⟨pending_record.mpr ⟨Or.inr selected, unpaid⟩, fun h => ?_⟩
  obtain ⟨k, reason⟩ := StandingPolicy.mem_image_iff_reasons.mp h
  obtain ⟨_, x, _, _, _, before, cover⟩ := reason_iff.mp reason
  exact before.not_ge (lapsed k x cover)

/-- A stale empty check would lose a fresh subscriber's permission.
The same retired identity cannot start again after the reason arrives. -/
public theorem arrival_race (covered : (key,work) ∈ supports) :
    reconcile True supports {key} work .pending = .pending ∧
    (reconcile True supports {key} work (reconcile True supports ∅ work .pending)).start =
      (.unavailable, .quiescent) := by
  have live : work ∈ supports.image {key} := ⟨key, rfl, covered⟩
  simp [reconcile, live, Phase.advance, Phase.start]

/-- Starting before the last withdrawal can leave physical work outstanding
and charged. Reversing that order disables start. -/
public theorem start_race (authorized : request.authorizesWithdrawal key principal)
    (last : StandingPolicy.reasons supports active work = {key}) :
    let stop := reconcile True supports (request.withdraw key principal active) work
    stop Phase.pending.start.2 = .stopping ∧ (stop Phase.pending.start.2).holds ∧
      (stop .pending).start = (.unavailable, .quiescent) := by
  have gone : work ∉ supports.image (request.withdraw key principal active) := by
    rw [StandingPolicy.mem_image_iff_reasons,
      request.withdrawal_reasons key principal active supports work authorized, last]
    simp
  simp [reconcile, gone, Phase.start, Phase.advance, Phase.holds]

section Discovery

variable {Id Input Provenance Name Job Diagnostic Output Destination : Type*}
  {wants : Key → Id × Input → Name → Output → Destination → Prop}
  {outputs : Job → Set Output}
  {results : Set (Evaluation.Result Id Input Provenance Name Job Diagnostic)}
  {citation : Citation Id Input Name Job Output Destination}

/-- Record a discovery and recover after one subscriber acknowledges it
and withdraws. A second subscriber still owed that very occurrence keeps
the permission intact throughout the service window at each such check. -/
public theorem selected_shared
    {terms : Policy (Citation Id Input Name Job Output Destination) Work}
    {log : Delivery.Journal (Key × Citation Id Input Name Job Output Destination)}
    {other : Key} (authorized : request.authorizesWithdrawal key principal)
    (different : other ≠ key) (live : other ∈ active)
    (first : wants key citation.source citation.name citation.output citation.destination)
    (allowed : wants other citation.source citation.name citation.output citation.destination)
    (offered : citation.output ∈ outputs citation.job)
    (reported : ∃ r ∈ results, (r.source.id, r.source.effectiveInputs) = citation.source ∧
       r.discovery.report citation.name = some (.ok citation.job))
    (unpaid : (other,citation) ∉ log.acknowledged)
    (opened : terms.opens (other,citation) ≤ now) (unexpired : now < terms.expires (other,citation))
    (shared : ((other,citation),work) ∈ terms.supports) (phase : Phase) :
    let journal := (log.record (select wants outputs results)).acknowledge {(key,citation)}
    (key,citation) ∈ journal.recover.acknowledged ∧ (other,citation) ∈ journal.recover.pending ∧
      reconcile permission (owing terms journal now)
        (request.withdraw key principal active) work phase = phase := by
  have due : (other,citation) ∈ (log.record (select wants outputs results)).recover.pending :=
    pending_record.mpr ⟨Or.inr (select_iff.mpr ⟨allowed, offered, reported⟩), unpaid⟩
  exact ⟨Or.inr ⟨rfl, Or.inr (select_iff.mpr ⟨first, offered, reported⟩)⟩,
    pending_ack.mpr ⟨due, fun eq => different (congrArg Prod.fst eq)⟩,
    other_retained authorized different live due opened unexpired shared phase⟩

end Discovery

/-- Even with an authorized owner withdrawal, cancellation needs a guarded
decision from the current grant. Here the same grant can offer cancellation
or success. Their order changes the terminal observation but the losing
proposal cannot replace the winner. -/
public theorem decision_race :
    let k : Key := ⟨0,0⟩
    let req : Request Unit Unit Nat := ⟨k, (), (), none, none⟩
    let initial : Completion.Evidenced.State Unit Unit Unit Bool := .empty
    let state := ((initial.reserve k).grant k () ⟨(), none, ()⟩).2
    let stop := state.resolve k () 0 .cancelled
    let attempt : RequestResolution.Attempt Unit Unit Nat := ⟨k, (), 0, (), 0, none⟩
    let rules : RequestResolution.Policy Unit Unit Unit Unit Nat Bool Unit :=
      ⟨fun _ _ b => b = true, fun _ _ _ => False⟩
    let done := req.resolve rules attempt (.success true) state
    req.authorizesWithdrawal k () ∧ req.withdraw k () {k} = ∅ ∧
      stop.2.read k = .terminal .cancelled ∧
      req.resolve rules attempt (.success true) stop.2 = (some .conflict, stop.2) ∧
      done.2.read k = .terminal (.succeeded true) ∧
      done.2.resolve k () 0 .cancelled = (.conflict, done.2) := by
  intro k req initial state stop attempt rules
  have success : req.propose rules attempt (.success true) = some (.succeeded true) := by
    apply (req.propose_eq_some_iff rules attempt (.success true) _).mpr
    exact ⟨by simp [Request.admits, Request.fresh, req, attempt, rules], rfl⟩
  simp only [Request.resolve, success]
  refine ⟨⟨rfl,rfl⟩, ?_, rfl, rfl, rfl, rfl⟩
  simp [Request.withdraw, Request.authorizesWithdrawal, req]


/-- Live reasons for this execution are indexed by subscriber and
occurrence. Several such reasons can belong to one generation. -/
public def liveReasons (policy : Policy Occurrence Work)
    (journal : Delivery.Journal (Key × Occurrence)) (now : Nat)
    (active : Set Key) (work : Work) : Set (Key × Occurrence) :=
  {r | r.1 ∈ active ∧ r ∈ journal.recover.pending ∧
    policy.opens r ≤ now ∧ now < policy.expires r ∧ (r, work) ∈ policy.supports}

/-- Fix the cut and allow interruption. A receipt batch permits retirement
exactly when it covers every live reason. Unknown receipts have no effect. -/
public theorem retire_after_ack_iff (receipts : Set (Key × Occurrence)) :
    reconcile True (owing policy (journal.acknowledge receipts) now) active work .pending =
        .quiescent ↔ liveReasons policy journal now active work ⊆ receipts := by
  classical
  have missing : work ∈ (owing policy (journal.acknowledge receipts) now).image active ↔
      ¬ liveReasons policy journal now active work ⊆ receipts := by
    rw [Set.not_subset]
    simp only [StandingPolicy.mem_image_iff_reasons, Set.nonempty_def, StandingPolicy.mem_reasons_iff,
      owing, Delivery.Journal.recover_acknowledge, Delivery.Queue.acknowledge, Set.mem_ofPred_eq,
      Set.mem_sdiff, liveReasons]
    constructor
    · rintro ⟨k, live, c, ⟨due, unpaid⟩, window⟩
      exact ⟨(k, c), ⟨live, due, window⟩, unpaid⟩
    · rintro ⟨⟨k, c⟩, ⟨live, due, window⟩, unpaid⟩
      exact ⟨k, live, c, ⟨due, unpaid⟩, window⟩
  simp [reconcile, missing, Phase.advance]

/-- At a fixed observation, a recovered check permits no premature
retirement after any withdrawals and acknowledgments exactly when it
preserves each live reason for this execution. Extra reasons are safe for
this implication. Necessity allows arbitrary sets of matching receipts. -/
public theorem retirement_safe_iff
    (policy index : Policy Occurrence Work)
    (original recovered : Delivery.Journal (Key × Occurrence))
    (now : Nat) (active : Set Key) (work : Work) :
    (∀ survivors ⊆ active, ∀ receipts,
      reconcile True (owing index (recovered.acknowledge receipts) now) survivors work .pending =
          .quiescent →
      reconcile True (owing policy (original.acknowledge receipts) now) survivors work .pending =
          .quiescent) ↔
    liveReasons policy original now active work ⊆ liveReasons index recovered now active work := by
  simp only [retire_after_ack_iff]
  constructor
  · intro safe
    exact safe active Set.Subset.rfl _ Set.Subset.rfl
  · rintro cover survivors sub receipts done event ⟨remaining, live⟩
    exact done ⟨remaining, (cover ⟨sub remaining, live⟩).2⟩

/-- A recovered check covering an unacknowledged survivor changes no
execution phase, even when interruption would otherwise be permitted. -/
public theorem survivor_keeps_phase
    {index : Policy Occurrence Work} {original recovered : Delivery.Journal (Key × Occurrence)}
    {survivors : Set Key} {receipts : Set (Key × Occurrence)} {event : Key × Occurrence}
    (cover : liveReasons policy original now active work ⊆ liveReasons index recovered now active work)
    (live : event ∈ liveReasons policy original now active work)
    (remains : event.1 ∈ survivors) (unpaid : event ∉ receipts) (phase : Phase) :
    reconcile permission (owing index (recovered.acknowledge receipts) now) survivors work phase =
      phase := by
  obtain ⟨_, due, window⟩ := cover live
  have keep : work ∈ (owing index (recovered.acknowledge receipts) now).image survivors := by
    refine ⟨event.1, remains, event.2, ?_, window⟩
    rw [Delivery.Journal.recover_acknowledge]
    exact ⟨due, unpaid⟩
  simp [reconcile, keep]

/-- The same subscriber list can hide a lost second occurrence. After one
owner withdraws and the remaining subscriber acknowledges its first effect,
only the complete journal still allows a start. -/
public theorem same_subscribers_lost_start (owner other : Key) (different : other ≠ owner) :
    let request : Request Unit Unit Nat := ⟨owner, (), (), none, none⟩
    let terms : Policy Bool Unit := ⟨fun _ => 0, fun _ => 1, Set.univ⟩
    let recovered : Delivery.Journal (Key × Bool) :=
      ⟨{(owner, false), (other, false)}, ∅, Set.empty_subset _⟩
    let original := recovered.record {(other, true)}
    let remaining := request.withdraw owner () {owner, other}
    let after := fun (log : Delivery.Journal (Key × Bool)) =>
      reconcile True (owing terms (log.acknowledge {(other, false)}) 0) remaining () .pending
    owing terms original 0 = owing terms recovered 0 ∧
      (after original).start = (.started, .active) ∧
      (after recovered).start = (.unavailable, .quiescent) := by
  intro request terms recovered original remaining after
  have active : remaining = {other} := by
    ext k
    simp [remaining, Request.withdraw, Request.authorizesWithdrawal, request]
    grind
  have live : () ∈ (owing terms (original.acknowledge {(other, false)}) 0).image remaining := by
    refine ⟨other, by simp [active], true, pending_ack.mpr ⟨?_, by simp⟩,
      Nat.le_refl _, Nat.zero_lt_succ _, trivial⟩
    exact pending_record.mpr ⟨Or.inr rfl, by simp [recovered]⟩
  have retired : after recovered = .quiescent := by
    apply (retire_after_ack_iff _).mpr
    rintro ⟨k, x⟩
    simp [liveReasons, active, terms, recovered, Delivery.Journal.recover, Delivery.Journal.pending]
    grind
  refine ⟨?_, by simp [after, reconcile, live, Phase.start], by rw [retired]; rfl⟩
  ext ⟨k, w⟩
  simp [owing, terms, original, recovered, Delivery.Journal.record,
    Delivery.Journal.recover, Delivery.Journal.pending, Bool.exists_bool]

end Hydra.StandingObligation
