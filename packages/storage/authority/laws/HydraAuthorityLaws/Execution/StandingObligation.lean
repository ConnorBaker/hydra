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
    (journal : TwoStageLedger.Journal (Key × Occurrence)) (now : Nat) : SetRel Key Work :=
  {p | ∃ c, (p.1,c) ∈ journal.recover.pending ∧
    policy.opens (p.1,c) ≤ now ∧ now < policy.expires (p.1,c) ∧ ((p.1,c),p.2) ∈ policy.supports}

variable {policy : Policy Occurrence Work} {journal : TwoStageLedger.Journal (Key × Occurrence)}
  {now : Nat} {active : Set Key} {key : Key} {c : Occurrence} {work : Work}

/-- Exact recovery at the effect from the underlying occurrence and receipt
records. A receipt for another subscriber or output cannot stand in. -/
public theorem reason_iff :
    key ∈ StandingPolicy.reasons (owing policy journal now) active work ↔
      key ∈ active ∧ ∃ c, (key,c) ∈ journal.occurred ∧ (key,c) ∉ journal.acknowledged ∧
        policy.opens (key,c) ≤ now ∧ now < policy.expires (key,c) ∧
        ((key,c),work) ∈ policy.supports := by
  simp only [StandingPolicy.mem_reasons_iff, owing, TwoStageLedger.Journal.recover,
    TwoStageLedger.Journal.pending, Set.mem_ofPred_eq, Set.mem_sdiff, and_assoc]

/-- Record or retry a selected batch. Previously accepted receipts survive. -/
public theorem pending_record {batch : Set (Key × Occurrence)} :
    (key,c) ∈ (journal.record batch).recover.pending ↔
      ((key,c) ∈ journal.occurred ∨ (key,c) ∈ batch) ∧ (key,c) ∉ journal.acknowledged :=
  Iff.rfl

/-- Recovery after one acknowledgement removes only that exact event. -/
public theorem pending_ack {event : Key × Occurrence} :
    (key,c) ∈ (journal.acknowledge {event}).recover.pending ↔
      (key,c) ∈ journal.recover.pending ∧ (key,c) ≠ event := by
  simp only [TwoStageLedger.Journal.recover_acknowledge, TwoStageLedger.Queue.acknowledge,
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
    {log : TwoStageLedger.Journal (Key × Citation Id Input Name Job Output Destination)}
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
    (journal : TwoStageLedger.Journal (Key × Occurrence)) (now : Nat)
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
      owing, TwoStageLedger.Journal.recover_acknowledge, TwoStageLedger.Queue.acknowledge, Set.mem_ofPred_eq,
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
    (original recovered : TwoStageLedger.Journal (Key × Occurrence))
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
    {index : Policy Occurrence Work} {original recovered : TwoStageLedger.Journal (Key × Occurrence)}
    {survivors : Set Key} {receipts : Set (Key × Occurrence)} {event : Key × Occurrence}
    (cover : liveReasons policy original now active work ⊆ liveReasons index recovered now active work)
    (live : event ∈ liveReasons policy original now active work)
    (remains : event.1 ∈ survivors) (unpaid : event ∉ receipts) (phase : Phase) :
    reconcile permission (owing index (recovered.acknowledge receipts) now) survivors work phase =
      phase := by
  obtain ⟨_, due, window⟩ := cover live
  have keep : work ∈ (owing index (recovered.acknowledge receipts) now).image survivors := by
    refine ⟨event.1, remains, event.2, ?_, window⟩
    rw [TwoStageLedger.Journal.recover_acknowledge]
    exact ⟨due, unpaid⟩
  simp [reconcile, keep]

/-- The same subscriber list can hide a lost second occurrence. After one
owner withdraws and the remaining subscriber acknowledges its first effect,
only the complete journal still allows a start. -/
public theorem same_subscribers_lost_start (owner other : Key) (different : other ≠ owner) :
    let request : Request Unit Unit Nat := ⟨owner, (), (), none, none⟩
    let terms : Policy Bool Unit := ⟨fun _ => 0, fun _ => 1, Set.univ⟩
    let recovered : TwoStageLedger.Journal (Key × Bool) :=
      ⟨{(owner, false), (other, false)}, ∅, Set.empty_subset _⟩
    let original := recovered.record {(other, true)}
    let remaining := request.withdraw owner () {owner, other}
    let after := fun (log : TwoStageLedger.Journal (Key × Bool)) =>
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
    simp [liveReasons, active, terms, recovered, TwoStageLedger.Journal.recover, TwoStageLedger.Journal.pending]
    grind
  refine ⟨?_, by simp [after, reconcile, live, Phase.start], by rw [retired]; rfl⟩
  ext ⟨k, w⟩
  simp [owing, terms, original, recovered, TwoStageLedger.Journal.record,
    TwoStageLedger.Journal.recover, TwoStageLedger.Journal.pending, Bool.exists_bool]

section Replay

open TwoStageLedger (Journal Change)

/-- A receipt in the original journal makes an occurrence irrelevant to
premature interruption. Otherwise the recovered journal must agree on both
prior recording and the absence of a receipt. -/
@[expose] public def MatchesUnpaid {E : Type*} (original recovered : Journal E) (e : E) : Prop :=
  e ∉ original.acknowledged →
    e ∉ recovered.acknowledged ∧ (e ∈ original.occurred ↔ e ∈ recovered.occurred)

/-- Common changes preserve the one-sided test, including a receipt
attempt that each journal checks against its own recorded occurrences. -/
public theorem MatchesUnpaid.replay {E : Type*} {original recovered : Journal E} {e : E}
    (same : MatchesUnpaid original recovered e) (changes : List (Change E)) :
    MatchesUnpaid (changes.foldl Change.journal original)
      (changes.foldl Change.journal recovered) e := by
  induction changes generalizing original recovered with
  | nil => exact same
  | cons change rest ih =>
    apply ih
    cases change with
    | record batch =>
      intro unpaid
      obtain ⟨absent, recorded⟩ := same unpaid
      exact ⟨absent, or_congr recorded Iff.rfl⟩
    | acknowledge receipts =>
      intro unpaid
      obtain ⟨absent, recorded⟩ := same (fun h => unpaid (.inl h))
      exact ⟨fun h => h.elim absent (fun got => unpaid (.inr ⟨got.1, recorded.mpr got.2⟩)), recorded⟩

/-- Exactly the information needed to preserve this pending occurrence
through every common finite sequence of records and receipt attempts.
The test allows an acknowledgment before the corresponding record. -/
public theorem pending_after_replay_iff {E : Type*} (original recovered : Journal E) (e : E) :
    (∀ changes : List (Change E),
      e ∈ (changes.foldl Change.journal original).recover.pending →
      e ∈ (changes.foldl Change.journal recovered).recover.pending) ↔
    MatchesUnpaid original recovered e := by
  constructor
  · intro transfer unpaid
    have late := transfer [.record {e}] ⟨.inr rfl, unpaid⟩
    refine ⟨late.2, fun occurred => (transfer [] ⟨occurred, unpaid⟩).1, ?_⟩
    intro extra
    by_contra absent
    have seen := transfer [.acknowledge {e}, .record {e}]
      ⟨.inr rfl, fun h => h.elim unpaid (fun ack => absent ack.2)⟩
    exact seen.2 (.inr ⟨rfl, extra⟩)
  · intro same changes pending
    obtain ⟨absent, recorded⟩ := same.replay changes pending.2
    exact ⟨recorded.mp pending.1, absent⟩

/-- At and after a recovery cut, protect every occurrence that can still
support the execution. Hold policy and occurrence identities fixed.
Subscriber sets may shrink by withdrawal. Quantify over all common finite
sequences of journal changes, with arbitrary receipt batches as in the
single-cut test. More restrictive adapters need only the sufficient direction. -/
public theorem retirement_after_replay_iff
    (terms : Policy Occurrence Work) (original recovered : Journal (Key × Occurrence))
    (cut : Nat) (active : Set Key) (work : Work) :
    (∀ changes : List (Change (Key × Occurrence)), ∀ now ≥ cut, ∀ survivors ⊆ active,
      reconcile True (owing terms (changes.foldl Change.journal recovered) now)
          survivors work .pending = .quiescent →
      reconcile True (owing terms (changes.foldl Change.journal original) now)
          survivors work .pending = .quiescent) ↔
    ∀ e, e.1 ∈ active → (e, work) ∈ terms.supports →
      max cut (terms.opens e) < terms.expires e → MatchesUnpaid original recovered e := by
  constructor
  · intro safe e member link future
    apply (pending_after_replay_iff original recovered e).mp
    intro changes pending
    let now := max cut (terms.opens e)
    have cover := (retirement_safe_iff terms terms (changes.foldl Change.journal original)
      (changes.foldl Change.journal recovered) now active work).mp (by
        intro survivors remaining receipts
        have h := safe (changes ++ [.acknowledge receipts]) now (le_max_left _ _) survivors remaining
        rw [List.foldl_append, List.foldl_append] at h
        exact h)
    exact (cover (show e ∈ liveReasons terms (changes.foldl Change.journal original) now active work from
      ⟨member, pending, le_max_right _ _, future, link⟩)).2.1
  · intro same changes now later survivors remaining
    have cover : liveReasons terms (changes.foldl Change.journal original) now active work ⊆
        liveReasons terms (changes.foldl Change.journal recovered) now active work := by
      rintro e ⟨member, pending, opened, unexpired, link⟩
      have eq := same e member link (lt_of_le_of_lt (max_le later opened) unexpired)
      exact ⟨member, (pending_after_replay_iff original recovered e).mpr eq changes pending,
        opened, unexpired, link⟩
    have safe := (retirement_safe_iff terms terms _ _ now active work).mpr cover survivors remaining ∅
    simpa [Journal.acknowledge] using safe

/-- A surplus occurrence passes the single-cut safety test. The recovered
journal accepts an early receipt that the original ignores. After the
owner withdraws and the other subscriber's record arrives, recovery
prematurely retires the shared permission. -/
public theorem surplus_loses_start (owner other : Key) (different : other ≠ owner) :
    let request : Request Unit Unit Nat := ⟨owner, (), (), none, none⟩
    let terms : Policy Unit Unit := ⟨fun _ => 0, fun _ => 2, Set.univ⟩
    let original : Journal (Key × Unit) := ⟨{(owner, ())}, ∅, Set.empty_subset _⟩
    let recovered := original.record {(other, ())}
    let active := ({owner, other} : Set Key)
    let remaining := request.withdraw owner () active
    let changes : List (Change (Key × Unit)) := [.acknowledge {(other, ())}, .record {(other, ())}]
    let after := fun journal => changes.foldl Change.journal journal
    let check := fun journal => reconcile True (owing terms (after journal) 1) remaining () .pending
    request.authorizesWithdrawal owner () ∧
      liveReasons terms original 0 active () ⊆ liveReasons terms recovered 0 active () ∧
      (other, ()) ∈ (after original).recover.pending ∧
      (other, ()) ∈ (after recovered).acknowledged ∧
      (check original).start = (.started, .active) ∧
      (check recovered).start = (.unavailable, .quiescent) := by
  intro request terms original recovered active remaining changes after check
  have withdrawn : remaining = {other} := by
    ext k
    simp [remaining, active, Request.withdraw, Request.authorizesWithdrawal, request]
    grind
  have pending : (other, ()) ∈ (after original).recover.pending := by
    simp [after, changes, Change.journal, Journal.recover, Journal.pending, Journal.record,
      Journal.acknowledge, original, different]
  have receipt : (other, ()) ∈ (after recovered).acknowledged := .inr ⟨rfl, .inr rfl⟩
  have supported : () ∈ (owing terms (after original) 1).image remaining :=
    ⟨other, by simp [withdrawn], (), pending, Nat.zero_le _, Nat.lt_succ_self _, trivial⟩
  have stopped : () ∉ (owing terms (after recovered) 1).image remaining := by
    rintro ⟨k, member, u, due, _⟩
    have same : k = other := by simpa [withdrawn] using member
    subst k
    exact due.2 receipt
  refine ⟨⟨rfl, rfl⟩, ?_, pending, receipt, ?_, ?_⟩
  · rintro e ⟨member, due, window⟩
    exact ⟨member, pending_record.mpr ⟨.inl due.1, due.2⟩, window⟩
  · simp [check, reconcile, supported, Phase.start]
  · simp [check, reconcile, stopped, Phase.advance, Phase.start]

/-- A narrower contract permits an acknowledgment batch only after all
its occurrences have been recorded in the original journal. -/
@[expose] public def KnownReceipts {E : Type*} (journal : Journal E) : List (Change E) → Prop
  | [] => True
  | .record entries :: rest => KnownReceipts (journal.record entries) rest
  | .acknowledge receipts :: rest =>
    receipts ⊆ journal.occurred ∧ KnownReceipts (journal.acknowledge receipts) rest

/-- With receipts restricted to known events, extra pending entries are
safe for this one-sided check. Recovery must cover outstanding events and
must not add receipts that could suppress a late record. -/
public theorem pending_after_known_replay_iff {E : Type*} (original recovered : Journal E) :
    (∀ changes, KnownReceipts original changes →
      (changes.foldl Change.journal original).pending ⊆
      (changes.foldl Change.journal recovered).pending) ↔
    original.pending ⊆ recovered.pending ∧ recovered.acknowledged ⊆ original.acknowledged := by
  constructor
  · intro transfer
    refine ⟨transfer [] trivial, fun e receipt => ?_⟩
    by_contra absent
    have late := transfer [.record {e}] trivial (show e ∈ (original.record {e}).pending from
      ⟨.inr rfl, absent⟩)
    exact late.2 receipt
  · rintro ⟨pending, receipts⟩ changes known
    induction changes generalizing original recovered with
    | nil => exact pending
    | cons change rest ih =>
      cases change with
      | record batch =>
        apply ih (original.record batch) (recovered.record batch) _ receipts known
        rintro e ⟨occurred, unpaid⟩
        exact ⟨occurred.elim (fun old => .inl (pending ⟨old, unpaid⟩).1) Or.inr,
          fun h => unpaid (receipts h)⟩
      | acknowledge batch =>
        rw [KnownReceipts] at known
        apply ih (original.acknowledge batch) (recovered.acknowledge batch) _
          (Set.union_subset_union receipts (fun _ h => ⟨h.1, known.1 h.1⟩)) known.2
        rintro e ⟨occurred, unpaid⟩
        have prior := pending (show e ∈ original.pending from ⟨occurred, fun h => unpaid (.inl h)⟩)
        exact ⟨prior.1, fun h => h.elim prior.2 (fun ack => unpaid (.inr ⟨ack.1, occurred⟩))⟩

end Replay

/-- With permission to interrupt, the same absence of live reasons
blocks a pending start and puts an active execution into stopping. -/
public theorem stop_iff_no_live :
    (reconcile True (owing policy journal now) active work .pending = .quiescent ∧
      reconcile True (owing policy journal now) active work .active = .stopping) ↔
    liveReasons policy journal now active work = ∅ := by
  have stop : reconcile True (owing policy journal now) active work .pending = .quiescent ↔
      liveReasons policy journal now active work = ∅ := by
    simpa [TwoStageLedger.Journal.acknowledge] using (retire_after_ack_iff (policy := policy) (journal := journal)
      (now := now) (active := active) (work := work) ∅)
  rw [← stop]
  unfold reconcile
  split <;> simp [Phase.advance]

/-- A successful check remains valid at every effect through the horizon
exactly when no pending reason for this work can first become live in
that interval. Further withdrawals and receipts are allowed. No new
pending occurrences or subscribers may appear. The effect must still
have permission to interrupt, and stopping still holds its charge. -/
public theorem stop_through_iff {horizon : Nat}
    (checked : liveReasons policy journal now active work = ∅) :
    (∀ effect, now ≤ effect → effect ≤ horizon → ∀ survivors ⊆ active,
      ∀ later : TwoStageLedger.Journal (Key × Occurrence),
        later.recover.pending ⊆ journal.recover.pending →
        reconcile True (owing policy later effect) survivors work .pending = .quiescent ∧
        reconcile True (owing policy later effect) survivors work .active = .stopping) ↔
    ∀ event ∈ journal.recover.pending, event.1 ∈ active → (event, work) ∈ policy.supports →
      policy.opens event ≤ horizon → policy.opens event < policy.expires event →
      policy.opens event ≤ now := by
  constructor
  · intro safe event pending live supported bound nonempty
    by_contra late
    have empty := stop_iff_no_live.mp
      (safe (policy.opens event) (Nat.le_of_not_ge late) bound active Set.Subset.rfl journal Set.Subset.rfl)
    have due : event ∈ liveReasons policy journal (policy.opens event) active work :=
      ⟨live, pending, Nat.le_refl _, nonempty, supported⟩
    rw [empty] at due
    exact due
  · intro noOpening effect le bound survivors activeSub later pendingSub
    apply stop_iff_no_live.mpr
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro event ⟨remains, pending, opened, expires, supported⟩
    have early := noOpening event (pendingSub pending) (activeSub remains) supported
      (opened.trans bound) (Nat.lt_of_le_of_lt opened expires)
    have due : event ∈ liveReasons policy journal now active work :=
      ⟨activeSub remains, pendingSub pending, early, Nat.lt_of_le_of_lt le expires, supported⟩
    rw [checked] at due
    exact due

/-- After one owner withdraws, the survivor's already recorded window
can open between checking and stopping. The journal, the surviving
subscriber and the terms are unchanged. A stale pending revocation
destroys the start even if a later check recognizes the survivor. -/
public theorem withdrawal_window (owner other : Key) (different : other ≠ owner) :
    let request : Request Unit Unit Nat := ⟨owner, (), (), none, none⟩
    let survivors := request.withdraw owner () {owner, other}
    let terms : Policy Unit Unit :=
      ⟨fun event => if event.1 = owner then 0 else 1, fun _ => 2, Set.univ⟩
    let log : TwoStageLedger.Journal (Key × Unit) :=
      ⟨{(owner, ()), (other, ())}, ∅, Set.empty_subset _⟩
    let check := fun t => reconcile True (owing terms log t) survivors ()
    request.authorizesWithdrawal owner () ∧
      reconcile True (owing terms log 0) {owner, other} () .active = .active ∧
      (check 1 (check 0 .pending)).start = (.unavailable, .quiescent) ∧
      (check 1 .pending).start = (.started, .active) ∧
      check 0 .active = .stopping ∧ (check 0 .active).holds ∧ check 1 .active = .active := by
  intro request survivors terms log check
  have remaining : survivors = {other} := by
    ext k
    simp [survivors, Request.withdraw, Request.authorizesWithdrawal, request]
    grind
  have earlier : () ∈ (owing terms log 0).image {owner, other} :=
    ⟨owner, by simp, (), ⟨by simp [log], by simp [log]⟩, by simp [terms], by simp [terms], trivial⟩
  have live : () ∈ (owing terms log 1).image survivors :=
    ⟨other, by simp [remaining], (), ⟨by simp [log], by simp [log]⟩,
      by simp [terms, different], Nat.lt_succ_self _, trivial⟩
  have absent : () ∉ (owing terms log 0).image survivors := by
    rintro ⟨k, active, _, _, late, _⟩
    have eq : k = other := by simpa [remaining] using active
    simp [terms, eq, different] at late
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  simp [check, reconcile, earlier, absent, live, Phase.advance, Phase.start, Phase.holds]

end Hydra.StandingObligation
