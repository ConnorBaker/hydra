module

public import HydraRegistry.StandingEvaluation
public import HydraRegistryLaws.Protocol.JobsetRegistration.AllocationHistory
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST
public import HydraExecutionLaws.ReleaseValidator.Joint
import all HydraRegistry.StandingEvaluation
import all HydraExecutionLaws.ReleaseValidator
import all HydraExecutionLaws.ReleaseValidator.Joint

/-! Projection into an accepted standing scope. A preferred release for
display and evidence discharging exact revisions are separate observations. -/

namespace Hydra.Controller.StandingEvaluation.Release

open Hydra.Release.Validator

variable (m : Manifest) (o : Observations) (check : Joint.Check)

/-- Every qualifying scan in the supplied release scope, before ranking. -/
public def results : Set (Evaluation.Result String String String Path Job Unit) :=
  {r | ∃ a chosen, (Joint.constrained m o check).qualifies a r chosen}

/-- Correlate qualifying occurrences and effective inputs. The caller
supplies the accepted requests for the same configured scope. -/
public def snapshot (accepted : List Request) : Snapshot Request String String :=
  ⟨accepted, (Joint.candidates m o check).map fun entry =>
    let s := (o.scan entry.1).source
    (s.1, s.2.1)⟩

/-- A projected source pair comes from one complete jointly admissible
family. Every qualifying pair survives, including lower-ranked revisions. -/
public theorem sources (accepted : List Request) (pair : String × String) :
    pair ∈ (snapshot m o check accepted).qualified ↔
    ∃ r ∈ results m o check, (r.source.id, r.source.effectiveInputs) = pair := by
  rw [snapshot, List.mem_map]
  constructor
  · rintro ⟨⟨a, rows⟩, mem, rfl⟩
    obtain ⟨r, chosen, yes, _⟩ := (Joint.mem_candidates m o check).mp mem
    obtain rfl := Joint.observed m o check yes
    exact ⟨_, ⟨a, chosen, yes⟩, rfl⟩
  · rintro ⟨r, ⟨a, chosen, yes⟩, rfl⟩
    obtain rfl := Joint.observed m o check yes
    exact ⟨(a, Joint.rows m o chosen), (Joint.mem_candidates m o check).mpr
      ⟨_, chosen, yes, rfl⟩, rfl⟩

/-- Compute exactly the requests still outstanding at this observation,
without assuming that a selected greatest release covers every request. -/
public theorem outstanding (accepted : List Request) (permits : Request → String × String → Bool) :
    {request | request ∈ (snapshot m o check accepted).outstanding permits} =
      StandingDemand.outstanding (fun request => {pair | permits request pair = true})
        {request | request ∈ accepted} (results m o check) :=
  Snapshot.outstanding_refines _ permits _ (sources m o check accepted)

/-- An independent projection of a completed producer journal at an
identified history cut. Each position gives the segmented job path,
derivation, output and artifact, or no such direct output. The provider
must preserve every position, including those outside the selection. -/
public structure Seal where
  /-- Journal authority and epoch, distinct from the receiving cut. -/
  cut : String × Nat
  /-- Producer, invocation and attempt of this completed journal. -/
  attempt : Attempt
  /-- Effective source binding, including historical provenance. -/
  source : Source
  /-- Exclusive offset of the successful terminal marker. -/
  count : Nat
  /-- Original order, without sorting or compacting the projection. -/
  reports : List (Option (Path × String × String × String))

/-- Independent journal read. Missing evidence cannot discharge demand. -/
public abbrev Read := Attempt → Option Seal

variable (cut : String × Nat) (read : Read)

/-- Evidence for every selected receipt at its claimed original offset.
The scan is allowed to enumerate these reports in a different order. -/
public def Cited (a : Attempt) (receipts : List (Path × Receipt)) : Prop :=
  ∃ s, read a = some s ∧ s.cut = cut ∧ s.attempt = a ∧
    s.source = (o.scan a).source ∧ s.count = s.reports.length ∧
    ∀ row ∈ receipts, s.reports[row.2.job.ordinal]? =
      some (some (row.1, row.2.job.derivation, row.2.job.output, row.2.artifact))

/-- Only a complete projection of the requested journal can give a
negative citation answer. Missing, count-inconsistent or crossed evidence gives
no answer. A negative answer concerns only this receipt family. -/
public def citations (a : Attempt) (receipts : List (Path × Receipt)) : Option Bool := do
  let s ← read a
  guard (s.cut = cut ∧ s.attempt = a ∧ s.source = (o.scan a).source ∧
    s.count = s.reports.length)
  return receipts.all fun (n, c) =>
    decide (s.reports[c.job.ordinal]? =
      some (some (n, c.job.derivation, c.job.output, c.artifact)))

/-- A positive answer is exactly a simultaneous match against one seal. -/
public theorem citations_iff (a : Attempt) (receipts : List (Path × Receipt)) :
    citations o cut read a receipts = some true ↔ Cited o cut read a receipts := by
  cases h : read a with
  | none => simp [citations, Cited, h]
  | some s =>
    simp [citations, Cited, h, guard]
    split <;> simp_all [List.all_eq_true]

/-- A negative answer requires a bound, full-length projection and a
specific citation that fails there. It says nothing about other families. -/
public theorem negative_iff (a : Attempt) (receipts : List (Path × Receipt)) :
    citations o cut read a receipts = some false ↔
    ∃ s, read a = some s ∧ s.cut = cut ∧ s.attempt = a ∧
      s.source = (o.scan a).source ∧ s.count = s.reports.length ∧
      ∃ row ∈ receipts, s.reports[row.2.job.ordinal]? ≠
        some (some (row.1, row.2.job.derivation, row.2.job.output, row.2.artifact)) := by
  cases h : read a with
  | none => simp [citations, h]
  | some s =>
    simp [citations, h, guard]
    split <;> simp_all [List.all_eq_false]

/-- Unavailable evidence is independent of the receipts. A missing row
within a matching complete projection instead refutes its citation. -/
public theorem unavailable_iff (a : Attempt) (receipts : List (Path × Receipt)) :
    citations o cut read a receipts = none ↔
    ¬ ∃ s, read a = some s ∧ s.cut = cut ∧ s.attempt = a ∧
      s.source = (o.scan a).source ∧ s.count = s.reports.length := by
  cases h : read a with
  | none => simp [citations, h]
  | some s =>
    simp [citations, h, guard]

/-- Check journal evidence together with the existing family constraint
before ranking or projecting sources for standing demand. -/
public def confirmed : Joint.Check := fun a receipts =>
  check a receipts && citations o cut read a receipts == some true

/-- The extra guard neither substitutes a different family nor changes
the policy's ordinary registration, destination and scan requirements. -/
public theorem qualifies_iff (a : Attempt) (r) (chosen : Joint.Family m o) :
    (Joint.constrained m o (confirmed o check cut read)).qualifies a r chosen ↔
    (Joint.constrained m o check).qualifies a r chosen ∧
      Cited o cut read a (Joint.rows m o chosen) := by
  rw [← citations_iff]
  constructor
  · rintro ⟨bound, distinct, perm, diag, supplied, usable, pass⟩
    obtain ⟨checked, cited⟩ := Bool.and_eq_true _ _ |>.mp pass
    exact ⟨⟨bound, distinct, perm, diag, supplied, usable, checked⟩, beq_iff_eq.mp cited⟩
  · rintro ⟨⟨bound, distinct, perm, diag, supplied, usable, checked⟩, cited⟩
    exact ⟨bound, distinct, perm, diag, supplied, usable, Bool.and_eq_true _ _ |>.mpr
      ⟨checked, beq_iff_eq.mpr cited⟩⟩

/-- Compare ranks only among the original qualifying families whose
own selected receipts are independently cited. Equal ranks survive. -/
public theorem mem_validate_iff (a : Attempt) (receipts : List (Path × Receipt)) :
    (a, receipts) ∈ Joint.validate m o (confirmed o check cut read) ↔
    ∃ r chosen, (Joint.constrained m o check).qualifies a r chosen ∧
      Joint.rows m o chosen = receipts ∧ Cited o cut read a receipts ∧
      ∀ b s family, (Joint.constrained m o check).qualifies b s family →
        Cited o cut read b (Joint.rows m o family) →
        ((policy m o).expected b).2 ≤ ((policy m o).expected a).2 := by
  rw [Joint.mem_validate]
  let p := Joint.constrained m o (confirmed o check cut read)
  constructor
  · rintro ⟨r, chosen, ⟨yes, best⟩, rfl⟩
    obtain ⟨yes, cited⟩ := (qualifies_iff ..).mp ((p.accepts_iff ..).mp yes)
    refine ⟨r, chosen, yes, rfl, cited, ?_⟩
    exact fun b s family ok seen =>
      best b s family ((p.accepts_iff ..).mpr ((qualifies_iff ..).mpr ⟨ok, seen⟩))
  · rintro ⟨r, chosen, yes, rfl, cited, best⟩
    refine ⟨r, chosen, ⟨(p.accepts_iff ..).mpr ((qualifies_iff ..).mpr ⟨yes, cited⟩), ?_⟩, rfl⟩
    intro b s family accepted
    obtain ⟨ok, seen⟩ := (qualifies_iff ..).mp ((p.accepts_iff ..).mp accepted)
    exact best b s family ok seen

/-- Characterize standing demand against the original release semantics
and independent journal, without discarding older accepted revisions. -/
public theorem outstanding_iff (accepted : List Request) (permits : Request → String × String → Bool)
    (q : Request) :
    q ∈ (snapshot m o (confirmed o check cut read) accepted).outstanding permits ↔
    q ∈ accepted ∧ ¬ ∃ a r chosen, (Joint.constrained m o check).qualifies a r chosen ∧
      Cited o cut read a (Joint.rows m o chosen) ∧
      permits q (r.source.id, r.source.effectiveInputs) = true := by
  have eq := Set.ext_iff.mp (outstanding m o (confirmed o check cut read) accepted permits) q
  simp only [Set.mem_ofPred_eq, StandingDemand.outstanding, StandingDemand.discharged,
    Set.mem_sdiff, results] at eq
  rw [eq]
  constructor
  · rintro ⟨mem, no⟩
    refine ⟨mem, ?_⟩
    rintro ⟨a, r, chosen, yes, cites, allowed⟩
    exact no ⟨r, ⟨a, chosen, (qualifies_iff ..).mpr ⟨yes, cites⟩⟩, allowed⟩
  · rintro ⟨mem, no⟩
    refine ⟨mem, ?_⟩
    rintro ⟨r, ⟨a, chosen, yes⟩, allowed⟩
    obtain ⟨yes, cites⟩ := (qualifies_iff ..).mp yes
    exact no ⟨a, r, chosen, yes, cites, allowed⟩

/-- Context supplied with a direct copy. The registration key is local to
one registry. Neither the output path nor its contents determine the attempt. -/
public structure CopyBinding where
  /-- Registry and completion identity of the successful receipt. -/
  registration : String × Completion.Key
  /-- Producer, invocation and retry. -/
  attempt : Attempt
  /-- Expected evaluation input and preference at acceptance. -/
  candidate : Source × Nat
  /-- Job path and its original declared output, including the ordinal. -/
  citation : Path × Job
  /-- Receiver scope and epoch. -/
  destination : String × Nat
  deriving DecidableEq

/-- Metadata at both reads, in arbitrary path order. The provider uses
one canonical representation of each reference list. -/
public structure Copy (Metadata : Type) where
  /-- The context preserved by the provider across both reads. -/
  binding : CopyBinding
  /-- Verified originating rows. -/
  origin : List (String × Metadata × List String)
  /-- Independently verified rows at the stated receiver cut. -/
  received : List (String × Metadata × List String)

variable {Metadata : Type} [DecidableEq Metadata]

/-- Verify one direct witness before ranking. The receiver projection must
be the very observation used for eligibility, in the same enumeration. -/
public def copied (copy : Copy Metadata) : Joint.Check := fun a rows =>
  match rows, m.candidates.lookup a with
  | [(n, r)], some candidate =>
    matchesCopy (CopyBinding.mk (m.registry, r.key) a candidate (n, r.job) m.destination)
      copy.binding r.artifact copy.origin copy.received &&
    decide (o.destination.objects = copy.received.map fun row => (row.1, row.2.2))
  | _, _ => false

/-- A copied singleton selected by the finite validator belongs to its
original journal position. The copy binds the selected key and candidate
rank. Every received row agrees with its origin, and each reference
resolves inside this same receiving observation. -/
public theorem copied_selection (copy : Copy Metadata) (a : Attempt) (n : Path) (r : Receipt)
    (winner : (a, [(n, r)]) ∈ Joint.validate m o (confirmed o (copied m o copy) cut read)) :
    Cited o cut read a [(n, r)] ∧
    m.candidates.lookup a = some copy.binding.candidate ∧
    copy.binding.registration = (m.registry, r.key) ∧ copy.binding.attempt = a ∧
    copy.binding.citation = (n, r.job) ∧ copy.binding.destination = m.destination ∧
    o.destination.objects = copy.received.map (fun row => (row.1, row.2.2)) ∧
    (copy.received.map Prod.fst).Nodup ∧ copy.received.Perm copy.origin ∧
    r.artifact ∈ copy.received.map Prod.fst ∧
    ∀ row ∈ copy.received, row.2.2 ⊆ copy.received.map Prod.fst := by
  obtain ⟨_, chosen, ⟨_, _, _, _, _, _, ok⟩, rows, cited, _⟩ :=
    (mem_validate_iff m o (copied m o copy) cut read a _).mp winner
  change copied m o copy a (Joint.rows m o chosen) = true at ok
  rw [rows] at ok
  unfold copied at ok
  cases h : m.candidates.lookup a with
  | none => simp [h] at ok
  | some candidate =>
    simp only [h, matchesCopy, matchesInventory, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨bound, unique, _, same⟩, root, refs⟩, objects⟩ := ok
    refine ⟨cited, ?_, ?_, ?_, ?_, ?_, objects, unique, same, root, refs⟩ <;> rw [bound]

section Trigger

open JobsetRunRegistry (Registry Run Allocation)
open Hydra.Protocol.JobsetRegistration
open Hydra.Protocol.JobsetRegistration.AllocationHistory

variable {Scope Trigger Submission Binding Provenance Specification : Type}
  [DecidableEq Trigger] [DecidableEq Submission] [DecidableEq Binding]
  {registry : Registry Scope Trigger Submission Binding}
  {scope : Scope} {trigger : Trigger} {request : Submission}
  {input : ResolvedInput String String Provenance Specification}
  {encode : ResolvedInput String String Provenance Specification → Binding}
  {run : Run Submission Binding}

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Command" => Service.Command (Scope × Trigger) Submission Binding
local notation "Reply" => JobsetRunRegistry.Registration Submission Binding

private theorem checked (reply : Reply) (replayed : Bool) (binding : Binding) :
    checkPin request binding reply = (if replayed then .replayed run else .accepted run) ↔
      reply = (if replayed then .replayed run else .accepted run) ∧
      run.request = request ∧ run.binding = binding := by
  cases reply <;> cases replayed <;> simp [checkPin] <;> split <;> simp_all <;> rintro rfl <;> assumption

/-- A standing registration supplies precisely the original registry
answer for this outstanding occurrence and the proposed complete pin.
A separately accepted trigger and request cannot be combined. -/
public theorem registered_iff {s t : Token}
    (accepted : List (Trigger × Submission))
    (permits : (Trigger × Submission) → String × String → Bool) (replayed : Bool) :
    registerPinned registry scope (snapshot m o (confirmed o check cut read) accepted) permits
      trigger request input encode s =
        .ok (some (if replayed then .replayed run else .accepted run)) t ↔
    (trigger, request) ∈ accepted ∧
    (¬ ∃ a r chosen, (Joint.constrained m o check).qualifies a r chosen ∧
      Cited o cut read a (Joint.rows m o chosen) ∧
      permits (trigger, request) (r.source.id, r.source.effectiveInputs) = true) ∧
    permits (trigger, request) (input.source.id, input.source.effectiveInputs) = true ∧
    registry.ensure scope trigger request (encode input) s =
      .ok (if replayed then .replayed run else .accepted run) t ∧
    run.request = request ∧ run.binding = encode input := by
  unfold registerPinned
  split
  · rename_i eligible
    rw [mem_plan, outstanding_iff] at eligible
    obtain ⟨⟨accepted, unmet⟩, allowed⟩ := eligible
    constructor
    · intro h
      obtain ⟨reply, _, call, final⟩ := EST.bind_ok.mp h
      change EST.Out.ok _ _ = _ at final
      obtain ⟨eq, rfl⟩ := EST.Out.ok.inj final
      obtain ⟨rfl, same⟩ := (checked reply replayed _).mp (Option.some.inj eq)
      exact ⟨accepted, unmet, allowed, call, same⟩
    · rintro ⟨_, _, _, call, req, pin⟩
      refine EST.bind_ok.mpr ⟨_, _, call, ?_⟩
      change EST.Out.ok (some (checkPin _ _ _)) _ = _
      rw [(checked _ replayed _).mpr ⟨rfl, req, pin⟩]
  · rename_i skipped
    rw [mem_plan, outstanding_iff] at skipped
    constructor
    · intro h; cases h
    · rintro ⟨accepted, unmet, allowed, _⟩
      exact (skipped ⟨⟨accepted, unmet⟩, allowed⟩).elim

/-- Discharging this occurrence suppresses even an exact registry retry.
No IO step is needed to reject a plan at the supplied observation. -/
public theorem discharged (s : Token) (accepted : List (Trigger × Submission))
    (permits : (Trigger × Submission) → String × String → Bool)
    {a r chosen}
    (qualified : (Joint.constrained m o check).qualifies a r chosen)
    (cited : Cited o cut read a (Joint.rows m o chosen))
    (allowed : permits (trigger, request) (r.source.id, r.source.effectiveInputs) = true) :
    registerPinned registry scope (snapshot m o (confirmed o check cut read) accepted) permits
      trigger request input encode s = .ok none s := by
  have excluded : (trigger, request) ∉ plan
      (snapshot m o (confirmed o check cut read) accepted) permits input := by
    intro planned
    exact ((outstanding_iff m o check cut read accepted permits _).mp
      ((mem_plan ..).mp planned).1).2 ⟨a, r, chosen, qualified, cited, allowed⟩
  unfold registerPinned
  rw [ite_eq_right excluded]
  rfl

/-- Replaying a protected trigger through the allocation authority recovers
its original attempt even when resolution changes. The standing caller
accepts that reply only for the complete original input. The provider
must deliver the result from the indicated owner and history. -/
public theorem protected_pin [DecidableEq Scope]
    {allocation : Allocation} {log view : List Command} {epoch : Nat}
    {before after : AuthorityPromotion.State Command} {s t : Token}
    {original : ResolvedInput String String Provenance Specification}
    {sample : Snapshot (Trigger × Submission) String String}
    {permits : (Trigger × Submission) → String × String → Bool}
    (planned : (trigger, run.request) ∈ plan sample permits input)
    (bound : run.binding = encode original)
    (faithful : Function.Injective encode)
    (stored : (recover allocation log).history (scope, trigger) = some run)
    (covered : log <+: before.protectedLog)
    (steps : Relation.ReflTransGen AuthorityPromotion.State.Step before after)
    (served : after.CanServe epoch view)
    (delivered : registry.ensure scope trigger run.request (encode input) s =
      .ok (register allocation (recover allocation after.writer.observation)
        ⟨⟨(scope, trigger), run.request⟩, encode input⟩).1 t) :
    registry.ensure scope trigger run.request (encode input) s = .ok (.replayed run) t ∧
    (input = original → registerPinned registry scope sample permits trigger run.request input encode s =
      .ok (some (.replayed run)) t) ∧
    (input ≠ original → registerPinned registry scope sample permits trigger run.request input encode s =
      .ok (some .conflict) t) := by
  rw [(protected_retry stored covered steps served (encode input)).2] at delivered
  refine ⟨delivered, ?_, ?_⟩
  · intro same
    unfold registerPinned
    rw [ite_eq_left planned]
    refine EST.bind_ok.mpr ⟨_, _, delivered, ?_⟩
    simp [checkPin, bound, same]
    rfl
  · intro changed
    have mismatch : run.binding ≠ encode input := fun h => changed (faithful (h.symm.trans bound))
    unfold registerPinned
    rw [ite_eq_left planned]
    refine EST.bind_ok.mpr ⟨_, _, delivered, ?_⟩
    simp [checkPin, mismatch]
    rfl

end Trigger

end Hydra.Controller.StandingEvaluation.Release
