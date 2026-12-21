module

public import HydraEvaluationLaws.Execution.PublishedRelease
public import HydraRegistryLaws.Execution.RealizationRegistration
public import Mathlib.Order.Bounds.Defs
import all HydraStoreApi.AdmissibleRealization
import all HydraStoreApi.Realization
import all HydraStoreApi.Evaluation
import all HydraAuthorityLaws.StandingDemand
import all HydraAuthorityLaws.Execution.Release
import all HydraRegistryLaws.Execution.RealizationRegistration
import all HydraEvaluationLaws.Execution.PublishedRelease

/-! A completed release scan with one named output per registered job.
The registry observation, history, policy and destination are fixed across
both batches. Compare ranks only after checking the actual witness family. -/

namespace Hydra.Release

open Evaluation JobPublication

/-- A constituent receipt retains the registration key and interpretation
that supplied the answer, including the terminal derivation. -/
public structure Constituent (Job Derivation Output Artifact : Type*) where
  /-- Completion generation cited by the receipt. -/
  key : Completion.Key
  /-- Positive report used to interpret the request. -/
  job : Job
  /-- Realization including generated outputs. -/
  interpretation : Realization.Interpretation Derivation Output Artifact
  /-- Derivation reached after following the registered chain. -/
  terminal : Derivation
  /-- Artifact claimed for the requested output. -/
  artifact : Artifact

/-- Inputs to a release decision over an independent selection. A single
attempt identity includes the invocation and producer identity. -/
public structure Policy (Attempt Name Id Key Provenance Job Diagnostic Evidence Fact
    Derivation Output Artifact Address Rank : Type*) [DecidableEq Name] where
  /-- Names supplied independently of both receipt batches. -/
  selected : List Name
  /-- Named output required for each job. -/
  output : Name → Output
  /-- Registered input observation and policy rank for each candidate. -/
  expected : Attempt → InputObservation Id Key Provenance × Rank
  /-- Attempt, result and ordered job names read back from the scan. -/
  scan : Attempt → (Attempt × Result Id Key Provenance Name Job Diagnostic) × List Name
  /-- Attempts with a successful terminal at the end of this scan. -/
  completed : Set Attempt
  /-- Discovery retained under the same attempt identities. -/
  history : MembershipHistory Attempt Id Key Provenance Name Job Diagnostic
  /-- Diagnostics outside the selection may also block release. -/
  fatal : Name → Diagnostic → Prop
  /-- Immutable realization bindings observed together. -/
  registry : Realization.Registration.State Attempt Name Output Evidence
  /-- Canonical report position and evidence for this attributed job. -/
  citation : Attempt → InputObservation Id Key Provenance → Name → Job → Nat × Evidence
  /-- First set of accepted completion receipts. -/
  left : Set (Constituent Job Derivation Output Artifact)
  /-- Second set of accepted completion receipts. -/
  right : Set (Constituent Job Derivation Output Artifact)
  /-- Policy for accepting interpretations of one job. -/
  allowed : InputObservation Id Key Provenance → Job →
    Demand Fact (Realization.Interpretation Derivation Output Artifact)
  /-- Derivation obtained from a positive job report. -/
  root : Job → Derivation
  /-- Which artifacts are derivations. -/
  asDerivation : Artifact → Option Derivation
  /-- Generated outputs to follow before selecting the named output. -/
  chain : Name → List Output
  /-- Single destination observation shared across both batches. -/
  destination : DestinationObservation Artifact Address
  /-- Facts supplied to the acceptance policy. -/
  facts : Set Fact
  /-- Cross-member constraints on the complete receipts before ranking. -/
  joint : Attempt → (selected.toFinset → Constituent Job Derivation Output Artifact) → Prop

namespace Policy

variable {Attempt Name Id Key Provenance Job Diagnostic Evidence Fact
    Derivation Output Artifact Address Rank : Type*} [DecidableEq Name]
    (p : Policy Attempt Name Id Key Provenance Job Diagnostic Evidence Fact
      Derivation Output Artifact Address Rank)

local notation "Receipt" => Constituent Job Derivation Output Artifact
local notation "Run" => Result Id Key Provenance Name Job Diagnostic
local notation "Family" => p.selected.toFinset → Receipt

/-- A selected job's key must cite the exact attributed positive report.
The same interpretation resolves its chain and named output. -/
public def supplies (a : Attempt) (r : Run) (n : Name) (c : Receipt) : Prop :=
  let report := p.citation a r.source n c.job
  r.discovery.lookup n = .present c.job ∧
  p.registry.bindings ⟨a, n, p.output n⟩ = some ⟨report.1, report.2, c.key⟩ ∧
  c.interpretation ∈ p.allowed r.source c.job p.facts ∧
  c.interpretation.resolveChain p.asDerivation (p.root c.job) (p.chain n) = some c.terminal ∧
  c.interpretation.output c.terminal (p.output n) = some c.artifact

/-- Interpret only supplied receipts at this attempt and destination.
Scan accounting and diagnostics come from the common reference. -/
public def batch (a : Attempt) (r : Run) (receipts : Set Receipt) :
    View (fun _ : Name => Receipt) where
  accounted required := required = p.selected.toFinset
  failed := ∃ n d, r.discovery.report n = some (.error d) ∧ p.fatal n d
  impossible := ∅
  results n := {c | c ∈ receipts ∧ p.supplies a r n c ∧
    AddressedClosure.usable p.destination.references p.destination.resolve
      p.destination.accepted {c.artifact}}

/-- Check a completed scan before considering individual receipts. All names
at which a fatal diagnostic could occur must be covered. -/
public def bound (a : Attempt) (r : Run) : Prop :=
  p.registry.Valid ∧ p.history a = some r ∧ r.source = (p.expected a).1 ∧
  (p.scan a).1 = (a, r) ∧ a ∈ p.completed ∧ p.selected ≠ [] ∧
  (∀ n, n ∈ p.selected ∨ (∃ d, p.fatal n d) → n ∈ r.discovery.coverage)

/-- Check scan cardinality, uniqueness and inclusion, then require the
same selected family to pass both the merged view and the joint guard. -/
public def accepts (a : Attempt) (r : Run) (chosen : Family) : Prop :=
  p.bound a r ∧
  ((p.scan a).2.length = p.selected.length ∧ (p.scan a).2.Nodup ∧
    (p.scan a).2 ⊆ p.selected) ∧
  chosen ∈ ((p.batch a r p.left).merge (p.batch a r p.right)).eligible p.selected.toFinset ∧
  p.joint a chosen

/-- Denotation of a complete receipt family. The order may vary. All
chosen artifacts have to be usable together at the same destination. -/
public def qualifies (a : Attempt) (r : Run) (chosen : Family) : Prop :=
  p.bound a r ∧ p.selected.Nodup ∧ (p.scan a).2.Perm p.selected ∧
  (∀ n d, r.discovery.report n = some (.error d) → ¬ p.fatal n d) ∧
  (∀ n, chosen n ∈ p.left ∪ p.right ∧ p.supplies a r n.val (chosen n)) ∧
  AddressedClosure.usable p.destination.references p.destination.resolve
    p.destination.accepted (⋃ n, {(chosen n).artifact}) ∧ p.joint a chosen

/-- Checking the merged receipt view is equivalent to checking a permutation
of the independent inventory and one coherent, jointly usable family. -/
public theorem accepts_iff (a : Attempt) (r : Run) (chosen : Family) :
    p.accepts a r chosen ↔ p.qualifies a r chosen := by
  simp only [accepts, qualifies, scan_names_iff, View.eligible, View.blocked, View.merge,
    batch, Set.mem_ofPred_eq, Set.mem_union, Set.notMem_empty, or_self,
    true_and, usable_iUnion]
  grind

variable {p} {a : Attempt} {r : Result Id Key Provenance Name Job Diagnostic}
    {chosen : p.selected.toFinset → Constituent Job Derivation Output Artifact}

/-- An accepted scan names the retained result at its registered source. -/
public theorem recorded (yes : p.accepts a r chosen) : p.history a = some r := yes.1.2.1

/-- The observed attempt, provenance and discovery have to match the
registered attempt's expected source and retained result before projection. -/
public theorem exact_scan (yes : p.accepts a r chosen) :
    (p.scan a).1 = (a, r) ∧ r.source = (p.expected a).1 ∧ a ∈ p.completed :=
  ⟨yes.1.2.2.2.1, yes.1.2.2.1, yes.1.2.2.2.2.1⟩

/-- Even with the right generation, a receipt is rejected if its chosen
interpretation lacks the requested output or supplies another artifact. -/
public theorem wrong_artifact (n : p.selected.toFinset)
    (wrong : (chosen n).interpretation.output (chosen n).terminal (p.output n.val) ≠
      some (chosen n).artifact) : ¬ p.accepts a r chosen := by
  intro yes
  have supplied := (((p.accepts_iff _ _ _).mp yes).2.2.2.2.1 n).2
  exact wrong supplied.2.2.2.2

/-- The actual chosen artifacts form an eligible selection for the original
publication semantics at this attempt, with the same admitted interpretations. -/
public theorem publishes (yes : p.accepts a r chosen) :
    (fun (n : p.selected.toFinset) (_ : ↥({p.output n.val} : Set Output)) => (chosen n).artifact) ∈
      (published p.history a r (↑p.selected.toFinset) p.fatal p.allowed p.root
        p.asDerivation p.chain (fun n => {p.output n}) p.destination p.facts
        (recorded yes)).eligible p.selected.toFinset := by
  obtain ⟨_, _, _, good, members, usable, _⟩ := (p.accepts_iff _ _ _).mp yes
  rw [mem_published_iff]
  refine ⟨rfl, good, ?_, ?_⟩
  · intro n
    obtain ⟨present, _, allowed, resolved, output⟩ := (members n).2
    refine ⟨(chosen n).job, present, (chosen n).interpretation, allowed,
      (chosen n).terminal, resolved, ?_⟩
    rintro ⟨o, ho⟩
    have eq := Set.mem_singleton_iff.mp ho
    subst o
    exact output
  · rw [usable_iUnion] at usable ⊢
    intro n
    have : Nonempty (↥({p.output n.val} : Set Output)) := ⟨⟨_, rfl⟩⟩
    simpa only [Set.range_const] using usable n

/-- Any permitted accepted attempt discharges a standing publication
request. Other attempts may have higher rank. -/
public theorem discharges {Request : Type*} (permitted : Request → Set (Id × Key))
    {accepted : Set Request} {request : Request} (yes : p.accepts a r chosen)
    (permits : ((p.expected a).1.id, (p.expected a).1.effectiveInputs) ∈ permitted request) :
    request ∉ StandingDemand.outstanding permitted accepted
      (StandingDemand.publishedResults p.history (↑p.selected.toFinset) p.fatal
        p.allowed p.root p.asDerivation p.chain (fun n => {p.output n})
        p.destination p.facts p.selected.toFinset) := by
  intro pending
  apply pending.2
  refine ⟨r, ⟨a, yes.1.2.1, (View.display_succeeded_iff _ _).mpr ⟨_, publishes yes⟩⟩, ?_⟩
  rwa [yes.1.2.2.1]

/-- A missing selected job cannot be hidden by omitting its receipt too. -/
public theorem omitted (n : Name) (required : n ∈ p.selected) (missing : n ∉ (p.scan a).2) :
    ¬ p.accepts a r chosen := by
  intro yes
  exact missing (((p.accepts_iff _ _ _).mp yes).2.2.1.mem_iff.mpr required)

/-- A receipt key registered for a different output, job or attempt
cannot stand in for a required selection in either batch. -/
public theorem crossed (n : p.selected.toFinset)
    {origin : Realization.Registration.Origin Attempt Name Output}
    {binding : Realization.Registration.Binding Evidence}
    (registered : p.registry.bindings origin = some binding)
    (same : binding.key = (chosen n).key)
    (wrong : origin ≠ ⟨a, n.val, p.output n.val⟩) :
    ¬ p.accepts a r chosen := by
  intro yes
  have supplied := (((p.accepts_iff _ _ _).mp yes).2.2.2.2.1 n).2
  exact wrong (yes.1.1.2 _ _ _ _ registered supplied.2.1 same)

/-- A closure failure at the common destination rules out this family,
regardless of successes at separate destinations. -/
public theorem unavailable
    (missing : ¬ AddressedClosure.usable p.destination.references p.destination.resolve
      p.destination.accepted (⋃ n, {(chosen n).artifact})) :
    ¬ p.accepts a r chosen :=
  fun yes => missing ((p.accepts_iff _ _ _).mp yes).2.2.2.2.2.1

variable (p) [Preorder Rank]

/-- Compare only candidates with an accepted family at this same observation. -/
public def current (a : Attempt) (r : Run) (chosen : Family) : Prop :=
  p.accepts a r chosen ∧
  ∀ b s family, p.accepts b s family → (p.expected b).2 ≤ (p.expected a).2

/-- All ties at the greatest jointly qualifying rank survive. A higher
rank with only incompatible receipts does not suppress a lower release. -/
public theorem current_iff (a : Attempt) (r : Run) (chosen : Family) :
    p.current a r chosen ↔ p.qualifies a r chosen ∧
      IsGreatest {rank | ∃ b s family, p.qualifies b s family ∧ (p.expected b).2 = rank}
        (p.expected a).2 := by
  simp only [current, accepts_iff]
  constructor
  · rintro ⟨ok, best⟩
    refine ⟨ok, ⟨a, r, chosen, ok, rfl⟩, ?_⟩
    rintro _ ⟨b, s, family, qualified, rfl⟩
    exact best b s family qualified
  · rintro ⟨ok, _, upper⟩
    exact ⟨ok, fun b s family qualified => upper ⟨b, s, family, qualified, rfl⟩⟩

/-- Two possibly incomplete deliveries. The version identifies the complete
policy observation, including the admitted roster and ranks, retained
history, registration scope, joint constraints and receiving cut. -/
public structure Delivery (Version Witness : Type*) where
  /-- Version cited by the first provider. -/
  first : Version
  /-- First receipt set, including the actual interpretation. -/
  left : Set Witness
  /-- Version cited by the second provider. -/
  second : Version
  /-- Second receipt set. -/
  right : Set Witness

variable {Version : Type*} (d : Delivery Version (Constituent Job Derivation Output Artifact))

/-- Use the independent policy for every field other than the two
delivered sets. In particular neither batch sets diagnostic fatality. -/
@[expose] public def delivered := { p with left := d.left, right := d.right }

/-- The named version is supplied independently of both deliveries.
Even matching versions require both sets of interpreted observations
to be supported by the same authoritative history. -/
public def Compatible (version : Version) : Prop :=
  d.first = version ∧ d.second = version ∧
  ∀ a r, p.bound a r →
    let reference := (p.batch a r p.left).merge (p.batch a r p.right)
    (p.batch a r d.left).SupportedBy reference ∧
    (p.batch a r d.right).SupportedBy reference

/-- Visibility concerns every actual witness, not just the selected keys,
output paths or the existence of some family at that attempt. -/
public def Visible (family : Family) := ∀ n, family n ∈ d.left ∪ d.right

variable {p d} {version : Version}

omit [Preorder Rank] in
/-- Partial delivery preserves precisely the reference families whose
entire receipt assignment is available, even for generated outputs. -/
public theorem Compatible.accepts_iff (h : p.Compatible d version)
    (a : Attempt) (r : Run) (family : Family) :
    (p.delivered d).accepts a r family ↔ p.accepts a r family ∧ p.Visible d family := by
  constructor
  · intro yes
    have obs := yes
    obtain ⟨bound, scan, eligible, joint⟩ := yes
    have supported := (View.merge_supportedBy_iff ..).mpr (h.2.2 a r bound)
    have heard := supported.eligible_iff p.selected.toFinset (chosen := family) eligible
    have clear : ¬ ((p.batch a r p.left).merge (p.batch a r p.right)).blocked
        p.selected.toFinset := eligible.2.1
    refine ⟨⟨bound, scan, heard.mpr clear, joint⟩, fun n => ?_⟩
    exact ((((p.delivered d).accepts_iff ..).mp obs).2.2.2.2.1 n).1
  · rintro ⟨yes, seen⟩
    obtain ⟨bound, distinct, perm, clean, members, usable, joint⟩ := (p.accepts_iff ..).mp yes
    exact ((p.delivered d).accepts_iff ..).mpr
      ⟨bound, distinct, perm, clean, fun n => ⟨seen n, (members n).2⟩, usable, joint⟩

omit [Preorder Rank] in
/-- Full family equivalence requires covering even witnesses that never win. -/
public theorem Compatible.complete_iff (h : p.Compatible d version) :
    (∀ a r family, (p.delivered d).accepts a r family ↔ p.accepts a r family) ↔
    (∀ a r family, p.accepts a r family → p.Visible d family) := by
  constructor
  · exact fun same a r family yes => ((h.accepts_iff ..).mp ((same a r family).mpr yes)).2
  · intro all a r family
    exact ⟨fun ok => ((h.accepts_iff ..).mp ok).1,
      fun ok => (h.accepts_iff ..).mpr ⟨ok, all a r family ok⟩⟩

omit [Preorder Rank] in
/-- Recover the same attempt, source, retained result and accepted
publication of the original artifact family under the reference policy. -/
public theorem Compatible.published (h : p.Compatible d version)
    (yes : (p.delivered d).accepts a r chosen) :
    d.first = version ∧ d.second = version ∧ (p.scan a).1 = (a, r) ∧
    r.source = (p.expected a).1 ∧ a ∈ p.completed ∧
    ∃ recorded : p.history a = some r,
      (fun (n : p.selected.toFinset) (_ : ↥({p.output n.val} : Set Output)) =>
        (chosen n).artifact) ∈
        (published p.history a r (↑p.selected.toFinset) p.fatal p.allowed
          p.root p.asDerivation p.chain (fun n => {p.output n}) p.destination p.facts
          recorded).eligible p.selected.toFinset := by
  have original := ((h.accepts_iff ..).mp yes).1
  obtain ⟨scan, source, completed⟩ := exact_scan original
  exact ⟨h.1, h.2.1, scan, source, completed, recorded original, publishes original⟩

/-- A delivered winner is current at the reference exactly when every
omitted admissible family ranks at most as high. Incomparable ranks matter. -/
public theorem Compatible.current_iff (h : p.Compatible d version)
    (winner : (p.delivered d).current a r chosen) :
    p.current a r chosen ↔
    ∀ b s family, p.accepts b s family → ¬ p.Visible d family →
      (p.expected b).2 ≤ (p.expected a).2 := by
  refine ⟨fun best b s family yes _ => best.2 b s family yes,
    fun missing => ⟨((h.accepts_iff ..).mp winner.1).1, ?_⟩⟩
  intro b s family yes
  by_cases seen : p.Visible d family
  · exact winner.2 b s family ((h.accepts_iff ..).mpr ⟨yes, seen⟩)
  · exact missing b s family yes seen

/-- If a greatest reference family exists, preserving the exact set of
winners requires and suffices to deliver every tie. Lower witnesses can
still matter to standing requests. -/
public theorem Compatible.ties_iff (h : p.Compatible d version)
    (existsBest : ∃ a r family, p.current a r family) :
    (∀ a r family, (p.delivered d).current a r family ↔ p.current a r family) ↔
    ∀ a r family, p.current a r family → p.Visible d family := by
  refine ⟨fun same a r family best =>
    ((h.accepts_iff ..).mp (((same a r family).mpr best).1)).2, ?_⟩
  intro all
  have keep : ∀ a r family, p.current a r family → (p.delivered d).current a r family := by
    intro a r family best
    refine ⟨(h.accepts_iff ..).mpr ⟨best.1, all a r family best⟩, ?_⟩
    exact fun b s f ok => best.2 b s f (((h.accepts_iff ..).mp ok).1)
  obtain ⟨b, s, f, best⟩ := existsBest
  intro a r family
  refine ⟨fun winner => (h.current_iff winner).mpr ?_, keep a r family⟩
  intro u v g ok _
  exact le_trans (best.2 u v g ok) (winner.2 b s f (keep b s f best).1)

end Policy
end Hydra.Release
