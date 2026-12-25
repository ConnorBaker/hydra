module

public import HydraEvaluationLaws.Execution.PublishedRelease
public import HydraRegistryLaws.Execution.RealizationRegistration
public import Mathlib.Order.Bounds.Defs
import all HydraStoreApi.AdmissibleRealization
import all HydraStoreApi.Realization
import all HydraStoreApi.Evaluation
import all HydraAuthorityLaws.Execution.RequestResolution
import all HydraAuthorityLaws.Execution.Release
import all HydraRegistryLaws.Execution.RealizationRegistration
import all HydraEvaluationLaws.Execution.PublishedRelease

/-! A completed release scan with one named output per registered job.
The registry observation, history, policy and destination are fixed across
all batches. Compare ranks only after checking the actual witness family. -/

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
  /-- Names supplied independently of all receipt batches. -/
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
  /-- Sets of accepted completion receipts across all providers. -/
  batches : List (Set (Constituent Job Derivation Output Artifact))
  /-- Policy for accepting interpretations of one job. -/
  allowed : InputObservation Id Key Provenance → Job →
    Demand Fact (Realization.Interpretation Derivation Output Artifact)
  /-- Derivation obtained from a positive job report. -/
  root : Job → Derivation
  /-- Which artifacts are derivations. -/
  asDerivation : Artifact → Option Derivation
  /-- Generated outputs to follow before selecting the named output. -/
  chain : Name → List Output
  /-- Single destination observation shared across all batches. -/
  destination : DestinationObservation Artifact Address
  /-- Facts supplied to the acceptance policy. -/
  facts : Set Fact
  /-- Cross-member constraints on the complete receipts before ranking. -/
  joint : Attempt → (selected.toFinset → Constituent Job Derivation Output Artifact) → Prop

namespace Policy
variable {Attempt Name Id Key Provenance Job Diagnostic Evidence Fact Derivation Output Artifact Address Rank : Type*}
  [DecidableEq Name] (p : Policy Attempt Name Id Key Provenance Job Diagnostic Evidence Fact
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

/-- Merge every receipt batch supplied by the policy, starting from the empty
batch view so `p.batches = []` yields no eligible receipts. -/
public def mergedBatches (a : Attempt) (r : Run) : View (fun _ : Name => Receipt) :=
  p.batches.foldl (fun acc s => acc.merge (p.batch a r s)) (p.batch a r ∅)

private theorem foldl_batch_eq (a : Attempt) (r : Run)
    (acc : Set Receipt) (xs : List (Set Receipt)) :
    xs.foldl (fun v s => v.merge (p.batch a r s)) (p.batch a r acc) =
      p.batch a r {c | c ∈ acc ∨ ∃ s ∈ xs, c ∈ s} := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.foldl_nil, List.not_mem_nil, false_and, exists_false, or_false, Set.ofPred_mem_eq]
  | cons s rest ih =>
    dsimp only [List.foldl_cons]
    have hstep : (p.batch a r acc).merge (p.batch a r s) = p.batch a r (acc ∪ s) := by
      simp only [View.merge, batch, or_self, Set.union_empty]
      congr 1; funext n; ext c; simp [Set.mem_union]
    rw [hstep, ih (acc ∪ s)]
    congr 1; ext c; simp; tauto

/-- Folding `View.merge` across `p.batches` produces the same view as the
single batch over the union of all batches (including `p.batches = []`). -/
public theorem mergedBatches_eq (a : Attempt) (r : Run) :
    p.mergedBatches a r = p.batch a r {c | ∃ s ∈ p.batches, c ∈ s} := by
  simpa only [mergedBatches, Set.mem_empty_iff_false, false_or] using p.foldl_batch_eq a r ∅ p.batches

/-- Folding `View.merge` across `p.batches` yields the exact same eligible
families as the single batch over the union of all batches (including `[]`). -/
public theorem mergedBatches_eligible_eq (a : Attempt) (r : Run) (req : Finset Name) :
    (p.mergedBatches a r).eligible req = (p.batch a r {c | ∃ s ∈ p.batches, c ∈ s}).eligible req := by
  rw [p.mergedBatches_eq]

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
  chosen ∈ (p.mergedBatches a r).eligible p.selected.toFinset ∧
  p.joint a chosen

/-- Denotation of a complete receipt family. The order may vary. All
chosen artifacts have to be usable together at the same destination. -/
public def qualifies (a : Attempt) (r : Run) (chosen : Family) : Prop :=
  p.bound a r ∧ p.selected.Nodup ∧ (p.scan a).2.Perm p.selected ∧
  (∀ n d, r.discovery.report n = some (.error d) → ¬ p.fatal n d) ∧
  (∀ n, (∃ s ∈ p.batches, chosen n ∈ s) ∧ p.supplies a r n.val (chosen n)) ∧
  AddressedClosure.usable p.destination.references p.destination.resolve
    p.destination.accepted (⋃ n, {(chosen n).artifact}) ∧ p.joint a chosen

/-- Checking the merged receipt view is equivalent to checking a permutation
of the independent inventory and one coherent, jointly usable family. -/
public theorem accepts_iff (a : Attempt) (r : Run) (chosen : Family) : p.accepts a r chosen ↔ p.qualifies a r chosen := by
  unfold accepts qualifies
  rw [mergedBatches_eligible_eq]
  simp only [scan_names_iff, View.eligible, View.blocked,
    batch, Set.mem_ofPred_eq, Set.notMem_empty, true_and, usable_iUnion]
  grind
variable {p} {a : Attempt} {r : Result Id Key Provenance Name Job Diagnostic}
    {chosen : p.selected.toFinset → Constituent Job Derivation Output Artifact}
/-- An accepted scan names the retained result at its registered source. -/
public theorem recorded (yes : p.accepts a r chosen) : p.history a = some r := yes.1.2.1
/-- The observed attempt, provenance and discovery have to match the
registered attempt's expected source and retained result before projection. -/
public theorem exact_scan (yes : p.accepts a r chosen) : (p.scan a).1 = (a, r) ∧ r.source = (p.expected a).1 ∧ a ∈ p.completed :=
  ⟨yes.1.2.2.2.1, yes.1.2.2.1, yes.1.2.2.2.2.1⟩
/-- The actual chosen artifacts form an eligible selection for the original
publication semantics at this attempt, with the same admitted interpretations. -/
public theorem publishes (yes : p.accepts a r chosen) :
    (fun (n : p.selected.toFinset) (_ : ↥({p.output n.val} : Set Output)) => (chosen n).artifact) ∈
      (published p.history a r (↑p.selected.toFinset) p.fatal p.allowed p.root
        p.asDerivation p.chain (fun n => {p.output n}) p.destination p.facts (recorded yes)).eligible p.selected.toFinset := by
  obtain ⟨_, _, _, good, members, usable, _⟩ := (p.accepts_iff _ _ _).mp yes
  rw [mem_published_iff]; refine ⟨rfl, good, fun n => ?_, ?_⟩
  · obtain ⟨present, _, allowed, resolved, output⟩ := (members n).2
    exact ⟨(chosen n).job, present, (chosen n).interpretation, allowed, (chosen n).terminal, resolved,
      fun ⟨o, ho⟩ => Set.mem_singleton_iff.mp ho ▸ output⟩
  · rw [usable_iUnion] at usable ⊢
    exact fun n => have : Nonempty (↥({p.output n.val} : Set Output)) := ⟨⟨_, rfl⟩⟩; by
      simpa only [Set.range_const] using usable n
/-- Any permitted accepted attempt discharges a standing publication
request. Other attempts may have higher rank. -/
public theorem discharges {Request : Type*} (permitted : Request → Set (Id × Key))
    {accepted : Set Request} {request : Request} (yes : p.accepts a r chosen)
    (permits : ((p.expected a).1.id, (p.expected a).1.effectiveInputs) ∈ permitted request) :
    request ∉ StandingDemand.outstanding permitted accepted (StandingDemand.publishedResults p.history
        (↑p.selected.toFinset) p.fatal p.allowed p.root p.asDerivation p.chain (fun n => {p.output n})
        p.destination p.facts p.selected.toFinset) := fun pending =>
  pending.2 ⟨r, ⟨a, yes.1.2.1, (View.display_succeeded_iff _ _).mpr ⟨_, publishes yes⟩⟩, yes.1.2.2.1 ▸ permits⟩
/-- A missing selected job cannot be hidden by omitting its receipt too. -/
public theorem omitted (n : Name) (required : n ∈ p.selected) (missing : n ∉ (p.scan a).2) : ¬ p.accepts a r chosen :=
  fun yes => missing (((p.accepts_iff _ _ _).mp yes).2.2.1.mem_iff.mpr required)
/-- A receipt key registered for a different output, job or attempt
cannot stand in for a required selection in any batch. -/
public theorem crossed (n : p.selected.toFinset) {origin : Realization.Registration.Origin Attempt Name Output}
    {binding : Realization.Registration.Binding Evidence} (registered : p.registry.bindings origin = some binding)
    (same : binding.key = (chosen n).key) (wrong : origin ≠ ⟨a, n.val, p.output n.val⟩) : ¬ p.accepts a r chosen :=
  fun yes => wrong (yes.1.1.2 _ _ _ _ registered (((p.accepts_iff _ _ _).mp yes).2.2.2.2.1 n).2.2.1 same)
/-- A closure failure at the common destination rules out this family,
regardless of successes at separate destinations. -/
public theorem unavailable (missing : ¬ AddressedClosure.usable p.destination.references p.destination.resolve
      p.destination.accepted (⋃ n, {(chosen n).artifact})) : ¬ p.accepts a r chosen :=
  fun yes => missing ((p.accepts_iff _ _ _).mp yes).2.2.2.2.2.1
variable (p) [Preorder Rank]
/-- Compare only candidates with an accepted family at this same observation. -/
public def current (a : Attempt) (r : Run) (chosen : Family) : Prop :=
  p.accepts a r chosen ∧ ∀ b s family, p.accepts b s family → (p.expected b).2 ≤ (p.expected a).2
/-- All ties at the greatest jointly qualifying rank survive. A higher
rank with only incompatible receipts does not suppress a lower release. -/
public theorem current_iff (a : Attempt) (r : Run) (chosen : Family) :
    p.current a r chosen ↔ p.qualifies a r chosen ∧
      IsGreatest {rank | ∃ b s family, p.qualifies b s family ∧ (p.expected b).2 = rank} (p.expected a).2 := by
  simp only [current, accepts_iff]
  exact ⟨fun ⟨ok, best⟩ => ⟨ok, ⟨a, r, chosen, ok, rfl⟩, fun _ ⟨b, s, f, q, e⟩ => e ▸ best b s f q⟩,
    fun ⟨ok, _, upper⟩ => ⟨ok, fun b s f q => upper ⟨b, s, f, q, rfl⟩⟩⟩

/-- Possibly incomplete deliveries across any number of providers. Each
version identifies the complete policy observation, including the admitted
roster and ranks, retained history, registration scope, joint constraints
and receiving cut. -/
public structure Delivery (Version Witness : Type*) where
  /-- Version cited by each provider paired with its receipt set. -/
  batches : List (Version × Set Witness)

variable {Version : Type*} (d : Delivery Version (Constituent Job Derivation Output Artifact))

/-- Use the independent policy for every field other than the delivered
receipt sets. In particular no batch sets diagnostic fatality. -/
@[expose] public def delivered := { p with batches := d.batches.map Prod.snd }

/-- The named version is supplied independently of all deliveries.
Even matching versions require every set of interpreted observations
to be supported by the same authoritative history. -/
public def Compatible (version : Version) : Prop :=
  (∀ entry ∈ d.batches, entry.1 = version) ∧
  ∀ a r, p.bound a r →
    let reference := p.mergedBatches a r
    ∀ entry ∈ d.batches, (p.batch a r entry.2).SupportedBy reference

/-- Visibility concerns every actual witness, not just the selected keys,
output paths or the existence of some family at that attempt. -/
public def Visible (family : Family) := ∀ n, ∃ entry ∈ d.batches, family n ∈ entry.2

variable {p d} {version : Version}
omit [Preorder Rank] in
/-- Partial delivery preserves precisely the reference families whose
entire receipt assignment is available, even for generated outputs. -/
public theorem Compatible.accepts_iff (h : p.Compatible d version) (a : Attempt) (r : Run) (family : Family) :
    (p.delivered d).accepts a r family ↔ p.accepts a r family ∧ p.Visible d family := by
  refine ⟨fun obs => ?_, fun ⟨yes, seen⟩ => ?_⟩
  · have yes := obs; obtain ⟨bound, scan, eligible, joint⟩ := obs
    have hdel : (p.delivered d).mergedBatches a r =
        p.batch a r {c | ∃ entry ∈ d.batches, c ∈ entry.2} := by
      have h := (p.delivered d).mergedBatches_eq a r
      have hs : {c | ∃ s ∈ (p.delivered d).batches, c ∈ s} =
          {c | ∃ entry ∈ d.batches, c ∈ entry.2} := by
        ext c; simp only [Set.mem_ofPred_eq, delivered, List.mem_map, Prod.exists]
        exact ⟨fun ⟨s, ⟨v, b, hv, hbs⟩, hc⟩ => ⟨v, b, hv, hbs ▸ hc⟩,
          fun ⟨v, b, hv, hc⟩ => ⟨b, ⟨v, b, hv, rfl⟩, hc⟩⟩
      rw [h, hs]; rfl
    have hsup : ((p.delivered d).mergedBatches a r).SupportedBy (p.mergedBatches a r) := by
      have href := p.mergedBatches_eq a r
      rw [hdel, href]
      refine ⟨fun _ h => h, id, Set.Subset.rfl, fun n c hc => ?_⟩
      obtain ⟨⟨entry, hentry, hce⟩, hsupp, husable⟩ := hc
      have hsub := h.2 a r bound entry hentry
      rw [href] at hsub
      exact hsub.2.2.2 n ⟨hce, hsupp, husable⟩
    have hnoblock : ¬ (p.mergedBatches a r).blocked p.selected.toFinset := by
      have h := eligible.2.1
      change ¬ ((p.delivered d).mergedBatches a r).blocked p.selected.toFinset at h
      rw [hdel] at h; rw [p.mergedBatches_eq]
      exact h
    have heard := hsup.eligible_iff p.selected.toFinset (chosen := family) eligible
    have hvis : p.Visible d family := fun n => by
      obtain ⟨s, hs, hmem⟩ := ((((p.delivered d).accepts_iff ..).mp yes).2.2.2.2.1 n).1
      obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hs
      exact ⟨entry, hentry, hmem⟩
    exact ⟨⟨bound, scan, heard.mpr hnoblock, joint⟩, hvis⟩
  · obtain ⟨bound, distinct, perm, clean, members, usable, joint⟩ := (p.accepts_iff ..).mp yes
    refine ((p.delivered d).accepts_iff ..).mpr
      ⟨bound, distinct, perm, clean, fun n => ⟨?_, (members n).2⟩, usable, joint⟩
    obtain ⟨entry, hentry, hmem⟩ := seen n
    exact ⟨entry.2, List.mem_map_of_mem hentry, hmem⟩
omit [Preorder Rank] in
/-- Full family equivalence requires covering even witnesses that never win. -/
public theorem Compatible.complete_iff (h : p.Compatible d version) :
    (∀ a r family, (p.delivered d).accepts a r family ↔ p.accepts a r family) ↔
    (∀ a r family, p.accepts a r family → p.Visible d family) :=
  ⟨fun same a r family yes => ((h.accepts_iff ..).mp ((same a r family).mpr yes)).2,
   fun all a r family => ⟨fun ok => ((h.accepts_iff ..).mp ok).1, fun ok => (h.accepts_iff ..).mpr ⟨ok, all a r family ok⟩⟩⟩
omit [Preorder Rank] in
/-- Recover the same attempt, source, retained result and accepted
publication of the original artifact family under the reference policy. -/
public theorem Compatible.published (h : p.Compatible d version) (yes : (p.delivered d).accepts a r chosen) :
    (∀ entry ∈ d.batches, entry.1 = version) ∧ (p.scan a).1 = (a, r) ∧
    r.source = (p.expected a).1 ∧ a ∈ p.completed ∧
    ∃ recorded : p.history a = some r,
      (fun (n : p.selected.toFinset) (_ : ↥({p.output n.val} : Set Output)) => (chosen n).artifact) ∈
        (published p.history a r (↑p.selected.toFinset) p.fatal p.allowed p.root p.asDerivation p.chain
          (fun n => {p.output n}) p.destination p.facts recorded).eligible p.selected.toFinset := by
  have original := ((h.accepts_iff ..).mp yes).1; obtain ⟨scan, source, completed⟩ := exact_scan original
  exact ⟨h.1, scan, source, completed, recorded original, publishes original⟩
/-- A delivered winner is current at the reference exactly when every
omitted admissible family ranks at most as high. Incomparable ranks matter. -/
public theorem Compatible.current_iff (h : p.Compatible d version) (winner : (p.delivered d).current a r chosen) :
    p.current a r chosen ↔ ∀ b s family, p.accepts b s family → ¬ p.Visible d family → (p.expected b).2 ≤ (p.expected a).2 :=
  ⟨fun best b s family yes _ => best.2 b s family yes,
   fun missing => ⟨((h.accepts_iff ..).mp winner.1).1, fun b s family yes => by
     by_cases seen : p.Visible d family
     · exact winner.2 b s family ((h.accepts_iff ..).mpr ⟨yes, seen⟩)
     · exact missing b s family yes seen⟩⟩

end Policy
end Hydra.Release
