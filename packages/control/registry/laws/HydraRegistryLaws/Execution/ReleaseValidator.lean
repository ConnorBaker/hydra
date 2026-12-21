module

public import HydraRegistryLaws.Execution.ReleasePolicy
import Batteries.Data.Except
import all HydraRegistryLaws.Execution.ReleasePolicy
import all HydraRegistryLaws.Execution.RealizationRegistration
import all HydraStoreApi.Evaluation
import all HydraStoreApi.Realization
import all HydraStoreApi.AddressedClosure
import all HydraRegistryRealizationApi.Types
import all HydraCompletionApi.Completion

/-! Finite validation for direct releases. Each selected report names one
output and its artifact. The receiver supplies a closed certificate of
accepted artifacts at a single cut. Providers authenticate these inputs. -/

namespace Hydra.Release.Validator
open Evaluation

public abbrev Path := List String
/-- Producer authority, invocation and retry number. -/
public abbrev Attempt := String × Nat × Nat
/-- Observation identity, effective inputs and provenance. -/
public abbrev Source := String × String × String

/-- The expected registry and the receiver cut are supplied separately
from the observations to be checked. Larger ranks are preferred. -/
public structure Manifest where
  /-- Selected job paths paired with their required output names. -/
  selection : List (Path × String)
  /-- Candidate attempts with their expected sources and preference ranks. -/
  candidates : List (Attempt × Source × Nat)
  /-- Registry scope required for both receipt batches. -/
  registry : String
  /-- Expected receiver identity and acceptance epoch. -/
  destination : String × Nat

/-- The ordinal belongs to the original journal, independently of scan order. -/
public structure Job where
  /-- Position of this report in the original journal. -/
  ordinal : Nat
  /-- Derivation named by the report. -/
  derivation : String
  /-- Output name within the derivation. -/
  output : String
  /-- Artifact expected for that output. -/
  artifact : String
  deriving DecidableEq

/-- A completed scan must agree with the retained result. This profile
treats every diagnostic in the selected inventory as fatal. -/
public structure Scan where
  /-- Attempt identified by the scan. -/
  attempt : Attempt
  /-- Inputs and provenance observed during evaluation. -/
  source : Source
  /-- Job reports or diagnostics indexed by segmented path. -/
  reports : List (Path × Except Unit Job)
  /-- Paths covered by the scan. -/
  coverage : List Path
  /-- Whether the scan completed successfully. -/
  succeeded : Bool
  deriving DecidableEq

public abbrev Origin := Realization.Registration.Origin Attempt Path String
public abbrev Evidence := Source × Job
public abbrev Binding := Nat × Evidence × Completion.Key

/-- The provider's immutable generation assignment under one scope. -/
public structure Registry where
  /-- Identity of the registry that allocated the keys. -/
  scope : String
  /-- Exclusive upper bound on allocated request numbers. -/
  next : Nat
  /-- Original registrations paired with their immutable bindings. -/
  rows : List (Origin × Binding)

/-- A successful direct realization cites a report and its allocated key.
The realized artifact still has to match the named output in that report. -/
public structure Receipt where
  /-- Completion key allocated by the registry. -/
  key : Completion.Key
  /-- Report cited by the successful realization. -/
  job : Job
  /-- Artifact returned by the realization. -/
  artifact : String

/-- Successful receipts collected under a single registry scope. -/
public structure Batch where
  /-- Registry scope claimed by the batch. -/
  scope : String
  /-- Successful realizations available for selection. -/
  successes : List Receipt

/-- Each row gives one accepted artifact and its complete direct references.
Addresses in this profile are immutable artifact identifiers. -/
public structure Destination where
  /-- Receiver identity and epoch of this observation. -/
  cut : String × Nat
  /-- Accepted artifacts paired with their direct references. -/
  objects : List (String × List String)

/-- The scan, history and registry are separate observations. -/
public structure Observations where
  /-- Scan supplied for each candidate attempt. -/
  scan : Attempt → Scan
  /-- Retained scan for each attempt, when available. -/
  history : Attempt → Option Scan
  /-- Registration snapshot used to check receipt keys. -/
  registry : Registry
  /-- First batch searched for matching receipts. -/
  left : Batch
  /-- Second batch searched for matching receipts. -/
  right : Batch
  /-- Shared receiver observation for all selected artifacts. -/
  destination : Destination

private def input (s : Source) : InputObservation String String String := ⟨s.1, s.2.1, s.2.2⟩
public def result (s : Scan) : Result String String String Path Job Unit :=
  ⟨input s.source, ⟨fun n => s.reports.lookup n, {n | n ∈ s.coverage}⟩⟩
private def interpret (j : Job) : Realization.Interpretation String String String :=
  fun d => if d = j.derivation then some fun o => if o = j.output then some j.artifact else none else none
public def Receipt.witness (c : Receipt) : Constituent Job String String String :=
  ⟨c.key, c.job, interpret c.job, c.job.derivation, c.artifact⟩
private def state (r : Registry) : Realization.Registration.State Attempt Path String Evidence :=
  ⟨r.next, fun origin => (r.rows.lookup origin).map fun b => ⟨b.1, b.2.1, b.2.2⟩⟩
private def Registry.check (r : Registry) : Bool :=
  decide ((r.rows.map Prod.fst).Nodup ∧ ∀ x ∈ r.rows,
    x.2.2.2.request.toNat < r.next ∧ ∀ y ∈ r.rows, x.2.2.2 = y.2.2.2 → x.1 = y.1)
private theorem registry_valid (r : Registry) (ok : r.check) : (state r).Valid := by
  have checked := (of_decide_eq_true ok).2
  have entry {o b} (h : (state r).bindings o = some b) : (o, b.ordinal, b.evidence, b.key) ∈ r.rows := by
    obtain ⟨v, found, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨l, t, eq, _⟩ := List.lookup_eq_some_iff.mp found
    exact eq ▸ List.mem_append_right _ List.mem_cons_self
  exact ⟨fun _ _ h => (checked _ (entry h)).1, fun _ _ _ _ h k eq => (checked _ (entry h)).2 _ (entry k) eq⟩
variable (m : Manifest) (o : Observations)
public def attempts := m.candidates.map Prod.fst
public def names := m.selection.map Prod.fst
private def expected (a : Attempt) := (m.candidates.lookup a).getD (("", "", ""), 0)
private def output (n : Path) := (m.selection.lookup n).getD ""
private def artifacts := o.destination.objects.map Prod.fst
/-- Validate the whole certificate, including references of dependencies. -/
public def closed : Bool := decide ((artifacts o).Nodup ∧ ∀ x ∈ o.destination.objects, x.2 ⊆ artifacts o)
private def context : Bool :=
  o.registry.check && closed o && decide ((attempts m).Nodup ∧
    o.registry.scope = m.registry ∧ o.left.scope = m.registry ∧ o.right.scope = m.registry ∧ o.destination.cut = m.destination)
private def uniqueOrdinals (s : Scan) : Bool :=
  decide (s.reports.filterMap fun row => row.2.toOption.map Job.ordinal).Nodup
private def completed (a : Attempt) : Bool :=
  let s := o.scan a
  context m o && (uniqueOrdinals s && s.succeeded) && decide (a ∈ attempts m ∧ s.attempt = a ∧
    o.history a = some s ∧ names m ⊆ s.coverage)
public def policy : Policy Attempt Path String String String Job Unit Evidence Unit String String String String Nat where
  selected := names m
  output := output m
  expected a := (input (expected m a).1, (expected m a).2)
  scan a := (((o.scan a).attempt, result (o.scan a)), (o.scan a).reports.map Prod.fst)
  completed := {a | completed m o a}
  history a := (o.history a).map result
  fatal n _ := n ∈ names m
  registry := state o.registry
  citation _ s _ j := (j.ordinal, (s.id, s.effectiveInputs, s.provenance), j)
  left := Receipt.witness '' {c | c ∈ o.left.successes}
  right := Receipt.witness '' {c | c ∈ o.right.successes}
  allowed _ j _ := {interpret j}
  root := Job.derivation
  asDerivation _ := none
  chain _ := []
  destination := ⟨fun p => {q | q ∈ (o.destination.objects.lookup p).getD []}, some, {p | p ∈ artifacts o}⟩
  facts := ∅
  joint _ _ := True
private def matchesJob (a : Attempt) (n : Path) (c : Receipt) : Bool :=
  let s := o.scan a
  decide (s.reports.lookup n = some (.ok c.job) ∧
    o.registry.rows.lookup ⟨a, n, output m n⟩ = some (c.job.ordinal, (s.source, c.job), c.key) ∧
    output m n = c.job.output ∧ c.job.artifact = c.artifact ∧ c.artifact ∈ artifacts o)
/-- Search only the two batches supplied for this observation. -/
public def choose (a : Attempt) (n : Path) : Option Receipt := (o.left.successes ++ o.right.successes).find? (matchesJob m o a n)
/-- Reject incomplete, duplicate or foreign inventories before ranking. -/
public def eligible (a : Attempt) : Bool :=
  let s := o.scan a; let seen := s.reports.map Prod.fst
  completed m o a && decide (s.source = (expected m a).1 ∧ names m ≠ [] ∧
    seen.length = (names m).length ∧ seen.Nodup ∧ seen ⊆ names m) && (names m).all fun n => (choose m o a n).isSome
/-- Return every tie at the highest eligible rank. -/
public def current : List Attempt :=
  let candidates := (attempts m).filter (eligible m o)
  candidates.filter fun a => candidates.all fun b => decide ((expected m b).2 ≤ (expected m a).2)
private theorem usable (ok : closed o) (x : String) :
    AddressedClosure.usable (policy m o).destination.references (policy m o).destination.resolve
      (policy m o).destination.accepted {x} ↔ x ∈ artifacts o := by
  rw [AddressedClosure.usable_iff_exists_closed_subset]
  refine ⟨fun ⟨_, roots, included, _⟩ => included (roots rfl), fun member =>
    ⟨{p | p ∈ artifacts o}, Set.singleton_subset_iff.mpr member, Set.Subset.rfl, fun p _ q ref => ?_⟩⟩
  change q ∈ (o.destination.objects.lookup p).getD [] at ref
  cases found : o.destination.objects.lookup p with
  | none => simp [found] at ref
  | some _ =>
    obtain ⟨_, _, eq, _⟩ := List.lookup_eq_some_iff.mp found
    exact ⟨q, (of_decide_eq_true ok).2 _ (eq ▸ List.mem_append_right _ List.mem_cons_self) (by simpa [found] using ref), rfl⟩
private theorem match_iff (ok : closed o) (a : Attempt) (n : Path) (c : Receipt) :
    matchesJob m o a n c ↔ (policy m o).supplies a (result (o.scan a)) n c.witness ∧
      AddressedClosure.usable (policy m o).destination.references (policy m o).destination.resolve
        (policy m o).destination.accepted {c.witness.artifact} := by
  rw [usable m o ok]
  have lookup : (result (o.scan a)).discovery.lookup n = .present c.job ↔
      (o.scan a).reports.lookup n = some (.ok c.job) := Discovery.lookup_report_iff _ _ (.ok c.job)
  simp only [matchesJob, decide_eq_true_eq, Policy.supplies, Receipt.witness, lookup]
  simp [policy, result, input, state, Realization.Interpretation.output,
    Realization.Interpretation.resolveChain_nil, interpret, Option.map_eq_some_iff]; tauto
private theorem completed_info (a : Attempt) (h : completed m o a) :
    o.registry.check ∧ closed o ∧ a ∈ attempts m ∧ (o.scan a).attempt = a ∧
    o.history a = some (o.scan a) ∧ names m ⊆ (o.scan a).coverage := by
  simp only [completed, context, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1.1.1, h.1.1.1.2, h.2⟩
/-- Recover the concrete receipt returned by the search for a required name. -/
public def selected (a : Attempt) (ok : eligible m o a) (n : (policy m o).selected.toFinset) : Receipt :=
  (choose m o a n.val).get (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ (List.mem_toFinset.mp n.property))
private theorem found (a : Attempt) (ok : eligible m o a) (n : (names m).toFinset) :
    (selected m o a ok n ∈ o.left.successes ∨ selected m o a ok n ∈ o.right.successes) ∧
      matchesJob m o a n.val (selected m o a ok n) :=
  have h : (o.left.successes ++ o.right.successes).find? (matchesJob m o a n.val) =
      some (selected m o a ok n) := (Option.some_get _).symm
  ⟨List.mem_append.mp (List.mem_of_find?_eq_some h), List.find?_some h⟩
/-- Each selected receipt is justified at the same retained scan and cut.
The result contains the actual successful search witnesses. -/
public theorem accepted (a : Attempt) (ok : eligible m o a) :
    (policy m o).accepts a (result (o.scan a)) (fun n => (selected m o a ok n).witness) := by
  obtain ⟨⟨done, checks⟩, _⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
  obtain ⟨source, nonempty, inventory⟩ := of_decide_eq_true checks
  obtain ⟨valid, joint, _, identity, history, coverage⟩ := completed_info m o a done
  have each (n : (names m).toFinset) := (match_iff m o joint a n.val _).mp (found m o a ok n).2
  have good : ¬ ∃ n d, (result (o.scan a)).discovery.report n = some (.error d) ∧ (policy m o).fatal n d :=
    fun ⟨n, d, err, req⟩ => absurd ((Discovery.lookup_report_iff _ _ (.ok _)).mp
      (each ⟨n, List.mem_toFinset.mpr req⟩).1.1) (by simp [err])
  refine ⟨⟨registry_valid _ valid, congrArg (Option.map result) history, congrArg input source,
      Prod.ext identity rfl, done, nonempty, fun n h => coverage (h.elim id fun ⟨_, r⟩ => r)⟩,
    inventory, ⟨.inl rfl, by simp [View.blocked, View.merge, Policy.batch, good], fun n => ?_⟩, trivial⟩
  exact (found m o a ok n).1.elim (fun l => .inl ⟨⟨_, l, rfl⟩, each n⟩) (fun r => .inr ⟨⟨_, r, rfl⟩, each n⟩)
/-- Search does not miss another admissible family. There is no additional
cross-job constraint in this direct-output profile. -/
public theorem eligible_of_accepts {a : Attempt} {r : Result String String String Path Job Unit}
    {family : (policy m o).selected.toFinset → Constituent Job String String String}
    (yes : (policy m o).accepts a r family) : eligible m o a := by
  obtain ⟨scan, source, done⟩ := Policy.exact_scan yes
  obtain rfl : result (o.scan a) = r := congrArg Prod.snd scan
  obtain ⟨_, joint, _, _, _, _⟩ := completed_info m o a done
  have sourceEq : (o.scan a).source = (expected m a).1 :=
    Prod.ext (congrArg InputObservation.id source)
      (Prod.ext (congrArg InputObservation.effectiveInputs source) (congrArg InputObservation.provenance source))
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨done,
    decide_eq_true ⟨sourceEq, yes.1.2.2.2.2.2.1, yes.2.1⟩⟩, List.all_eq_true.mpr fun n mem => ?_⟩
  obtain ⟨_, _, _, _, receipts, available, _⟩ := ((policy m o).accepts_iff _ _ _).mp yes
  rw [usable_iUnion] at available
  let i : (policy m o).selected.toFinset := ⟨n, List.mem_toFinset.mpr mem⟩
  obtain ⟨batches, supplies⟩ := receipts i
  apply List.find?_isSome.mpr
  rcases batches with ⟨c, h, eq⟩ | ⟨c, h, eq⟩ <;>
    exact ⟨c, by first | exact List.mem_append_left _ h | exact List.mem_append_right _ h,
      (match_iff m o joint a n c).mpr (by rw [eq]; exact ⟨supplies, available i⟩)⟩
/-- The selected artifacts publish under the original history and destination. -/
public theorem publishes (a : Attempt) (ok : eligible m o a) :
    let p := policy m o
    (fun (n : p.selected.toFinset) (_ : ↥({p.output n.val} : Set String)) => (selected m o a ok n).artifact) ∈
      (published p.history a (result (o.scan a)) (↑p.selected.toFinset) p.fatal p.allowed p.root
        p.asDerivation p.chain (fun n => {p.output n}) p.destination p.facts (Policy.recorded (accepted m o a ok))).eligible
        p.selected.toFinset :=
  Policy.publishes (accepted m o a ok)
/-- A returned attempt has a qualifying family at a greatest eligible rank.
Conversely, every tied attempt with such a family appears in the result. -/
public theorem mem_current (a : Attempt) :
    a ∈ current m o ↔ ∃ ok : eligible m o a,
      (policy m o).current a (result (o.scan a)) (fun n => (selected m o a ok n).witness) := by
  simp only [current, List.mem_filter, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨_, ok⟩, best⟩ => ⟨ok, accepted m o a ok, fun b s family yes =>
      best b ⟨(completed_info m o b (Policy.exact_scan yes).2.2).2.2.1, eligible_of_accepts m o yes⟩⟩,
    fun ⟨ok, valid⟩ => ⟨⟨(completed_info m o a (Policy.exact_scan valid.1).2.2).2.2.1, ok⟩,
      fun b ⟨_, checked⟩ => valid.2 b _ _ (accepted m o b checked)⟩⟩
/-- Compare against the ranks of all qualifying families, including
witnesses other than those selected by the executable search. -/
public theorem greatest {a : Attempt} (mem : a ∈ current m o) :
    let p := policy m o
    IsGreatest {rank | ∃ b s family, p.qualifies b s family ∧ (p.expected b).2 = rank} (p.expected a).2 :=
  (((policy m o).current_iff _ _ _).mp ((mem_current m o a).mp mem).choose_spec).2
/-- Emit the ranked attempts with their exact receipts in manifest order. -/
public def validate : List (Attempt × List (Path × Receipt)) :=
  (current m o).attach.map fun a =>
    let ok := ((mem_current m o _).mp a.property).choose
    (a.val, (names m).attach.map fun n => (n.val, selected m o a.val ok ⟨n.val, List.mem_toFinset.mpr n.property⟩))
public theorem validate_attempts : (validate m o).map Prod.fst = current m o := by
  simp [validate, Function.comp_def]; exact (List.attach_map_val (l := current m o) (f := id)).trans (List.map_id _)
/-- Each emitted row carries precisely the family certified by the policy. -/
public theorem mem_validate {a : Attempt} {rows : List (Path × Receipt)} (h : (a, rows) ∈ validate m o) :
    ∃ ok : eligible m o a, (policy m o).current a (result (o.scan a)) (fun n => (selected m o a ok n).witness) ∧
      rows = ((policy m o).selected).attach.map fun n =>
        (n.val, selected m o a ok ⟨n.val, List.mem_toFinset.mpr n.property⟩) := by
  obtain ⟨⟨b, mem⟩, _, h⟩ := List.mem_map.mp h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  obtain ⟨ok, best⟩ := (mem_current m o b).mp mem; exact ⟨ok, best, rfl⟩

namespace Joint
/-! A joint constraint is checked on the entire direct receipt family
before comparing ranks. In this profile each direct witness is fixed by
the report, registration and interpretation, so searching for a second
family cannot change that decision. -/

/-- Constraints supplied by the caller see the candidate and all its
receipts in the independent manifest's selection order. -/
public abbrev Check := Attempt → List (Path × Receipt) → Bool
variable (check : Check)
/-- A direct release assigns a full witness to every required name. -/
public abbrev Family := (policy m o).selected.toFinset → Constituent Job String String String
/-- Render the externally observable fields of a registered family. -/
public def rows (family : Family m o) : List (Path × Receipt) :=
  (names m).attach.map fun n => let c := family ⟨n.val, List.mem_toFinset.mpr n.property⟩; (n.val, ⟨c.key, c.job, c.artifact⟩)
/-- Refine the direct policy only at its joint family check. -/
@[expose] public def constrained : Policy Attempt Path String String String Job Unit Evidence Unit
    String String String String Nat :=
  { policy m o with joint := fun a family => check a (rows m o family) }
/-- The executable receipt family for one individually eligible attempt. -/
public def family (a : Attempt) (ok : eligible m o a) : Family m o := fun n => (selected m o a ok n).witness
private theorem unique_witness {a : Attempt} {r : Evaluation.Result String String String Path Job Unit}
    {n : Path} {c d : Constituent Job String String String}
    (left : (policy m o).supplies a r n c) (right : (policy m o).supplies a r n d) : c = d := by
  obtain ⟨_, j, i, _, _⟩ := c; obtain ⟨_, j', i', _, _⟩ := d
  obtain ⟨job, binding, allowed, terminal, artifact⟩ := left
  obtain ⟨job', binding', allowed', terminal', artifact'⟩ := right
  cases job.symm.trans job'; cases binding.symm.trans binding'
  change i = interpret j at allowed; change i' = interpret j at allowed'
  subst i i'; cases terminal.symm.trans terminal'; cases artifact.symm.trans artifact'; rfl
/-- Every accepted family is exactly the executable choice, including the
interpretations, completion keys and artifacts. Duplicate receipt copies
or a different order across the two batches cannot hide an alternative. -/
public theorem unique {a : Attempt} {r : Evaluation.Result String String String Path Job Unit}
    {chosen : Family m o} (yes : (policy m o).accepts a r chosen) (ok : eligible m o a) :
    r = result (o.scan a) ∧ chosen = family m o a ok := by
  obtain rfl : result (o.scan a) = r := congrArg Prod.snd (Policy.exact_scan yes).1
  exact ⟨rfl, funext fun n => unique_witness m o ((((policy m o).accepts_iff ..).mp yes).2.2.2.2.1 n).2
    ((((policy m o).accepts_iff ..).mp (accepted m o a ok)).2.2.2.2.1 n).2⟩
/-- Keep every complete family passing the joint check, including those
below the greatest rank. An older acceptable revision can still be needed. -/
public def candidates : List (Attempt × List (Path × Receipt)) :=
  (attempts m).filterMap fun a =>
    if ok : eligible m o a then
      let receipts := rows m o (family m o a ok)
      if check a receipts then some (a, receipts) else none
    else none
/-- A candidate appears exactly when some family qualifies with these
receipts. This checks existence over the full policy witness space. -/
public theorem mem_candidates {a : Attempt} {receipts : List (Path × Receipt)} :
    (a, receipts) ∈ candidates m o check ↔
    ∃ r chosen, (constrained m o check).qualifies a r chosen ∧ rows m o chosen = receipts := by
  rw [candidates, List.mem_filterMap]; constructor
  · rintro ⟨b, _, eq⟩
    by_cases ok : eligible m o b <;> simp [ok] at eq
    by_cases pass : check b (rows m o (family m o b ok)) <;> simp [pass] at eq
    obtain ⟨rfl, rfl⟩ := eq; obtain ⟨bound, scan, merged, _⟩ := accepted m o b ok
    exact ⟨_, family m o b ok, ((constrained m o check).accepts_iff ..).mp ⟨bound, scan, merged, pass⟩, rfl⟩
  · rintro ⟨r, chosen, yes, rfl⟩
    obtain ⟨bound, scan, merged, pass⟩ := ((constrained m o check).accepts_iff ..).mpr yes
    have base : (policy m o).accepts a r chosen := ⟨bound, scan, merged, trivial⟩
    have ok := eligible_of_accepts m o base; obtain ⟨_, rfl⟩ := unique m o base ok
    exact ⟨a, (completed_info m o a (Policy.exact_scan base).2.2).2.2.1,
      by simp [ok, show check a (rows m o (family m o a ok)) = true from pass]⟩
/-- Every qualifying result is the scan read under that attempt. -/
public theorem observed {a : Attempt} {r : Evaluation.Result String String String Path Job Unit}
    {chosen} (yes : (constrained m o check).qualifies a r chosen) : r = result (o.scan a) :=
  (congrArg Prod.snd (Policy.exact_scan (((constrained m o check).accepts_iff ..).mpr yes)).1).symm
private def rank (a : Attempt) := (expected m a).2
/-- Return all greatest ties among the jointly acceptable families. -/
public def validate : List (Attempt × List (Path × Receipt)) :=
  let valid := candidates m o check
  valid.filter fun entry => valid.all fun other => decide (rank m other.1 ≤ rank m entry.1)
/-- The complete result of the search is exactly the set of policy-current
families projected to ordered receipts, including every tie. -/
public theorem mem_validate {a : Attempt} {receipts : List (Path × Receipt)} :
    (a, receipts) ∈ validate m o check ↔
    ∃ r chosen, (constrained m o check).current a r chosen ∧ rows m o chosen = receipts := by
  let p := constrained m o check
  simp only [validate, List.mem_filter, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨yes, best⟩ => let ⟨r, chosen, qualified, same⟩ := (mem_candidates m o check).mp yes
      ⟨r, chosen, ⟨(p.accepts_iff ..).mpr qualified, fun b s other accepted =>
        best (b, rows m o other) ((mem_candidates m o check).mpr ⟨s, other, (p.accepts_iff ..).mp accepted, rfl⟩)⟩, same⟩,
    fun ⟨r, chosen, ⟨accepted, best⟩, same⟩ =>
      ⟨(mem_candidates m o check).mpr ⟨r, chosen, (p.accepts_iff ..).mp accepted, same⟩, fun ⟨b, _⟩ mem =>
        let ⟨s, other, qualified, _⟩ := (mem_candidates m o check).mp mem; best b s other ((p.accepts_iff ..).mpr qualified)⟩⟩
/-- Ranking only removes candidates, preserving the complete receipt rows. -/
public theorem validated {entry} (mem : entry ∈ validate m o check) : entry ∈ candidates m o check :=
  List.mem_of_mem_filter mem
/-- Transfer every candidate artifact together to one receiving view. The
provider must establish reference completeness and resolution agreement
on the certificate, including dependencies beyond the selected roots. -/
public theorem received {a : Attempt} {receipts : List (Path × Receipt)} (mem : (a, receipts) ∈ candidates m o check)
    (declared : String → Set String) (resolve : String → Option String) (available : Set String)
    (included : (policy m o).destination.accepted ⊆ available)
    (sameRefs : Set.EqOn declared (policy m o).destination.references (policy m o).destination.accepted)
    (sameResolve : Set.EqOn resolve (policy m o).destination.resolve
      (⋃ x ∈ (policy m o).destination.accepted, (policy m o).destination.references x)) :
    AddressedClosure.usable declared resolve available {artifact | ∃ row ∈ receipts, row.2.artifact = artifact} := by
  obtain ⟨r, chosen, qualified, rfl⟩ := (mem_candidates m o check).mp mem
  rw [show {artifact | ∃ row ∈ rows m o chosen, row.2.artifact = artifact} = ⋃ n, {(chosen n).artifact} from by
    ext artifact; simp only [rows, Set.mem_ofPred_eq, List.mem_map, Set.mem_iUnion, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨n, _, rfl⟩, rfl⟩; exact ⟨⟨n.val, List.mem_toFinset.mpr n.property⟩, rfl⟩
    · rintro ⟨n, rfl⟩; exact ⟨_, ⟨⟨n.val, List.mem_toFinset.mp n.property⟩, List.mem_attach .., rfl⟩, rfl⟩]
  exact AddressedClosure.usable_of_eqOn qualified.2.2.2.2.2.1 included sameRefs sameResolve

end Joint
end Hydra.Release.Validator
