module

public import HydraRegistryLaws.Execution.ReleasePolicy
import Batteries.Data.Except
import HydraFoundation.Distinct
import Std.Data.HashSet.Lemmas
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
  /-- Registry scope required for all receipt batches. -/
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
  deriving DecidableEq, Hashable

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
  deriving DecidableEq, Hashable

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
  /-- Receipt batches searched for matching receipts. -/
  batches : List Batch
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
-- Once origins are distinct, the no-alias condition is exactly distinctness
-- of the full completion keys (not just their request numbers).
private def Registry.check (r : Registry) : Bool :=
  r.rows.allDistinctBy Prod.fst && r.rows.allDistinctBy (·.2.2.2) &&
    r.rows.all fun x => decide (x.2.2.2.request.toNat < r.next)
private theorem Registry.check_iff (r : Registry) : r.check ↔
    (r.rows.map Prod.fst).Nodup ∧ ∀ x ∈ r.rows,
      x.2.2.2.request.toNat < r.next ∧ ∀ y ∈ r.rows, x.2.2.2 = y.2.2.2 → x.1 = y.1 := by
  simp only [Registry.check, Bool.and_eq_true, decide_eq_true_eq, List.allDistinctBy_eq_true_iff_nodup, List.all_eq_true]
  exact ⟨fun ⟨⟨h, k⟩, g⟩ => ⟨h, fun _ x => ⟨g _ x,
      fun _ y e => congrArg Prod.fst (List.inj_on_of_nodup_map k x y e)⟩⟩,
    fun ⟨h, g⟩ => ⟨⟨h, (h.of_map _).map_on fun _ x _ y e => List.inj_on_of_nodup_map h x y ((g _ x).2 _ y e)⟩,
      fun _ x => (g _ x).1⟩⟩
private theorem registry_valid (r : Registry) (ok : r.check) : (state r).Valid := by
  have checked := (r.check_iff.mp ok).2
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
  o.registry.check && closed o && m.candidates.allDistinctBy Prod.fst &&
    decide (o.registry.scope = m.registry ∧ (∀ b ∈ o.batches, b.scope = m.registry) ∧ o.destination.cut = m.destination)
private theorem validInfo (valid : context m o) : o.registry.check ∧ closed o ∧ (attempts m).Nodup := by
  simp only [context, Bool.and_eq_true, List.allDistinctBy_eq_true_iff_nodup] at valid
  exact ⟨valid.1.1.1, valid.1.1.2, valid.1.2⟩
private def uniqueOrdinals (s : Scan) : Bool :=
  decide (s.reports.filterMap fun row => row.2.toOption.map Job.ordinal).Nodup
/-- Each pass shares one context decision; an empty roster need not inspect the registry. -/
private def checkedContext := Thunk.mk fun _ => context m o
private def completed (a : Attempt) (listed : Thunk Bool) : Bool :=
  let s := o.scan a
  uniqueOrdinals s && s.succeeded && listed.get && decide (s.attempt = a ∧
    o.history a = some s ∧ names m ⊆ s.coverage)
private def listed (a : Attempt) := Thunk.mk fun _ => decide (a ∈ attempts m)
public def policy : Policy Attempt Path String String String Job Unit Evidence Unit String String String String Nat where
  selected := names m
  output := output m
  expected a := (input (expected m a).1, (expected m a).2)
  scan a := (((o.scan a).attempt, result (o.scan a)), (o.scan a).reports.map Prod.fst)
  completed := {a | context m o ∧ completed m o a (listed m a)}
  history a := (o.history a).map result
  fatal n _ := n ∈ names m
  registry := state o.registry
  citation _ s _ j := (j.ordinal, (s.id, s.effectiveInputs, s.provenance), j)
  batches := o.batches.map fun b => Receipt.witness '' {c | c ∈ b.successes}
  allowed _ j _ := {interpret j}
  root := Job.derivation
  asDerivation _ := none
  chain _ := []
  destination := ⟨fun p => {q | q ∈ (o.destination.objects.lookup p).getD []}, some, {p | p ∈ artifacts o}⟩
  facts := ∅
  joint _ _ := True
-- Keep the scan and binding at this path, not one lookup per receipt.
-- Scanning needs no binding until a job matches. Indexed search can
-- recover the only possible receipt from the binding before testing it.
private structure Probe where
  report : Thunk (Option (Except Unit Job))
  citation : Thunk (Source × String × Option Binding)
private def probe (binding : Origin → Option Binding) (a : Attempt) (n : Path) : Probe :=
  let scan := Thunk.mk fun _ => o.scan a
  ⟨Thunk.mk fun _ => scan.get.reports.lookup n, Thunk.mk fun _ =>
    let tag := output m n
    (scan.get.source, tag, binding ⟨a, n, tag⟩)⟩
private def matchesJob (test : Probe) (c : Receipt) : Bool :=
  decide (test.report.get = some (.ok c.job) ∧
    test.citation.get.2.2 = some (c.job.ordinal, (test.citation.get.1, c.job), c.key) ∧
    test.citation.get.2.1 = c.job.output ∧ c.job.artifact = c.artifact ∧ c.artifact ∈ artifacts o)
private def search (test : Probe) := o.batches.findSome? fun b => b.successes.find? (matchesJob o test)
/-- Search all batches supplied for this observation. -/
public def choose (a : Attempt) (n : Path) : Option Receipt :=
  search o (probe m o (o.registry.rows.lookup ·) a n)
private def inventory (a : Attempt) (source : Source) : Bool :=
  let s := o.scan a; let seen := s.reports.map Prod.fst
  decide (s.source = source ∧ names m ≠ [] ∧
    seen.length = (names m).length ∧ seen.Nodup ∧ seen ⊆ names m)
private def ready (valid : Bool) (a : Attempt) :=
  valid && completed m o a (listed m a) && inventory m o a (expected m a).1
private def eligibleAt (valid : Bool) (a : Attempt) : Bool :=
  ready m o valid a && (names m).all fun n => (choose m o a n).isSome
/-- Reject incomplete, duplicate or foreign inventories before ranking. -/
public def eligible (a : Attempt) : Bool := eligibleAt m o (context m o) a

private def rank (a : Attempt) := (expected m a).2
/-- Compute the upper bound once. Filter the original list, not a set of ranks. -/
private def greatest {α : Type} (f : α → Nat) (xs : List α) : List α :=
  match xs with
  | [] => []
  | x :: tail =>
    let top := tail.foldl (fun high y => max high (f y)) (f x)
    xs.filter fun y => decide (top ≤ f y)
private theorem mem_greatest {α : Type} {f : α → Nat} {xs : List α} {x : α} :
    x ∈ greatest f xs ↔ x ∈ xs ∧ ∀ y ∈ xs, f y ≤ f x := by
  cases xs with
  | nil => simp [greatest]
  | cons y ys =>
    rw [greatest, List.mem_filter, decide_eq_true_eq, ← List.foldl_map]
    exact and_congr_right fun _ => (List.max_le_iff (l := (y :: ys).map f) (by simp)).trans List.forall_mem_map
/-- Return every tie at the highest eligible rank. -/
public def current : List Attempt :=
  let valid := checkedContext m o
  greatest (rank m) ((attempts m).filter (eligibleAt m o valid.get ·))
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
    matchesJob o (probe m o (o.registry.rows.lookup ·) a n) c ↔ (policy m o).supplies a (result (o.scan a)) n c.witness ∧
      AddressedClosure.usable (policy m o).destination.references (policy m o).destination.resolve
        (policy m o).destination.accepted {c.witness.artifact} := by
  rw [usable m o ok]
  have lookup : (result (o.scan a)).discovery.lookup n = .present c.job ↔
      (o.scan a).reports.lookup n = some (.ok c.job) := Discovery.lookup_report_iff _ _ (.ok c.job)
  unfold matchesJob probe Thunk.get
  rw [decide_eq_true_eq]
  simp only [Policy.supplies, Receipt.witness, lookup]
  simp [policy, result, input, state, Realization.Interpretation.output,
    Realization.Interpretation.resolveChain_nil, interpret, Option.map_eq_some_iff]; tauto
/-- Recover the concrete receipt returned by the search for a required name. -/
public def selected (a : Attempt) (ok : eligible m o a) (n : (policy m o).selected.toFinset) : Receipt :=
  (choose m o a n.val).get (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ (List.mem_toFinset.mp n.property))
private theorem found (a : Attempt) (ok : eligible m o a) (n : (names m).toFinset) :
    (∃ b ∈ o.batches, selected m o a ok n ∈ b.successes) ∧
      matchesJob o (probe m o (o.registry.rows.lookup ·) a n.val) (selected m o a ok n) :=
  have h : choose m o a n.val = some (selected m o a ok n) := (Option.some_get _).symm
  let ⟨b, hb, hit⟩ := List.exists_of_findSome?_eq_some h
  ⟨⟨b, hb, List.mem_of_find?_eq_some hit⟩, List.find?_some hit⟩
/-- Each selected receipt is justified at the same retained scan and cut.
The result contains the actual successful search witnesses. -/
public theorem accepted (a : Attempt) (ok : eligible m o a) :
    (policy m o).accepts a (result (o.scan a)) (fun n => (selected m o a ok n).witness) := by
  have info := (Bool.and_eq_true_iff.mp ok).1
  simp only [ready, inventory, Bool.and_eq_true, decide_eq_true_eq] at info
  obtain ⟨⟨valid, done⟩, source, nonempty, inventory⟩ := info
  obtain ⟨registry, closed, _⟩ := validInfo m o valid
  obtain ⟨identity, history, coverage⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp done).2
  have each (n : (names m).toFinset) := (match_iff m o closed a n.val _).mp (found m o a ok n).2
  have good : ¬ ∃ n d, (result (o.scan a)).discovery.report n = some (.error d) ∧ (policy m o).fatal n d :=
    fun ⟨n, d, err, req⟩ => absurd ((Discovery.lookup_report_iff _ _ (.ok _)).mp
      (each ⟨n, List.mem_toFinset.mpr req⟩).1.1) (by simp [err])
  refine ⟨⟨registry_valid _ registry, congrArg (Option.map result) history, congrArg input source,
      Prod.ext identity rfl, ⟨valid, done⟩, nonempty, fun n h => coverage (h.elim id fun ⟨_, r⟩ => r)⟩,
    inventory, ?_, trivial⟩
  rw [Policy.mergedBatches_eq]
  refine ⟨rfl, by simp [View.blocked, Policy.batch, good], fun n => ?_⟩
  obtain ⟨b, hb, hmem⟩ := (found m o a ok n).1
  exact ⟨⟨_, List.mem_map_of_mem hb, ⟨_, hmem, rfl⟩⟩, each n⟩
/-- Search does not miss another admissible family. There is no additional
cross-job constraint in this direct-output profile. -/
private theorem eligible_of_accepts {a : Attempt} {r : Result String String String Path Job Unit}
    {family : (policy m o).selected.toFinset → Constituent Job String String String}
    (yes : (policy m o).accepts a r family) : eligible m o a := by
  obtain ⟨scan, source, valid, done⟩ := Policy.exact_scan yes
  obtain rfl : result (o.scan a) = r := congrArg Prod.snd scan
  have joint := (validInfo m o valid).2.1
  have sourceEq : (o.scan a).source = (expected m a).1 :=
    Prod.ext (congrArg InputObservation.id source)
      (Prod.ext (congrArg InputObservation.effectiveInputs source) (congrArg InputObservation.provenance source))
  simp only [eligible, eligibleAt, ready, inventory, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨valid, done⟩, sourceEq, yes.1.2.2.2.2.2.1, yes.2.1⟩, fun n mem => ?_⟩
  rw [Policy.accepts, Policy.mergedBatches_eq] at yes
  let i : (policy m o).selected.toFinset := ⟨n, List.mem_toFinset.mpr mem⟩
  obtain ⟨⟨s, hs, hmem⟩, matched⟩ := yes.2.2.1.2.2 i
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs
  obtain ⟨c, hc, eq⟩ := hmem
  exact List.findSome?_isSome_iff.mpr ⟨b, hb, List.find?_isSome.mpr ⟨c, hc,
    (match_iff m o joint a n c).mpr (eq ▸ matched)⟩⟩
/-- The selected artifacts publish under the original history and destination. -/
public theorem publishes (a : Attempt) (ok : eligible m o a) :
    let p := policy m o
    (fun (n : p.selected.toFinset) (_ : ↥({p.output n.val} : Set String)) => (selected m o a ok n).artifact) ∈
      (published p.history a (result (o.scan a)) (↑p.selected.toFinset) p.fatal p.allowed p.root
        p.asDerivation p.chain (fun n => {p.output n}) p.destination p.facts (Policy.recorded (accepted m o a ok))).eligible
        p.selected.toFinset :=
  Policy.publishes (accepted m o a ok)
private theorem listed_of_completed (a : Attempt) (ok : completed m o a (listed m a)) : a ∈ attempts m :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
/-- A returned attempt has a qualifying family at a greatest eligible rank.
Conversely, every tied attempt with such a family appears in the result. -/
private theorem mem_current (a : Attempt) :
    a ∈ current m o ↔ ∃ ok : eligible m o a,
      (policy m o).current a (result (o.scan a)) (fun n => (selected m o a ok n).witness) := by
  simp only [current, mem_greatest, List.mem_filter]
  exact ⟨fun ⟨⟨_, ok⟩, best⟩ => ⟨ok, accepted m o a ok, fun b s family yes =>
      best b ⟨listed_of_completed m o b (Policy.exact_scan yes).2.2.2, eligible_of_accepts m o yes⟩⟩,
    fun ⟨ok, valid⟩ => ⟨⟨listed_of_completed m o a (Policy.exact_scan valid.1).2.2.2, ok⟩,
      fun b ⟨_, checked⟩ => valid.2 b _ _ (accepted m o b checked)⟩⟩
/-- Emit the ranked attempts with their exact receipts in manifest order. -/
public def validate : List (Attempt × List (Path × Receipt)) :=
  (current m o).attach.map fun a =>
    let ok := ((mem_current m o _).mp a.property).choose
    (a.val, (names m).attach.map fun n => (n.val, selected m o a.val ok ⟨n.val, List.mem_toFinset.mpr n.property⟩))
/-- Each emitted row carries precisely the family certified by the policy. -/
public theorem mem_validate {a : Attempt} {rows : List (Path × Receipt)} (h : (a, rows) ∈ validate m o) :
    ∃ ok : eligible m o a, (policy m o).current a (result (o.scan a)) (fun n => (selected m o a ok n).witness) ∧
      rows = ((policy m o).selected).attach.map fun n =>
        (n.val, selected m o a ok ⟨n.val, List.mem_toFinset.mpr n.property⟩) := by
  obtain ⟨⟨b, mem⟩, _, h⟩ := List.mem_map.mp h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  obtain ⟨ok, best⟩ := (mem_current m o b).mp mem; exact ⟨ok, best, rfl⟩

private theorem lookup_member {α β : Type} [BEq α] [LawfulBEq α] {xs : List (α × β)}
    {key : α} {value : β} (unique : (xs.map Prod.fst).Nodup) (member : (key, value) ∈ xs) :
    xs.lookup key = some value := by
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp member
  rw [List.map_append, List.map_cons, List.nodup_append] at unique
  exact List.lookup_eq_some_iff.mpr ⟨l, r, rfl, fun p h => bne_iff_ne.mpr
    (unique.2.2 _ (List.mem_map_of_mem h) _ List.mem_cons_self).symm⟩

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
  cases c; cases d
  simp only [Policy.supplies, policy, Set.mem_singleton_iff] at left right
  grind only
/-- Every accepted family is exactly the executable choice, including the
interpretations, completion keys and artifacts. Duplicate receipt copies
or a different order across batches cannot hide an alternative. -/
public theorem unique {a : Attempt} {r : Evaluation.Result String String String Path Job Unit}
    {chosen : Family m o} (yes : (policy m o).accepts a r chosen) (ok : eligible m o a) :
    r = result (o.scan a) ∧ chosen = family m o a ok := by
  obtain rfl : result (o.scan a) = r := congrArg Prod.snd (Policy.exact_scan yes).1
  exact ⟨rfl, funext fun n => unique_witness m o ((((policy m o).accepts_iff ..).mp yes).2.2.2.2.1 n).2
    ((((policy m o).accepts_iff ..).mp (accepted m o a ok)).2.2.2.2.1 n).2⟩
-- Share one first-match table for a pass. With no queries the thunk
-- builds nothing, including when no candidates survive to ranking.
private def withTable {α β γ : Type} [BEq α] [Hashable α]
    (rows : List (α × β)) (use : (α → Option β) → γ) : γ :=
  let index := Thunk.mk fun _ => rows.toArray.firstByKey Prod.fst
  use fun key => index.get[key]?.map Prod.snd
private theorem withTable_eq {α β γ : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (rows : List (α × β)) (use : (α → Option β) → γ) :
    withTable rows use = use (rows.lookup ·) := by
  apply congrArg use; funext k
  simp only [Thunk.get, Array.getElem?_firstByKey, List.find?_toArray]
  rw [List.lookup_eq_findSome?, List.find?_eq_findSome?_guard, List.map_findSome?]
  apply congrArg (List.findSome? · rows); funext row
  simp only [Function.comp_apply, Option.guard, BEq.comm (a := k)]; split <;> rfl
-- A report and its binding admit at most one *complete* receipt, not
-- merely one key. Duplicate deliveries and misleading copies can share
-- a key; testing support for the full witness preserves the first hit.
private def sought (test : Probe) : Option Receipt :=
  test.citation.get.2.2.map fun (_, (_, job), key) => ⟨key, job, job.artifact⟩
private theorem sought_eq (test : Probe) (c : Receipt) (hit : matchesJob o test c) :
    sought test = some c := by
  obtain ⟨_, bound, _, artifact, _⟩ := of_decide_eq_true hit
  simp only [sought, bound, Option.map_some, artifact]

private def support (bs : List Batch) :=
  bs.foldl (fun (s : Std.HashSet Receipt) b => s.insertMany b.successes) ∅
private theorem support_eq (bs : List Batch) : support bs = Std.HashSet.ofList (bs.flatMap Batch.successes) := by
  rw [support, Std.HashSet.ofList_eq_insertMany_empty]
  generalize (∅ : Std.HashSet Receipt) = init
  induction bs generalizing init with
  | nil => simp
  | cons b bs ih => rw [List.foldl_cons, ih, List.flatMap_cons, Std.HashSet.insertMany_append]

-- Use the stored receipt itself. The bound value is only a search key.
private def indexed (all : Thunk (Std.HashSet Receipt)) (test : Probe) :=
  ((sought test).filter (matchesJob o test)).bind fun c => all.get.get? c
private theorem indexed_eq : indexed o (Thunk.mk fun _ => support o.batches) = search o := by
  funext test
  rw [search, ← List.find?_flatMap]
  apply Option.eq_of_eq_some; intro c
  simp only [indexed, Option.bind_eq_some_iff, Option.filter_eq_some_iff, Thunk.get,
    Std.HashSet.get?_eq_some_iff, Std.HashSet.get_eq, support_eq, Std.HashSet.mem_ofList, List.contains_iff_mem]
  constructor
  · rintro ⟨d, ⟨wanted, hit⟩, inside, rfl⟩
    generalize h : List.find? (matchesJob o test) (o.batches.flatMap Batch.successes) = found
    cases found with
    | none => exact (List.find?_eq_none.mp h _ inside hit).elim
    | some _ => exact (sought_eq o test _ (List.find?_some h)).symm.trans wanted
  · intro found
    have hit := List.find?_some found
    exact ⟨c, ⟨sought_eq o test c hit, hit⟩, List.mem_of_find?_eq_some found, rfl⟩

-- Choose the search from the eligible scans, not the original roster:
-- many failed scans can leave just one early hit in a long receipt batch.
private def withReceipts {α : Type} (work : List Attempt) (use : (Probe → Option Receipt) → α) : α :=
  if o.batches.isEmpty || (work[8]?.isNone && m.selection[8]?.isNone) then use (search o)
  else use (indexed o (Thunk.mk fun _ => support o.batches))
private theorem withReceipts_eq {α : Type} (work : List Attempt) (use : (Probe → Option Receipt) → α) :
    withReceipts m o work use = use (search o) := by
  unfold withReceipts; rw [indexed_eq]; simp
private def collect (select : Path → Option Receipt) (ready : Bool) : Option (List (Path × Receipt)) :=
  if ready then (names m).mapM fun n => (select n).map (n, ·) else none
private theorem collect_eq (a : Attempt) (ok : eligible m o a) :
    collect m (choose m o a) (ready m o (context m o) a) = some (rows m o (family m o a ok)) := by
  rw [collect, ite_eq_left (Bool.and_eq_true_iff.mp ok).1,
    rows, List.mapM_eq_some_iff_forall₂]
  conv => lhs; rw [← List.attach_map_subtype_val (names m)]
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  exact fun n _ => congrArg (Option.map (n.val, ·)) (Option.some_get _).symm
-- Consume the source at the roster position itself. Context rules out
-- a second binding for that attempt before any search or joint check.
private def candidatesAt (valid : Thunk Bool) :=
  let work := m.candidates.filterMap fun (a, source, _) =>
    if valid.get && completed m o a (Thunk.pure true) && inventory m o a source then some a else none
  withTable o.registry.rows fun binding => withReceipts m o work fun find =>
    work.filterMap fun a =>
      let select := fun n => find (probe m o binding a n)
      ((collect m select true).map (a, ·)).filter (Function.uncurry check)
/-- Keep every complete family passing the joint check, including those
below the greatest rank. An older acceptable revision can still be needed. -/
public def candidates : List (Attempt × List (Path × Receipt)) :=
  candidatesAt m o check (checkedContext m o)
-- Equality of whole lists: no uniqueness premise on callers, no reordering.
private theorem candidates_eq : candidates m o check = (attempts m).filterMap fun a =>
    ((collect m (choose m o a) (ready m o (context m o) a)).map (a, ·)).filter (Function.uncurry check) := by
  simp only [candidates, candidatesAt, withTable_eq, withReceipts_eq, List.filterMap_filterMap,
    attempts, List.filterMap_map]
  refine List.filterMap_congr rfl fun ⟨a, source, rank⟩ h => ?_
  have mem : listed m a = Thunk.pure true := Thunk.ext (decide_eq_true (List.mem_map_of_mem h))
  by_cases ok : context m o
  · have unique := (validInfo m o ok).2.2
    simp only [Function.comp_apply, ready, expected, lookup_member unique h, Option.getD_some, mem,
      checkedContext, Thunk.get, ok, Bool.true_and]
    cases completed m o a (Thunk.pure true) && inventory m o a source <;> rfl
  · simp [checkedContext, Thunk.get, ok, ready, collect]
/-- A candidate appears exactly when some family qualifies with these
receipts. This checks existence over the full policy witness space. -/
public theorem mem_candidates {a : Attempt} {receipts : List (Path × Receipt)} :
    (a, receipts) ∈ candidates m o check ↔
    ∃ r chosen, (constrained m o check).qualifies a r chosen ∧ rows m o chosen = receipts := by
  simp only [candidates_eq, List.mem_filterMap, Option.filter_eq_some_iff, Option.map_eq_some_iff,
    Prod.mk.injEq, exists_eq_right_right, ← Policy.accepts_iff]
  constructor
  · rintro ⟨a, _, ⟨got, rfl⟩, pass⟩
    have ok : eligible m o a := by
      rw [collect, Option.ite_none_right_eq_some] at got
      refine Bool.and_eq_true_iff.mpr ⟨got.1, ?_⟩
      simpa only [List.isSome_mapM, Option.isSome_map, List.all_eq_true] using Option.isSome_of_eq_some got.2
    obtain rfl := Option.some.inj ((collect_eq m o a ok).symm.trans got)
    obtain ⟨bound, scan, merged, _⟩ := accepted m o a ok
    exact ⟨_, family m o a ok, ⟨bound, scan, merged, pass⟩, rfl⟩
  · rintro ⟨r, chosen, ⟨bound, scan, merged, pass⟩, rfl⟩
    have base : (policy m o).accepts a r chosen := ⟨bound, scan, merged, trivial⟩
    have ok := eligible_of_accepts m o base; obtain ⟨_, rfl⟩ := unique m o base ok
    exact ⟨a, listed_of_completed m o a (Policy.exact_scan base).2.2.2, ⟨collect_eq m o a ok, rfl⟩, pass⟩
/-- Every qualifying result is the scan read under that attempt. -/
public theorem observed {a : Attempt} {r : Evaluation.Result String String String Path Job Unit}
    {chosen} (yes : (constrained m o check).qualifies a r chosen) : r = result (o.scan a) :=
  (congrArg Prod.snd (Policy.exact_scan (((constrained m o check).accepts_iff ..).mpr yes)).1).symm
private def winners (xs : List (Attempt × List (Path × Receipt))) :=
  withTable m.candidates fun source => greatest (fun x => ((source x.1).getD (("", "", ""), 0)).2) xs
private theorem winners_eq : winners m = greatest (rank m ·.1) := by
  funext xs; rw [winners, withTable_eq]; rfl
/-- Return all greatest ties among the jointly acceptable families. -/
public def validate : List (Attempt × List (Path × Receipt)) :=
  winners m (candidates m o check)
private theorem validate_eq : validate m o check = greatest (rank m ·.1) (candidates m o check) := by
  rw [validate, winners_eq]
/-- The complete result of the search is exactly the set of policy-current
families projected to ordered receipts, including every tie. -/
public theorem mem_validate {a : Attempt} {receipts : List (Path × Receipt)} :
    (a, receipts) ∈ validate m o check ↔
    ∃ r chosen, (constrained m o check).current a r chosen ∧ rows m o chosen = receipts := by
  rw [validate_eq, mem_greatest, Prod.forall]
  simp only [mem_candidates, forall_exists_index, and_imp, ← Policy.accepts_iff]
  exact ⟨fun ⟨⟨r, f, yes, same⟩, best⟩ => ⟨r, f, ⟨yes, fun b s g ok => best b _ s g ok rfl⟩, same⟩,
    fun ⟨r, f, ⟨yes, best⟩, same⟩ => ⟨⟨r, f, yes, same⟩, fun b _ s g ok _ => best b s g ok⟩⟩
/-- Ranking only removes candidates, preserving the complete receipt rows. -/
public theorem validated {entry} (mem : entry ∈ validate m o check) : entry ∈ candidates m o check := by
  rw [validate_eq] at mem; exact (mem_greatest.mp mem).1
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
