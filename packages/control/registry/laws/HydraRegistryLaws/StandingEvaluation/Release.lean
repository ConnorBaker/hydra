module

public import HydraRegistryLaws.StandingEvaluation
public import HydraRegistryLaws.Protocol.JobsetRegistration.AllocationHistory
public import HydraFoundationProof.WP
public import HydraRegistryLaws.Execution.ReleaseValidator.Joint
import all HydraRegistryLaws.StandingEvaluation
import all HydraAuthorityLaws.Execution.Release
import all HydraRegistryLaws.Execution.ReleasePolicy
import all HydraRegistryLaws.Execution.ReleaseValidator
import all HydraRegistryLaws.Execution.ReleaseValidator.Joint

/-! Projection into an accepted standing scope. A preferred release for
display and evidence discharging exact revisions are separate observations. -/

namespace Hydra.Controller.StandingEvaluation.Release

open Hydra.Release.Validator
open Hydra.WP Std.WP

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
  rw [snapshot, List.mem_map]; constructor
  · rintro ⟨⟨a, rows⟩, mem, rfl⟩; obtain ⟨r, chosen, yes, _⟩ := (Joint.mem_candidates m o check).mp mem
    obtain rfl := Joint.observed m o check yes; exact ⟨_, ⟨a, chosen, yes⟩, rfl⟩
  · rintro ⟨r, ⟨a, chosen, yes⟩, rfl⟩; obtain rfl := Joint.observed m o check yes
    exact ⟨(a, Joint.rows m o chosen), (Joint.mem_candidates m o check).mpr ⟨_, chosen, yes, rfl⟩, rfl⟩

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
  | some s => simp [citations, Cited, h, guard]; split <;> simp_all [List.all_eq_true]

/-- A negative answer requires a bound, full-length projection and a specific citation that fails there. -/
public theorem negative_iff (a : Attempt) (receipts : List (Path × Receipt)) :
    citations o cut read a receipts = some false ↔
    ∃ s, read a = some s ∧ s.cut = cut ∧ s.attempt = a ∧
      s.source = (o.scan a).source ∧ s.count = s.reports.length ∧
      ∃ row ∈ receipts, s.reports[row.2.job.ordinal]? ≠
        some (some (row.1, row.2.job.derivation, row.2.job.output, row.2.artifact)) := by
  cases h : read a with
  | none => simp [citations, h]
  | some s => simp [citations, h, guard]; split <;> simp_all [List.all_eq_false]

/-- Unavailable evidence is independent of the receipts. -/
public theorem unavailable_iff (a : Attempt) (receipts : List (Path × Receipt)) :
    citations o cut read a receipts = none ↔
    ¬ ∃ s, read a = some s ∧ s.cut = cut ∧ s.attempt = a ∧
      s.source = (o.scan a).source ∧ s.count = s.reports.length := by
  cases h : read a <;> simp [citations, *, guard]

/-- Check journal evidence together with the existing family constraint before ranking. -/
public def confirmed : Joint.Check := fun a receipts =>
  check a receipts && citations o cut read a receipts == some true

/-- The extra guard neither substitutes a different family nor changes ordinary requirements. -/
public theorem qualifies_iff (a : Attempt) (r) (chosen : Joint.Family m o) :
    (Joint.constrained m o (confirmed o check cut read)).qualifies a r chosen ↔
    (Joint.constrained m o check).qualifies a r chosen ∧ Cited o cut read a (Joint.rows m o chosen) := by
  rw [← citations_iff]
  simp only [Joint.constrained, Hydra.Release.Policy.qualifies, confirmed, Bool.and_eq_true, beq_iff_eq]; tauto

/-- Compare ranks only among the original qualifying families whose selected receipts are cited. -/
public theorem mem_validate_iff (a : Attempt) (receipts : List (Path × Receipt)) :
    (a, receipts) ∈ Joint.validate m o (confirmed o check cut read) ↔
    ∃ r chosen, (Joint.constrained m o check).qualifies a r chosen ∧
      Joint.rows m o chosen = receipts ∧ Cited o cut read a receipts ∧
      ∀ b s family, (Joint.constrained m o check).qualifies b s family →
        Cited o cut read b (Joint.rows m o family) →
        ((policy m o).expected b).2 ≤ ((policy m o).expected a).2 := by
  rw [Joint.mem_validate]; let p := Joint.constrained m o (confirmed o check cut read); constructor
  · rintro ⟨r, chosen, ⟨yes, best⟩, rfl⟩; obtain ⟨yes, cited⟩ := (qualifies_iff ..).mp ((p.accepts_iff ..).mp yes)
    exact ⟨r, chosen, yes, rfl, cited, fun b s fam ok seen => best b s fam ((p.accepts_iff ..).mpr ((qualifies_iff ..).mpr ⟨ok, seen⟩))⟩
  · rintro ⟨r, chosen, yes, rfl, cited, best⟩
    refine ⟨r, chosen, ⟨(p.accepts_iff ..).mpr ((qualifies_iff ..).mpr ⟨yes, cited⟩), fun b s fam acc => ?_⟩, rfl⟩
    obtain ⟨ok, seen⟩ := (qualifies_iff ..).mp ((p.accepts_iff ..).mp acc); exact best b s fam ok seen

/-- Characterize standing demand against the original release semantics and independent journal. -/
public theorem outstanding_iff (accepted : List Request) (permits : Request → String × String → Bool) (q : Request) :
    q ∈ (snapshot m o (confirmed o check cut read) accepted).outstanding permits ↔
    q ∈ accepted ∧ ¬ ∃ a r chosen, (Joint.constrained m o check).qualifies a r chosen ∧
      Cited o cut read a (Joint.rows m o chosen) ∧ permits q (r.source.id, r.source.effectiveInputs) = true := by
  have eq := Set.ext_iff.mp (outstanding m o (confirmed o check cut read) accepted permits) q
  simp only [Set.mem_ofPred_eq, StandingDemand.outstanding, StandingDemand.discharged, Set.mem_sdiff, results] at eq
  rw [eq]
  exact and_congr_right fun _ => not_congr
    ⟨fun ⟨r, ⟨a, chosen, y⟩, p⟩ => let ⟨y, c⟩ := (qualifies_iff ..).mp y; ⟨a, r, chosen, y, c, p⟩,
     fun ⟨a, r, chosen, y, c, p⟩ => ⟨r, ⟨a, chosen, (qualifies_iff ..).mpr ⟨y, c⟩⟩, p⟩⟩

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

/-- One provider's contribution to a bounded release replay. The revision
identifies the protected observation, including the registry generation. -/
public structure Contribution where
  /-- Authority and immutable revision claimed by this provider. -/
  revision : String × Nat
  /-- Successful receipts in the declared registry scope. -/
  batch : Batch

/-- Proposed reassembly of a versioned direct release. Independent reads
supply the manifest, registry, scans, history and accepted receipts. -/
public structure Assembly where
  /-- Proposed selection and candidate table, possibly in another order. -/
  manifest : Manifest
  /-- Producer journal authority and epoch. -/
  journal : String × Nat
  /-- First delivery. -/
  left : Contribution
  /-- Second delivery. -/
  right : Contribution
  /-- Complete receiving certificate at one observation. -/
  receiver : Destination

namespace Assembly

variable (revision : String × Nat) (input : Assembly)

private def contains (xs : List Receipt) (r : Receipt) : Prop :=
  ∃ x ∈ xs, x.key = r.key ∧ x.job = r.job ∧ x.artifact = r.artifact

private theorem contains_iff (xs : List Receipt) (r : Receipt) :
    contains xs r ↔ r ∈ xs := by
  constructor
  · rintro ⟨⟨k, j, a⟩, mem, rfl, rfl, rfl⟩
    exact mem
  · exact fun h => ⟨r, h, rfl, rfl, rfl⟩

/-- All delivered receipts, independently of retries or batch boundaries. -/
public def receipts := input.left.batch.successes ++ input.right.batch.successes

/-- Even an empty result needs the right scopes, valid registry,
closed receiving certificate and complete scan history for every candidate. -/
public def coherent : Bool :=
  Hydra.Release.Validator.context m o && decide ((names m).Nodup ∧ names m ≠ []) &&
    m.candidates.all fun row =>
      let s := o.scan row.1
      decide (s.attempt = row.1 ∧ s.source = row.2.1 ∧ o.history row.1 = some s ∧
        names m ⊆ s.coverage)

/-- Compare the entire independently admitted roster, not just the row
being displayed. Require a definite citation answer for every otherwise
qualifying family. Absence of a higher journal cannot promote a lower row. -/
public def Agrees : Prop :=
  input.left.revision = revision ∧ input.right.revision = revision ∧
  input.manifest.selection.Perm m.selection ∧ input.manifest.candidates.Perm m.candidates ∧
  input.manifest.registry = m.registry ∧ input.left.batch.scope = m.registry ∧
  input.right.batch.scope = m.registry ∧ input.journal = cut ∧
  input.manifest.destination = m.destination ∧ input.receiver.cut = m.destination ∧
  o.destination.cut = m.destination ∧ input.receiver.objects.Perm o.destination.objects ∧
  (∀ r ∈ input.receipts, contains (o.left.successes ++ o.right.successes) r) ∧
  (∀ r ∈ o.left.successes ++ o.right.successes, contains input.receipts r) ∧
  coherent m o = true ∧
  ∀ row ∈ Joint.candidates m o check, (citations o cut read row.1 row.2).isSome

private instance : Decidable (Agrees m o check cut read revision input) := by
  unfold Agrees contains
  infer_instance

/-- Rank in the protected manifest order. A failed reconstruction is
unavailable, distinct from a complete observation with no winners. -/
public def validate : Option (List (Attempt × List (Path × Receipt))) :=
  if Agrees m o check cut read revision input then
    some (Joint.validate m o (confirmed o check cut read))
  else none

variable {m o check cut read revision input} {entries : List (Attempt × List (Path × Receipt))}

/-- Every otherwise qualifying family has a positive or negative journal
answer at the designated producer cut before rank comparison. -/
public theorem observed (ok : validate m o check cut read revision input = some entries) :
    Agrees m o check cut read revision input ∧
    entries = Joint.validate m o (confirmed o check cut read) := by
  unfold validate at ok
  split at ok
  · exact ⟨by assumption, (Option.some.inj ok).symm⟩
  · contradiction

/-- Preserve the complete constituent witnesses when interpreting both
deliveries under the standing policy. -/
public def delivery (assembly : Assembly) :
    Hydra.Release.Policy.Delivery (String × Nat) (Hydra.Release.Constituent Job String String String) :=
  ⟨assembly.left.revision, Receipt.witness '' {r | r ∈ assembly.left.batch.successes},
    assembly.right.revision, Receipt.witness '' {r | r ∈ assembly.right.batch.successes}⟩

/-- The executable check implies common support and exact family
equivalence under the versioned policy, before comparing ranks. -/
public theorem complete (ok : validate m o check cut read revision input = some entries) :
    let p := Joint.constrained m o (confirmed o check cut read)
    p.Compatible input.delivery revision ∧
      ∀ a r family, (p.delivered input.delivery).accepts a r family ↔ p.accepts a r family := by
  intro p
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, issued, all, _⟩, _⟩ := observed ok
  have same : input.delivery.left ∪ input.delivery.right = p.left ∪ p.right := by
    change Receipt.witness '' {r | r ∈ input.left.batch.successes} ∪
      Receipt.witness '' {r | r ∈ input.right.batch.successes} =
      Receipt.witness '' {r | r ∈ o.left.successes} ∪ Receipt.witness '' {r | r ∈ o.right.successes}
    rw [← Set.image_union, ← Set.image_union]; congr 1; ext r
    simp only [Set.mem_union, Set.mem_ofPred_eq, ← List.mem_append]
    exact ⟨fun mem => (contains_iff ..).mp (issued r mem), fun mem => (contains_iff ..).mp (all r mem)⟩
  have support : p.Compatible input.delivery revision := by
    refine ⟨(observed ok).1.1, (observed ok).1.2.1, fun a r _ => ?_⟩
    apply (Hydra.Release.View.merge_supportedBy_iff ..).mp
    simp only [Hydra.Release.View.SupportedBy, Hydra.Release.View.merge, Hydra.Release.Policy.batch,
      Set.union_self, Set.subset_def, Set.mem_union, Set.mem_ofPred_eq]
    have eq := Set.ext_iff.mp same; simp only [Set.mem_union] at eq; grind
  refine ⟨support, support.complete_iff.mpr fun a r family yes n => ?_⟩
  rw [same]; exact ((((p.accepts_iff ..).mp yes).2.2.2.2.1 n).1)

/-- Membership uses the same receipts, journal and joint constraint,
including every tied family at the greatest qualifying rank. -/
public theorem winners (ok : validate m o check cut read revision input = some entries)
    (a : Attempt) (rows : List (Path × Receipt)) :
    (a, rows) ∈ entries ↔
    ∃ r chosen, (Joint.constrained m o check).qualifies a r chosen ∧
      Joint.rows m o chosen = rows ∧ Cited o cut read a rows ∧
      ∀ b s family, (Joint.constrained m o check).qualifies b s family →
        Cited o cut read b (Joint.rows m o family) →
        ((policy m o).expected b).2 ≤ ((policy m o).expected a).2 := by
  rw [(observed ok).2]
  exact mem_validate_iff ..

/-- Recover every displayed receipt in the actual deliveries. With
independent receiver agreement, the entire family is usable together. -/
public theorem received (ok : validate m o check cut read revision input = some entries)
    {a : Attempt} {rows : List (Path × Receipt)} (winner : (a, rows) ∈ entries)
    (declared : String → Set String) (resolve : String → Option String) (available : Set String)
    (included : (policy m o).destination.accepted ⊆ available)
    (sameRefs : Set.EqOn declared (policy m o).destination.references
      (policy m o).destination.accepted)
    (sameResolve : Set.EqOn resolve (policy m o).destination.resolve
      (⋃ x ∈ (policy m o).destination.accepted, (policy m o).destination.references x)) :
    input.left.revision = revision ∧ input.right.revision = revision ∧
    input.receiver.cut = m.destination ∧ Cited o cut read a rows ∧
    (∀ row ∈ rows, row.2 ∈ input.receipts) ∧
    AddressedClosure.usable declared resolve available
      {artifact | ∃ row ∈ rows, row.2.artifact = artifact} := by
  obtain ⟨⟨left, right, _, _, _, _, _, _, _, dest, _, _, _, all, _⟩, same⟩ := observed ok
  obtain ⟨_, family, yes, order, cited, _⟩ := (winners ok a rows).mp winner
  refine ⟨left, right, dest, cited, ?_, Joint.received m o (confirmed o check cut read)
    (Joint.validated m o _ (same ▸ winner)) declared resolve available included sameRefs sameResolve⟩
  rw [← order]; intro row mem; obtain ⟨name, _, rfl⟩ := List.mem_map.mp mem
  let n : (policy m o).selected.toFinset := ⟨name.val, List.mem_toFinset.mpr name.property⟩
  have delivered := (yes.2.2.2.2.1 n).1
  change family n ∈ Receipt.witness '' {r | r ∈ o.left.successes} ∪
    Receipt.witness '' {r | r ∈ o.right.successes} at delivered
  have found : ∃ r ∈ o.left.successes ++ o.right.successes, r.witness = family n := by
    rcases delivered with ⟨r, mem, eq⟩ | ⟨r, mem, eq⟩ <;>
      exact ⟨r, by first | exact List.mem_append_left _ mem | exact List.mem_append_right _ mem, eq⟩
  obtain ⟨r, mem, eq⟩ := found
  change Receipt.mk (family n).key (family n).job (family n).artifact ∈ input.receipts
  rw [← eq]; exact (contains_iff ..).mp (all r mem)

public theorem lookup_member {α β : Type} [BEq α] [LawfulBEq α] {xs : List (α × β)}
    {key : α} {value : β} (unique : (xs.map Prod.fst).Nodup) (member : (key, value) ∈ xs) :
    xs.lookup key = some value := by
  induction xs with
  | nil => contradiction
  | cons head tail ih =>
    obtain ⟨absent, distinct⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp member with rfl | later
    · simp [List.lookup]
    exact (by simp [List.lookup, beq_eq_false_iff_ne.mpr (fun eq => absent (List.mem_map.mpr ⟨_, later, eq⟩)),
      ih distinct later])

public def Usable (d : Destination) (rows : List (Path × Receipt)) : Prop :=
  AddressedClosure.usable (fun x => {y | y ∈ (d.objects.lookup x).getD []}) some
    {x | x ∈ d.objects.map Prod.fst} {artifact | ∃ row ∈ rows, row.2.artifact = artifact}

public theorem at_receiver {m : Manifest} {o : Observations} {check : Joint.Check}
    {cut revision : String × Nat} {input : Assembly} {lookup : Read}
    {entries : List (Attempt × List (Path × Receipt))} {a : Attempt} {rows : List (Path × Receipt)}
    (ok : validate m o check cut lookup revision input = some entries) (selected : (a, rows) ∈ entries) :
    input.receiver.cut = m.destination ∧ (∀ row ∈ rows, row.2 ∈ input.receipts) ∧ Usable input.receiver rows := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, perm, _, _, coherent, _⟩, _⟩ := observed ok
  simp only [Assembly.coherent, Hydra.Release.Validator.context, closed, Bool.and_eq_true, decide_eq_true_eq] at coherent
  have distinct : (o.destination.objects.map Prod.fst).Nodup := coherent.1.1.1.2.1
  have keys := perm.map Prod.fst
  have refs : Set.EqOn (fun x => {y | y ∈ (input.receiver.objects.lookup x).getD []})
      (policy m o).destination.references (policy m o).destination.accepted := by
    intro path inside
    obtain ⟨⟨key, deps⟩, member, rfl⟩ := List.mem_map.mp (show path ∈ o.destination.objects.map Prod.fst from inside)
    change {y | y ∈ (input.receiver.objects.lookup key).getD []} = {y | y ∈ (o.destination.objects.lookup key).getD []}
    rw [lookup_member distinct member, lookup_member (keys.symm.nodup distinct) (perm.mem_iff.mpr member)]
  obtain ⟨_, _, dest, _, issued, usable⟩ := received ok selected _ some
    {x | x ∈ input.receiver.objects.map Prod.fst} (fun _ h => keys.mem_iff.mpr h) refs (fun _ _ => rfl)
  exact ⟨dest, issued, usable⟩

public def objects {M : Type} (table : List (String × M × List String)) := table.map fun row => (row.1, row.2.2)

public theorem metadata {M : Type} [DecidableEq M] {m : Manifest} {input : Assembly}
    {origin received : List (String × M × List String)} {root : String}
    (table : input.receiver.objects = objects received)
    (copy : matchesCopy m.destination input.receiver.cut root origin received)
    {path : String} (present : path ∈ input.receiver.objects.map Prod.fst) :
    ∃ value deps, origin.lookup path = some (value, deps) ∧ received.lookup path = some (value, deps) ∧
      input.receiver.objects.lookup path = some deps := by
  simp only [matchesCopy, matchesInventory, Bool.and_eq_true, decide_eq_true_eq] at copy
  obtain ⟨⟨_, distinct, _, perm⟩, _⟩ := copy; rw [table] at present ⊢
  have keys : (objects received).map Prod.fst = received.map Prod.fst := by simp [objects, Function.comp_def]
  rw [keys] at present; obtain ⟨⟨key, value, deps⟩, member, rfl⟩ := List.mem_map.mp present
  exact ⟨value, deps, lookup_member ((perm.map Prod.fst).nodup distinct) (perm.mem_iff.mp member),
    lookup_member distinct member, lookup_member (keys.symm ▸ distinct) (List.mem_map.mpr ⟨_, member, rfl⟩)⟩

end Assembly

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
public theorem registered_iff {s t : World}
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
    rw [EIO.bind_ok_iff]
    simp only [EIO.pure_ok_iff, Option.some.injEq, checked]
    grind
  · rename_i skipped
    rw [mem_plan, outstanding_iff] at skipped
    rw [EIO.pure_ok_iff]
    grind

/-- Discharging this occurrence suppresses even an exact registry retry.
No IO step is needed to reject a plan at the supplied observation. -/
public theorem discharged (s : World) (accepted : List (Trigger × Submission))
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
  exact EIO.pure_eq none s

/-- Replaying a protected trigger through the allocation authority recovers
its original attempt even when resolution changes. The standing caller
accepts that reply only for the complete original input. The provider
must deliver the result from the indicated owner and history. -/
public theorem protected_pin [DecidableEq Scope]
    {allocation : Allocation} {log view : List Command} {epoch : Nat}
    {before after : AuthorityPromotion.State Command} {s t : World}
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
  have step : registerPinned registry scope sample permits trigger run.request input encode s =
      .ok (some (checkPin run.request (encode input) (.replayed run))) t := by
    unfold registerPinned
    rw [ite_eq_left planned]
    exact (EIO.bind_of_ok _ delivered).trans (EIO.pure_eq _ t)
  refine ⟨delivered, fun same => ?_, fun changed => ?_⟩
  · simpa [checkPin, bound, same] using step
  · simpa [checkPin, bound, faithful.ne changed.symm] using step

end Trigger

end Hydra.Controller.StandingEvaluation.Release
