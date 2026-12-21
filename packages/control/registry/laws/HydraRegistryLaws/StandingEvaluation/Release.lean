module

public import HydraRegistryLaws.StandingEvaluation
public import HydraRegistryLaws.Protocol.JobsetRegistration
public import HydraFoundationProof.WP
public import HydraRegistryLaws.Execution.ReleaseValidator
public import HydraIngestion.Remote
public import HydraEvaluationLaws.Remote.Poll
public import HydraEvaluationApi.JournalAuthority
import all HydraRegistryLaws.StandingEvaluation
import all HydraAuthorityLaws.Execution.Release
import all HydraRegistryLaws.Execution.ReleasePolicy
import all HydraRegistryLaws.Execution.ReleaseValidator
import all HydraAuthority.AuthorityPromotion
import all HydraEvaluationSession.Protocol.EvaluationPages
import all HydraIngestion.Remote

/-! Projection into an accepted standing scope and recovery of direct release
citations from a completed evaluator cursor. A preferred release for display
and evidence discharging exact revisions are separate observations. -/

namespace Hydra.Controller.StandingEvaluation.Release
open Hydra.Release.Validator Hydra.Evaluator
open Hydra.WP Std.WP

section
variable (m : Manifest) (o : Observations) (check : Joint.Check)
/-- Every qualifying scan in the supplied release scope, before ranking. -/
public def results : Set (Evaluation.Result String String String Path Job Unit) :=
  {r | ∃ a chosen, (Joint.constrained m o check).qualifies a r chosen}
/-- Correlate qualifying occurrences and effective inputs. The caller
supplies the accepted requests for the same configured scope. -/
public def snapshot (accepted : List Request) : Snapshot Request String String :=
  ⟨accepted, (Joint.candidates m o check).map fun entry => let s := (o.scan entry.1).source; (s.1, s.2.1)⟩
/-- A projected source pair comes from one complete jointly admissible
family. Every qualifying pair survives, including lower-ranked revisions. -/
public theorem sources (accepted : List Request) (pair : String × String) :
    pair ∈ (snapshot m o check accepted).qualified ↔
    ∃ r ∈ results m o check, (r.source.id, r.source.effectiveInputs) = pair := by
  rw [snapshot, List.mem_map]; constructor
  · rintro ⟨⟨a, _⟩, mem, rfl⟩; obtain ⟨r, ch, y, _⟩ := (Joint.mem_candidates m o check).mp mem
    exact ⟨_, ⟨a, ch, y⟩, (Joint.observed m o check y).symm ▸ rfl⟩
  · rintro ⟨r, ⟨a, ch, y⟩, rfl⟩; obtain rfl := Joint.observed m o check y
    exact ⟨(a, Joint.rows m o ch), (Joint.mem_candidates m o check).mpr ⟨_, ch, y, rfl⟩, rfl⟩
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
  ∃ s, read a = some s ∧ s.cut = cut ∧ s.attempt = a ∧ s.source = (o.scan a).source ∧ s.count = s.reports.length ∧
    ∀ row ∈ receipts, s.reports[row.2.job.ordinal]? =
      some (some (row.1, row.2.job.derivation, row.2.job.output, row.2.artifact))
/-- Only a complete projection of the requested journal can give a
negative citation answer. Missing, count-inconsistent or crossed evidence gives
no answer. A negative answer concerns only this receipt family. -/
public def citations (a : Attempt) (receipts : List (Path × Receipt)) : Option Bool := do
  let s ← read a
  guard (s.cut = cut ∧ s.attempt = a ∧ s.source = (o.scan a).source ∧ s.count = s.reports.length)
  return receipts.all fun (n, c) =>
    decide (s.reports[c.job.ordinal]? = some (some (n, c.job.derivation, c.job.output, c.artifact)))
/-- A positive answer is exactly a simultaneous match against one seal. -/
public theorem citations_iff (a : Attempt) (receipts : List (Path × Receipt)) :
    citations o cut read a receipts = some true ↔ Cited o cut read a receipts := by
  cases h : read a <;> simp [citations, Cited, h, guard]; split <;> simp_all [List.all_eq_true]
/-- A negative answer requires a bound, full-length projection and a specific citation that fails there. -/
public theorem negative_iff (a : Attempt) (receipts : List (Path × Receipt)) :
    citations o cut read a receipts = some false ↔
    ∃ s, read a = some s ∧ s.cut = cut ∧ s.attempt = a ∧ s.source = (o.scan a).source ∧
      s.count = s.reports.length ∧ ∃ row ∈ receipts, s.reports[row.2.job.ordinal]? ≠
        some (some (row.1, row.2.job.derivation, row.2.job.output, row.2.artifact)) := by
  cases h : read a <;> simp [citations, h, guard]; split <;> simp_all [List.all_eq_false]
/-- Unavailable evidence is independent of the receipts. -/
public theorem unavailable_iff (a : Attempt) (receipts : List (Path × Receipt)) :
    citations o cut read a receipts = none ↔
    ¬ ∃ s, read a = some s ∧ s.cut = cut ∧ s.attempt = a ∧ s.source = (o.scan a).source ∧ s.count = s.reports.length := by
  cases h : read a <;> simp [citations, *, guard]
/-- Check journal evidence together with the existing family constraint before ranking. -/
public def confirmed : Joint.Check := fun a receipts => check a receipts && citations o cut read a receipts == some true
/-- The extra guard neither substitutes a different family nor changes ordinary requirements. -/
public theorem qualifies_iff (a : Attempt) (r) (chosen : Joint.Family m o) :
    (Joint.constrained m o (confirmed o check cut read)).qualifies a r chosen ↔
    (Joint.constrained m o check).qualifies a r chosen ∧ Cited o cut read a (Joint.rows m o chosen) := by
  rw [← citations_iff]
  simp only [Joint.constrained, Hydra.Release.Policy.qualifies, confirmed, Bool.and_eq_true, beq_iff_eq]; tauto
/-- Compare ranks only among the original qualifying families whose selected receipts are cited. -/
public theorem mem_validate_iff (a : Attempt) (receipts : List (Path × Receipt)) :
    (a, receipts) ∈ Joint.validate m o (confirmed o check cut read) ↔
    ∃ r chosen, (Joint.constrained m o check).qualifies a r chosen ∧ Joint.rows m o chosen = receipts ∧
      Cited o cut read a receipts ∧ ∀ b s family, (Joint.constrained m o check).qualifies b s family →
        Cited o cut read b (Joint.rows m o family) → ((policy m o).expected b).2 ≤ ((policy m o).expected a).2 := by
  rw [Joint.mem_validate]; let p := Joint.constrained m o (confirmed o check cut read); constructor
  · rintro ⟨r, chosen, ⟨yes, best⟩, rfl⟩; obtain ⟨yes, cited⟩ := (qualifies_iff ..).mp ((p.accepts_iff ..).mp yes)
    exact ⟨r, chosen, yes, rfl, cited, fun b s fam ok seen => best b s fam ((p.accepts_iff ..).mpr ((qualifies_iff ..).mpr ⟨ok, seen⟩))⟩
  · rintro ⟨r, chosen, yes, rfl, cited, best⟩
    exact ⟨r, chosen, ⟨(p.accepts_iff ..).mpr ((qualifies_iff ..).mpr ⟨yes, cited⟩),
      fun b s fam acc => let ⟨ok, seen⟩ := (qualifies_iff ..).mp ((p.accepts_iff ..).mp acc); best b s fam ok seen⟩, rfl⟩
/-- Characterize standing demand against the original release semantics and independent journal. -/
public theorem outstanding_iff (accepted : List Request) (permits : Request → String × String → Bool) (q : Request) :
    q ∈ (snapshot m o (confirmed o check cut read) accepted).outstanding permits ↔
    q ∈ accepted ∧ ¬ ∃ a r chosen, (Joint.constrained m o check).qualifies a r chosen ∧
      Cited o cut read a (Joint.rows m o chosen) ∧ permits q (r.source.id, r.source.effectiveInputs) = true := by
  have eq := Set.ext_iff.mp (outstanding m o (confirmed o check cut read) accepted permits) q
  simp only [Set.mem_ofPred_eq, StandingDemand.outstanding, StandingDemand.discharged, Set.mem_sdiff, results] at eq
  rw [eq]; exact and_congr_right fun _ => not_congr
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
    Cited o cut read a [(n, r)] ∧ m.candidates.lookup a = some copy.binding.candidate ∧
    copy.binding.registration = (m.registry, r.key) ∧ copy.binding.attempt = a ∧
    copy.binding.citation = (n, r.job) ∧ copy.binding.destination = m.destination ∧
    o.destination.objects = copy.received.map (fun row => (row.1, row.2.2)) ∧
    (copy.received.map Prod.fst).Nodup ∧ copy.received.Perm copy.origin ∧
    r.artifact ∈ copy.received.map Prod.fst ∧ ∀ row ∈ copy.received, row.2.2 ⊆ copy.received.map Prod.fst := by
  obtain ⟨_, chosen, ⟨_, _, _, _, _, _, ok⟩, rows, cited, _⟩ :=
    (mem_validate_iff m o (copied m o copy) cut read a _).mp winner
  change copied m o copy a (Joint.rows m o chosen) = true at ok; rw [rows] at ok; unfold copied at ok
  cases h : m.candidates.lookup a with
  | none => simp [h] at ok
  | some _ =>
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
private theorem contains_iff (xs : List Receipt) (r : Receipt) : contains xs r ↔ r ∈ xs :=
  ⟨fun ⟨⟨_, _, _⟩, mem, rfl, rfl, rfl⟩ => mem, fun h => ⟨r, h, rfl, rfl, rfl⟩⟩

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
  coherent m o = true ∧ ∀ row ∈ Joint.candidates m o check, (citations o cut read row.1 row.2).isSome

private instance : Decidable (Agrees m o check cut read revision input) := by unfold Agrees contains; infer_instance
/-- Rank in the protected manifest order. A failed reconstruction is
unavailable, distinct from a complete observation with no winners. -/
public def validate : Option (List (Attempt × List (Path × Receipt))) :=
  if Agrees m o check cut read revision input then some (Joint.validate m o (confirmed o check cut read)) else none
variable {m o check cut read revision input} {entries : List (Attempt × List (Path × Receipt))}

/-- Every otherwise qualifying family has a positive or negative journal
answer at the designated producer cut before rank comparison. -/
public theorem observed (ok : validate m o check cut read revision input = some entries) :
    Agrees m o check cut read revision input ∧ entries = Joint.validate m o (confirmed o check cut read) := by
  unfold validate at ok; split at ok
  · exact ⟨‹_›, (Option.some.inj ok).symm⟩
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
  obtain ⟨⟨left, right, _, _, _, _, _, _, _, _, _, _, issued, all, _⟩, _⟩ := observed ok
  have same : input.delivery.left ∪ input.delivery.right = p.left ∪ p.right := by
    change Receipt.witness '' {r | r ∈ input.left.batch.successes} ∪
      Receipt.witness '' {r | r ∈ input.right.batch.successes} =
      Receipt.witness '' {r | r ∈ o.left.successes} ∪ Receipt.witness '' {r | r ∈ o.right.successes}
    rw [← Set.image_union, ← Set.image_union]; congr 1; ext r
    simp only [Set.mem_union, Set.mem_ofPred_eq, ← List.mem_append]
    exact ⟨fun m => (contains_iff ..).mp (issued r m), fun m => (contains_iff ..).mp (all r m)⟩
  have support : p.Compatible input.delivery revision := ⟨left, right, fun a r _ =>
    (Hydra.Release.View.merge_supportedBy_iff ..).mp (by
      have eq := Set.ext_iff.mp same; simp only [Hydra.Release.View.SupportedBy, Hydra.Release.View.merge,
        Hydra.Release.Policy.batch, Set.union_self, Set.subset_def, Set.mem_union, Set.mem_ofPred_eq] at eq ⊢; grind)⟩
  exact ⟨support, support.complete_iff.mpr fun a r family yes n => same ▸ ((((p.accepts_iff ..).mp yes).2.2.2.2.1 n).1)⟩

/-- Membership uses the same receipts, journal and joint constraint,
including every tied family at the greatest qualifying rank. -/
public theorem winners (ok : validate m o check cut read revision input = some entries) (a : Attempt) (rows : List (Path × Receipt)) :
    (a, rows) ∈ entries ↔ ∃ r chosen, (Joint.constrained m o check).qualifies a r chosen ∧ Joint.rows m o chosen = rows ∧
      Cited o cut read a rows ∧ ∀ b s family, (Joint.constrained m o check).qualifies b s family →
        Cited o cut read b (Joint.rows m o family) → ((policy m o).expected b).2 ≤ ((policy m o).expected a).2 := by
  rw [(observed ok).2]; exact mem_validate_iff ..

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
  refine ⟨left, right, dest, cited, fun row mem => ?_, Joint.received m o (confirmed o check cut read)
    (Joint.validated m o _ (same ▸ winner)) declared resolve available included sameRefs sameResolve⟩
  rw [← order] at mem; obtain ⟨name, _, rfl⟩ := List.mem_map.mp mem
  let n : (policy m o).selected.toFinset := ⟨name.val, List.mem_toFinset.mpr name.property⟩
  have del := (yes.2.2.2.2.1 n).1
  change family n ∈ Receipt.witness '' {r | r ∈ o.left.successes} ∪
    Receipt.witness '' {r | r ∈ o.right.successes} at del
  obtain ⟨r, mem, eq⟩ : ∃ r ∈ o.left.successes ++ o.right.successes, r.witness = family n :=
    del.elim (fun ⟨r, h, eq⟩ => ⟨r, List.mem_append_left _ h, eq⟩)
      (fun ⟨r, h, eq⟩ => ⟨r, List.mem_append_right _ h, eq⟩)
  change Receipt.mk (family n).key (family n).job (family n).artifact ∈ input.receipts
  rw [← eq]; exact (contains_iff ..).mp (all r mem)

public theorem lookup_member {α β : Type} [BEq α] [LawfulBEq α] {xs : List (α × β)}
    {key : α} {value : β} (unique : (xs.map Prod.fst).Nodup) (member : (key, value) ∈ xs) :
    xs.lookup key = some value := by
  induction xs with
  | nil => contradiction
  | cons _ tail ih =>
    obtain ⟨absent, distinct⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp member with rfl | later
    · simp [List.lookup]
    · simp [List.lookup, beq_eq_false_iff_ne.mpr (fun eq => absent (List.mem_map.mpr ⟨_, later, eq⟩)), ih distinct later]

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
  have distinct : (o.destination.objects.map Prod.fst).Nodup := coherent.1.1.1.2.1; have keys := perm.map Prod.fst
  have refs : Set.EqOn (fun x => {y | y ∈ (input.receiver.objects.lookup x).getD []})
      (policy m o).destination.references (policy m o).destination.accepted := fun path inside => by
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
  {registry : Registry Scope Trigger Submission Binding} {scope : Scope} {trigger : Trigger} {request : Submission}
  {input : ResolvedInput String String Provenance Specification}
  {encode : ResolvedInput String String Provenance Specification → Binding} {run : Run Submission Binding}
local notation "Command" => Service.Command (Scope × Trigger) Submission Binding
local notation "Reply" => JobsetRunRegistry.Registration Submission Binding

private theorem checked (reply : Reply) (replayed : Bool) (binding : Binding) :
    checkPin request binding reply = (if replayed then .replayed run else .accepted run) ↔
      reply = (if replayed then .replayed run else .accepted run) ∧ run.request = request ∧ run.binding = binding := by
  cases reply <;> cases replayed <;> simp [checkPin] <;> split <;> simp_all <;> rintro rfl <;> assumption

/-- A standing registration supplies precisely the original registry
answer for this outstanding occurrence and the proposed complete pin.
A separately accepted trigger and request cannot be combined. -/
public theorem registered_iff {s t : World} (accepted : List (Trigger × Submission))
    (permits : (Trigger × Submission) → String × String → Bool) (replayed : Bool) :
    registerPinned registry scope (snapshot m o (confirmed o check cut read) accepted) permits
      trigger request input encode s = .ok (some (if replayed then .replayed run else .accepted run)) t ↔
    (trigger, request) ∈ accepted ∧
    (¬ ∃ a r chosen, (Joint.constrained m o check).qualifies a r chosen ∧
      Cited o cut read a (Joint.rows m o chosen) ∧
      permits (trigger, request) (r.source.id, r.source.effectiveInputs) = true) ∧
    permits (trigger, request) (input.source.id, input.source.effectiveInputs) = true ∧
    registry.ensure scope trigger request (encode input) s =
      .ok (if replayed then .replayed run else .accepted run) t ∧
    run.request = request ∧ run.binding = encode input := by
  unfold registerPinned; split
  · rename_i eligible; rw [mem_plan, outstanding_iff] at eligible
    rw [EIO.bind_ok_iff]; simp only [EIO.pure_ok_iff, Option.some.injEq, checked]; grind
  · rename_i skipped; rw [mem_plan, outstanding_iff] at skipped; rw [EIO.pure_ok_iff]; grind

/-- Discharging this occurrence suppresses even an exact registry retry.
No IO step is needed to reject a plan at the supplied observation. -/
public theorem discharged (s : World) (accepted : List (Trigger × Submission))
    (permits : (Trigger × Submission) → String × String → Bool) {a r chosen}
    (qualified : (Joint.constrained m o check).qualifies a r chosen)
    (cited : Cited o cut read a (Joint.rows m o chosen))
    (allowed : permits (trigger, request) (r.source.id, r.source.effectiveInputs) = true) :
    registerPinned registry scope (snapshot m o (confirmed o check cut read) accepted) permits
      trigger request input encode s = .ok none s := by
  have excluded : (trigger, request) ∉ plan (snapshot m o (confirmed o check cut read) accepted) permits input :=
    fun planned => ((outstanding_iff m o check cut read accepted permits _).mp ((mem_plan ..).mp planned).1).2
      ⟨a, r, chosen, qualified, cited, allowed⟩
  unfold registerPinned; rw [ite_eq_right excluded]; exact EIO.pure_eq none s

/-- Replaying a protected trigger through the allocation authority recovers
its original attempt even when resolution changes. The standing caller
accepts that reply only for the complete original input. The provider
must deliver the result from the indicated owner and history. -/
public theorem protected_pin [DecidableEq Scope] {allocation : Allocation} {log view : List Command} {epoch : Nat}
    {before after : AuthorityPromotion.State Command} {s t : World}
    {original : ResolvedInput String String Provenance Specification}
    {sample : Snapshot (Trigger × Submission) String String}
    {permits : (Trigger × Submission) → String × String → Bool}
    (planned : (trigger, run.request) ∈ plan sample permits input)
    (bound : run.binding = encode original) (faithful : Function.Injective encode)
    (stored : (recover allocation log).history (scope, trigger) = some run)
    (covered : log <+: before.protectedLog) (steps : Relation.ReflTransGen AuthorityPromotion.State.Step before after)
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
    unfold registerPinned; rw [ite_eq_left planned]; exact (EIO.bind_of_ok _ delivered).trans (EIO.pure_eq _ t)
  refine ⟨delivered, fun same => ?_, fun changed => ?_⟩
  · simpa [checkPin, bound, same] using step
  · simpa [checkPin, bound, faithful.ne changed.symm] using step

end Trigger
end

section
/-- Expected inputs fixed independently of the journal. The provider binds
the producer to its journal cut and the source to its encoded binding. -/
public structure Preview (S J : Type) where
  /-- Authority and epoch of the retained journal. -/
  cut : String × Nat
  /-- Producer, invocation and retry expected at this journal. -/
  attempt : Attempt
  /-- Expected occurrence, effective inputs and provenance. -/
  source : Source
  /-- Exact source value expected from the cursor. -/
  binding : S
  /-- One complete successful job per selected segmented name, in any order. -/
  jobs : List (Path × J)

variable {S J R O : Type} (m : Manifest) (p : Preview S J)
    (inspect : R → Path × Option J) (direct : J → String → Option (String × String))
/-- Keep an empty position for a diagnostic, an unselected name or an
output lacking a direct derivation and artifact. -/
public def citation (row : R) : Option (Path × String × String × String) := citeOutput m.selection inspect direct row
/-- Check all selected occurrences, including diagnostics. Filtering is only
for the independent inventory comparison. It never assigns ordinals. -/
public def inventory (rows : List R) : List (Path × Option J) :=
  (rows.map inspect).filter fun pair => (names m).contains pair.1
variable [DecidableEq S] [DecidableEq J] [DecidableEq O] (success : O) (cursor : Remote.Cursor S R O)
/-- Extract one completed attempt. A failed check supplies no projection.
The caller supplies the interpretation of success and direct outputs. -/
public def project : Option Seal :=
  if cursor.outcome = some success ∧
      (cursor.attempt.invocation.toNat, cursor.attempt.number.toNat) = p.attempt.2 ∧
      ((m.candidates.lookup p.attempt).map Prod.fst) = some p.source ∧
      matchesInventory p.binding cursor.source (names m)
        (p.jobs.map fun (n, j) => (n, some j)) (inventory m inspect cursor.received.toList) then
    some ⟨p.cut, p.attempt, p.source, cursor.received.size,
      orderedOutputs m.selection inspect direct cursor.received.toList⟩
  else none
/-- A projected seal matches the manifest and independent preview, retaining
every position of the successful cursor, including unselected reports. -/
public theorem project_checked {s : Seal} (ok : project m p inspect direct success cursor = some s) :
    cursor.outcome = some success ∧
    (cursor.attempt.invocation.toNat, cursor.attempt.number.toNat) = p.attempt.2 ∧
    (m.candidates.lookup p.attempt).map Prod.fst = some p.source ∧
    cursor.source = p.binding ∧ (names m).Nodup ∧
    (p.jobs.map Prod.fst).Nodup ∧ (∀ n, n ∈ names m ↔ n ∈ p.jobs.map Prod.fst) ∧
    ((inventory m inspect cursor.received.toList).map Prod.fst).Nodup ∧
    (∀ n j, (n, j) ∈ inventory m inspect cursor.received.toList ↔
      (n, j) ∈ p.jobs.map fun (name, job) => (name, some job)) ∧
    s.cut = p.cut ∧ s.attempt = p.attempt ∧ s.source = p.source ∧
    s.count = cursor.received.size ∧ s.reports = cursor.received.toList.map (citation m inspect direct) := by
  unfold project at ok; split at ok
  · rename_i checks; obtain ⟨done, attempt, source, compared⟩ := checks
    obtain ⟨binding, distinct, preview, unique, covers, jobs⟩ := (matchesInventory_iff ..).mp compared
    cases ok; exact ⟨done, attempt, source, binding, distinct, by simpa [Function.comp_def] using preview,
      by simpa [Function.comp_def] using covers, unique, jobs, rfl, rfl, rfl, rfl, rfl⟩
  · cases ok
/-- Each report returned by polling occupies its original ordinal in the
projection. The successful terminal declares the entire retained length,
even when reads resume from an earlier prefix. -/
public theorem project_positions [DecidableEq R] {s : Seal} {start u rows v}
    (calls : Remote.Poll.Calls start u rows cursor v) (ok : project m p inspect direct success cursor = some s) :
    cursor.terminal = some ⟨s.count, success⟩ ∧ s.count = s.reports.length ∧
    ∀ row ∈ rows, s.reports[row.ordinal]? = some (citation m inspect direct row.report) := by
  obtain ⟨done, _, _, _, _, _, _, _, _, _, _, _, count, reports⟩ := project_checked m p inspect direct success cursor ok
  obtain ⟨marker, _, indexed⟩ := (calls.complete_iff done cursor.received.toList).mp rfl
  exact ⟨by simpa [count] using marker, by simp [count, reports], fun row mem => by simp [reports, indexed row mem, citation]⟩
/-- The existing family check now asks about each original cursor position.
It neither searches for a matching job elsewhere nor follows scan order. -/
public theorem project_citations_iff {s : Seal} (ok : project m p inspect direct success cursor = some s)
    (o : Observations) (read : Read) (fixed : read p.attempt = some s) (receipts : List (Path × Receipt)) :
    citations o p.cut read p.attempt receipts = some true ↔
      p.source = (o.scan p.attempt).source ∧ ∀ row ∈ receipts, ∃ report,
        cursor.received.toList[row.2.job.ordinal]? = some report ∧
        citation m inspect direct report = some (row.1, row.2.job.derivation, row.2.job.output, row.2.artifact) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, cut, sAttempt, sSource, count, reports⟩ :=
    project_checked m p inspect direct success cursor ok
  simp [citations_iff, Cited, fixed, cut, sAttempt, sSource, count, reports, List.getElem?_map, Option.map_eq_some_iff]

namespace Replay
open Remote.PageHistory
local notation "Raw" => Remote.Cursor ByteArray ByteArray ByteArray
local notation "State" => AuthorityPromotion.State Entry

private def pull {id : JournalAuthority.Id} (handle : JournalAuthority.Reader id)
    (limit : Nat) (cursor : Raw) : Nat → IO (Option Raw)
  | 0 => pure (some cursor)
  | fuel + 1 => do
    if cursor.outcome.isSome then return some cursor
    let .ok page ← Remote.poll handle.reader cursor limit | return none
    pull handle limit page.cursor fuel

variable {Submission : Type} {id : JournalAuthority.Id}
private def readWith (check : List ByteArray → Bool) (m : Manifest) (p : Preview ByteArray J)
    (decode : ByteArray → Option (Path × Option J)) (direct : J → String → Option (String × String))
    (success : ByteArray) (encode : Source → ByteArray) (run : JobsetRunRegistry.Run Submission ByteArray)
    (producer : String) (epoch : Nat) (handle : JournalAuthority.Reader id) (limit fuel : Nat) : IO (Option Seal) := do
  unless p.cut = (id.val, epoch) ∧ p.attempt.1 = producer ∧ encode p.source = run.binding do return none
  let some raw ← pull handle limit (.initial run.attempt run.binding) fuel | return none
  unless raw.received.all (fun bytes => (decode bytes).isSome) ∧ check raw.received.toList do return none
  return project m p (fun bytes => (decode bytes).getD ([], none)) direct success raw

/-- Reopen the registered attempt at zero on the expected journal.
Page exhaustion cannot qualify a partial cursor. The producer name and
epoch must come from the route independently of the supplied preview. -/
public def readSeal (m : Manifest) (p : Preview ByteArray J)
    (decode : ByteArray → Option (Path × Option J)) (direct : J → String → Option (String × String))
    (success : ByteArray) (encode : Source → ByteArray) (run : JobsetRunRegistry.Run Submission ByteArray)
    (producer : String) (epoch : Nat) (handle : JournalAuthority.Reader id) (limit fuel : Nat) : IO (Option Seal) :=
  readWith (fun _ => true) m p decode direct success encode run producer epoch handle limit fuel

/-- The caller fixes the required discovery names independently of direct
publication, freezes the entire positive preview before capture, then records
the physical order separately. Preview order is immaterial. -/
public structure Inventory (J : Type) where
  /-- Every name requested for discovery, including unselected jobs. -/
  required : List Path
  /-- One positive declaration per requested name, in any order. -/
  jobs : List (Path × J)
  /-- Segmented names retained in physical report order. -/
  order : List Path

private def Inventory.agrees (full : Inventory J) (decode : ByteArray → Option (Path × Option J))
    (rows : List ByteArray) : Bool :=
  let observed := rows.map fun b => (decode b).getD ([], none)
  matchesInventory full.order (observed.map Prod.fst) full.required (full.jobs.map fun (n, j) => (n, some j)) observed

/-- Check the full discovery against the very cursor used to extract
selected citations. Unselected positions remain empty in the seal. -/
public def readFull (full : Inventory J) (m : Manifest) (p : Preview ByteArray J)
    (decode : ByteArray → Option (Path × Option J)) (direct : J → String → Option (String × String))
    (success : ByteArray) (encode : Source → ByteArray) (run : JobsetRunRegistry.Run Submission ByteArray)
    (producer : String) (epoch : Nat) (handle : JournalAuthority.Reader id) (limit fuel : Nat) : IO (Option Seal) :=
  readWith (full.agrees decode) m p decode direct success encode run producer epoch handle limit fuel

variable {run : JobsetRunRegistry.Run Submission ByteArray} {handle : JournalAuthority.Reader id}
    {state : State} {limit fuel : Nat} {s t : World}

section
set_option experimental.vcgen true

private theorem pull_step {id : JournalAuthority.Id} {handle : JournalAuthority.Reader id}
    {limit : Nat} {cursor last : Raw} {n : Nat} {s t : World}
    (openC : cursor.outcome = none) (read : pull handle limit cursor (n + 1) s = .ok (some last) t) :
    ∃ page u, Remote.poll handle.reader cursor limit s = .ok (.ok page) u ∧ pull handle limit page.cursor n u = .ok (some last) t := by
  simp only [pull, openC, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at read; apply Triple.of_ok read; vcgen <;> simp_all

private theorem pulled {cursor last : Raw} {rows : List (Journal.ReportAt ByteArray)} {initial : World}
    (storage : ∀ offset u v page, handle.reader.readPage run.attempt offset limit u = .ok (.page page) v → CoveredPage state page)
    (prior : Reads state (.initial run.attempt run.binding) initial rows cursor s)
    (same : cursor.attempt = run.attempt) (read : pull handle limit cursor fuel s = .ok (some last) t) :
    ∃ allRows, Reads state (.initial run.attempt run.binding) initial allRows last t := by
  induction fuel generalizing cursor rows s with
  | zero => rw [pull] at read; apply Triple.of_ok read; vcgen; simp_all; exact ⟨_, prior⟩
  | succ fuel ih =>
    by_cases openC : cursor.outcome.isSome
    · rw [pull, ite_eq_left openC] at read; apply Triple.of_ok read; vcgen; simp_all; exact ⟨_, prior⟩
    · have openNone : cursor.outcome = none := by simpa using openC
      obtain ⟨page, u, poll, next⟩ := pull_step openNone read
      obtain ⟨_, raw, _, _, _, _, step⟩ := Remote.Poll.observed openNone poll
      exact ih (.step prior openNone poll (same ▸ fun p => storage _ _ _ p))
        ((congrArg Hydra.Protocol.EvaluationPages.Cursor.attempt step).trans same) next

private theorem firstBinding {raw : Raw} {success : ByteArray}
    (storage : ∀ offset u v page, handle.reader.readPage run.attempt offset limit u = .ok (.page page) v → CoveredPage state page)
    (read : pull handle limit (.initial run.attempt run.binding) fuel s = .ok (some raw) t) (done : raw.outcome = some success) :
    ProtectedReplay state (.initial run.attempt run.binding) [] := by
  cases fuel with
  | zero => rw [pull] at read; apply Triple.of_ok read; vcgen; rename_i hraw _; cases hraw
            simp [Remote.Cursor.initial, Remote.Cursor.outcome, Remote.Cursor.completedMarker] at done
  | succ n =>
    obtain ⟨page, u, poll, _⟩ := pull_step rfl read; obtain ⟨_, first, got, good, _⟩ := Remote.Poll.observed rfl poll
    obtain ⟨snap, covered, binding, _⟩ := storage _ _ _ _ got; rw [good.sameAttempt] at covered
    exact ⟨⟨snap, covered, binding.trans good.sameSource, List.nil_prefix⟩, by simp⟩

section
variable {p : Preview ByteArray J} {decode : ByteArray → Option (Path × Option J)}
  {success : ByteArray} {encode : Source → ByteArray} {producer : String} {epoch : Nat} {answer : Seal}

private theorem readWith_ok {check : List ByteArray → Bool}
    (read : readWith check m p decode direct success encode run producer epoch handle limit fuel s = .ok (some answer) t) :
    ∃ raw u, p.cut = (id.val, epoch) ∧ p.attempt.1 = producer ∧ encode p.source = run.binding ∧
      pull handle limit (.initial run.attempt run.binding) fuel s = .ok (some raw) u ∧
      raw.received.all (fun bytes => (decode bytes).isSome) = true ∧ check raw.received.toList = true ∧
      project m p (fun bytes => (decode bytes).getD ([], none)) direct success raw = some answer ∧ u = t := by
  unfold readWith at read; apply Triple.of_ok read; vcgen <;> simp_all

private theorem readWith_mono {c₁ c₂ : List ByteArray → Bool} (imp : ∀ xs, c₁ xs = true → c₂ xs = true)
    (read : readWith c₁ m p decode direct success encode run producer epoch handle limit fuel s = .ok (some answer) t) :
    readWith c₂ m p decode direct success encode run producer epoch handle limit fuel s = .ok (some answer) t := by
  obtain ⟨raw, u, cut, owner, pin, poll, valid, exactRows, projected, rfl⟩ := readWith_ok m direct read
  simp only [readWith, cut, owner, pin, and_self, ↓reduceIte]; erw [EIO.bind_of_ok _ poll]
  simp [valid, imp _ exactRows, projected, EIO.pure_eq]

private theorem checked (check : List ByteArray → Bool) {snap : Remote.PageHistory.Snapshot}
    (storage : ∀ offset u v page, handle.reader.readPage run.attempt offset limit u = .ok (.page page) v → CoveredPage state page)
    (served : state.CanServe epoch (Remote.PageHistory.log run.attempt snap))
    (read : readWith check m p decode direct success encode run producer epoch handle limit fuel s = .ok (some answer) t) :
    check snap.rows ∧ answer.source = p.source ∧ answer.cut = (id.val, epoch) ∧ epoch = state.writer.epoch ∧
    answer.attempt = (producer, run.attempt.invocation.toNat, run.attempt.number.toNat) ∧
    (m.candidates.lookup answer.attempt).map Prod.fst = some answer.source ∧
    encode answer.source = run.binding ∧ p.binding = run.binding ∧ snap.source = run.binding ∧
    snap.outcome = some success ∧ answer.count = snap.rows.length ∧ (∀ row ∈ snap.rows, (decode row).isSome) ∧
    matchesInventory p.binding snap.source (names m) (p.jobs.map fun (n, j) => (n, some j))
      (inventory m (fun bytes => (decode bytes).getD ([], none)) snap.rows) ∧
    answer.reports = snap.rows.map (citation m (fun bytes => (decode bytes).getD ([], none)) direct) := by
  obtain ⟨raw, _, cut, owner, pin, poll, valid, exactRows, projected, rfl⟩ := readWith_ok m direct read
  obtain ⟨done, key, source, binding, distinct, preview, covers, unique, jobs,
    cutEq, sAttempt, sSource, count, reports⟩ := project_checked m p _ direct success raw projected
  obtain ⟨rows, calls⟩ := pulled storage .start rfl poll
  obtain ⟨trace, identity, original, protectedRows, marker⟩ :=
    calls.replay (firstBinding storage poll done) (by simp [CoveredMarker, Remote.Cursor.initial])
  have applied : Served state run.attempt snap := ⟨state, epoch, .refl, served⟩
  have seen : raw.terminal.isSome := by cases eq : raw.terminal <;> simp [Remote.Cursor.outcome, Remote.Cursor.completedMarker, eq] at done ⊢
  obtain ⟨allRows, terminal⟩ := replay_complete trace protectedRows done (marker seen) applied
  have snapSrc := (replay_prefix trace protectedRows applied).1
  change raw.attempt = run.attempt at identity; rw [identity] at key; rw [sAttempt, sSource, count, reports, allRows]
  refine ⟨allRows ▸ exactRows, rfl, cutEq.trans cut, served.1, Prod.ext owner key.symm, source, pin,
    binding.symm.trans original, snapSrc, terminal, by rw [← allRows]; simp,
    fun row mem => let ⟨i, inside, eq⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp (allRows ▸ mem))
      eq ▸ Array.all_eq_true.mp valid i inside, ?_, rfl⟩
  rw [← allRows, matchesInventory_iff]
  exact ⟨snapSrc.trans (binding.symm.trans original).symm, distinct, by simpa [Function.comp_def] using preview,
    unique, by simpa [Function.comp_def] using covers, jobs⟩
end

public theorem complete {p : Preview ByteArray J} {decode : ByteArray → Option (Path × Option J)} {success : ByteArray}
    {encode : Source → ByteArray} {producer : String} {epoch : Nat} {snap : Remote.PageHistory.Snapshot} {answer : Seal}
    (storage : ∀ offset u v page, handle.reader.readPage run.attempt offset limit u = .ok (.page page) v → CoveredPage state page)
    (served : state.CanServe epoch (Remote.PageHistory.log run.attempt snap))
    (read : readSeal m p decode direct success encode run producer epoch handle limit fuel s = .ok (some answer) t) :
    answer.cut = (id.val, epoch) ∧ epoch = state.writer.epoch ∧
    answer.attempt = (producer, run.attempt.invocation.toNat, run.attempt.number.toNat) ∧
    (m.candidates.lookup answer.attempt).map Prod.fst = some answer.source ∧
    encode answer.source = run.binding ∧ p.binding = run.binding ∧ snap.source = run.binding ∧
    snap.outcome = some success ∧ answer.count = snap.rows.length ∧ (∀ row ∈ snap.rows, (decode row).isSome) ∧
    matchesInventory p.binding snap.source (names m) (p.jobs.map fun (n, j) => (n, some j))
      (inventory m (fun bytes => (decode bytes).getD ([], none)) snap.rows) ∧
    answer.reports = snap.rows.map (citation m (fun bytes => (decode bytes).getD ([], none)) direct) :=
  (checked m direct (fun _ => true) storage served read).2.2

public theorem full_inventory {full : Inventory J} {p : Preview ByteArray J} {decode : ByteArray → Option (Path × Option J)}
    {success : ByteArray} {encode : Source → ByteArray} {producer : String} {epoch : Nat}
    {snap : Remote.PageHistory.Snapshot} {answer : Seal}
    (storage : ∀ offset u v page, handle.reader.readPage run.attempt offset limit u = .ok (.page page) v → CoveredPage state page)
    (served : state.CanServe epoch (Remote.PageHistory.log run.attempt snap))
    (read : readFull full m p decode direct success encode run producer epoch handle limit fuel s = .ok (some answer) t) :
    readSeal m p decode direct success encode run producer epoch handle limit fuel s = .ok (some answer) t ∧
    full.order.Nodup ∧ full.order.Perm full.required ∧ full.order.Perm (full.jobs.map Prod.fst) ∧
    (∀ (i : Nat) bytes n j, snap.rows[i]? = some bytes → decode bytes = some (n, some j) → full.order[i]? = some n) ∧
    ∀ n j, (n, j) ∈ full.jobs ↔ ∃ (i : Nat) (bytes : ByteArray), full.order[i]? = some n ∧
      snap.rows[i]? = some bytes ∧ decode bytes = some (n, some j) := by
  have agree := (checked m direct (full.agrees decode) storage served read).1
  refine ⟨readWith_mono m direct (fun _ _ => rfl) read, ?_⟩
  unfold Inventory.agrees matchesInventory at agree
  obtain ⟨order, unique, names, jobs⟩ := of_decide_eq_true agree; rw [← order]
  refine ⟨names.symm.nodup unique, names, by simpa [Function.comp_def] using jobs.map Prod.fst,
    fun i bytes n j pos parsed => by simp [List.getElem?_map, pos, parsed], fun n j => ?_⟩
  have mem := jobs.mem_iff (a := (n, some j)); simp only [List.mem_map, Prod.mk.injEq, Option.some.injEq] at mem
  exact ⟨fun member => let ⟨bytes, inside, eq⟩ := mem.mpr ⟨(n, j), member, rfl, rfl⟩
      let ⟨i, pos⟩ := List.mem_iff_getElem?.mp inside
      ⟨i, bytes, by simp [List.getElem?_map, pos, eq], pos, by cases h : decode bytes <;> simp_all⟩,
    fun ⟨_, bytes, _, pos, parsed⟩ => let ⟨⟨_, _⟩, inside, rfl, rfl⟩ := mem.mp ⟨bytes, List.mem_of_getElem? pos, by simp [parsed]⟩; inside⟩

/-- Compare a complete preview against the original submitted declarations.
Keep the ordered publication selection. Preview jobs may be reordered.
Refuse a submission whose inventory cannot be recovered. -/
public def readAccepted (restore : Submission → Option (Source × List (Path × String) × List (Path × J)))
    (full : Inventory J) (m : Manifest) (p : Preview ByteArray J) (decode : ByteArray → Option (Path × Option J))
    (direct : J → String → Option (String × String)) (success : ByteArray) (encode : Source → ByteArray)
    (run : JobsetRunRegistry.Run Submission ByteArray) (producer : String) (epoch : Nat)
    (handle : JournalAuthority.Reader id) (limit fuel : Nat) : IO (Option Seal) := do
  let some (source, selected, jobs) := restore run.request | return none
  unless source = p.source ∧ selected = m.selection ∧ jobs.Perm full.jobs do return none
  readFull full m p decode direct success encode run producer epoch handle limit fuel

open Hydra.Protocol.JobsetRegistration
open Hydra.Protocol.JobsetRegistration.AllocationHistory
/-- A successful read at a served registration cut uses the run originally
accepted at this scope and trigger. Every declaration recovered from that
submission, selected or not, has bytes at the index used by the verifier.
The two authorities must independently justify their reads. -/
public theorem accepted_positions [DecidableEq Submission]
    {restore : Submission → Option (Source × List (Path × String) × List (Path × J))}
    {full : Inventory J} {p : Preview ByteArray J} {decode : ByteArray → Option (Path × Option J)}
    {success : ByteArray} {encode : Source → ByteArray} {producer : String} {epoch : Nat}
    {snap : Remote.PageHistory.Snapshot} {answer : Seal} {allocation : JobsetRunRegistry.Allocation}
    {log view : List (Service.Command (ByteArray × ByteArray) Submission ByteArray)}
    {before after : AuthorityPromotion.State (Service.Command (ByteArray × ByteArray) Submission ByteArray)}
    {original : JobsetRunRegistry.Run Submission ByteArray} {generation : Nat}
    (stored : (recover allocation log).history (id.val.toUTF8, p.source.1.toUTF8) = some original)
    (covered : log <+: before.protectedLog) (steps : Relation.ReflTransGen AuthorityPromotion.State.Step before after)
    (current : after.CanServe generation view) (delivered : (recover allocation view).history (id.val.toUTF8, p.source.1.toUTF8) = some run)
    (storage : ∀ offset u v page, handle.reader.readPage run.attempt offset limit u = .ok (.page page) v → CoveredPage state page)
    (served : state.CanServe epoch (Remote.PageHistory.log run.attempt snap))
    (read : readAccepted restore full m p decode direct success encode run producer epoch handle limit fuel s = .ok (some answer) t) :
    run = original ∧ readFull full m p decode direct success encode original producer epoch handle limit fuel s = .ok (some answer) t ∧
    answer.attempt = (producer, original.attempt.invocation.toNat, original.attempt.number.toNat) ∧
    answer.source = p.source ∧ encode p.source = original.binding ∧ snap.source = original.binding ∧ snap.outcome = some success ∧
    ∃ jobs, restore original.request = some (p.source, m.selection, jobs) ∧ jobs.Perm full.jobs ∧
      full.order.Nodup ∧ full.order.Perm full.required ∧ full.order.Perm (jobs.map Prod.fst) ∧
      ∀ n j, (n, j) ∈ jobs ↔ ∃ bytes, snap.rows[full.order.idxOf n]? = some bytes ∧ decode bytes = some (n, some j) ∧
        answer.reports[full.order.idxOf n]? = some (citation m (fun b => (decode b).getD ([], none)) direct bytes) := by
  have same := Option.some.inj (delivered.symm.trans (protected_retry stored covered steps current run.binding).1)
  subst run
  have ⟨jobs, accepted, perm, read'⟩ : ∃ jobs, restore original.request = some (p.source, m.selection, jobs) ∧
      jobs.Perm full.jobs ∧ readFull full m p decode direct success encode original producer epoch handle limit fuel s = .ok (some answer) t := by
    apply Triple.of_ok read; unfold readAccepted; vcgen <;> simp_all
  obtain ⟨_, unique, required, order, indexed, allJobs⟩ := full_inventory m direct storage served read'
  obtain ⟨_, fromPreview, _, _, attempt, _, encoded, _, binding, outcome, _, _, _, reports⟩ :=
    checked m direct (full.agrees decode) storage served read'
  rw [fromPreview] at encoded
  refine ⟨rfl, read', attempt, fromPreview, encoded, binding, outcome, jobs, accepted, perm, unique, required,
    order.trans (perm.map Prod.fst).symm, fun n j => ?_⟩
  rw [perm.mem_iff, allJobs]
  exact ⟨fun ⟨i, bytes, found, pos, parsed⟩ => by
      obtain ⟨bound, eq⟩ := List.getElem?_eq_some_iff.mp found
      rw [show full.order.idxOf n = i by rw [← eq, unique.idxOf_getElem i bound]]
      exact ⟨bytes, pos, parsed, by rw [reports, List.getElem?_map, pos]; rfl⟩,
    fun ⟨bytes, pos, parsed, _⟩ => ⟨_, bytes, indexed _ _ _ _ pos parsed, pos, parsed⟩⟩
end
/-- Link the winning receipt list to the actual bounded read that supplied
its lookup. Recover the registered source and the original raw report at
every cited ordinal, including across changes of page boundaries. -/
public theorem winner {p : Preview ByteArray J} {decode : ByteArray → Option (Path × Option J)} {success : ByteArray}
    {encode : Source → ByteArray} {producer : String} {epoch : Nat} {snap : Remote.PageHistory.Snapshot}
    {o : Observations} {check : Joint.Check} {cut revision : String × Nat} {input : Assembly} {lookup : Read}
    {entries : List (Attempt × List (Path × Receipt))} {a : Attempt} {rows : List (Path × Receipt)}
    (storage : ∀ offset u v page, handle.reader.readPage run.attempt offset limit u = .ok (.page page) v → CoveredPage state page)
    (served : state.CanServe epoch (Remote.PageHistory.log run.attempt snap))
    (read : readSeal m p decode direct success encode run producer epoch handle limit fuel s = .ok (lookup a) t)
    (built : Assembly.validate m o check cut lookup revision input = some entries) (selected : (a, rows) ∈ entries) :
    cut = (id.val, state.writer.epoch) ∧ a = (producer, run.attempt.invocation.toNat, run.attempt.number.toNat) ∧
    (m.candidates.lookup a).map Prod.fst = some (o.scan a).source ∧ encode (o.scan a).source = run.binding ∧
    snap.source = run.binding ∧ snap.outcome = some success ∧
    ∀ row ∈ rows, ∃ bytes job, snap.rows[row.2.job.ordinal]? = some bytes ∧ decode bytes = some (row.1, some job) ∧
      m.selection.lookup row.1 = some row.2.job.output ∧ direct job row.2.job.output = some (row.2.job.derivation, row.2.artifact) := by
  obtain ⟨_, _, _, _, ⟨answer, got, acut, attempt, source, _, receipts⟩, _⟩ := (Assembly.winners built a rows).mp selected
  rw [got] at read
  obtain ⟨owner, now, key, binding, encoded, _, pin, done, _, _, _, reports⟩ := complete m direct storage served read
  rw [attempt, source] at binding; rw [source] at encoded
  refine ⟨acut.symm.trans (by rw [owner, now]), attempt.symm.trans key, binding, encoded, pin, done, fun row member => ?_⟩
  have pos := receipts row member; rw [reports, List.getElem?_map] at pos
  obtain ⟨bytes, atRow, result⟩ := Option.map_eq_some_iff.mp pos
  simp only [citation, citeOutput] at result
  rcases parsed : decode bytes with _ | ⟨name, _ | j⟩ <;> simp [parsed] at result
  rcases found : m.selection.lookup name with _ | output <;> simp [found] at result
  rcases supplied : direct j output with _ | ⟨drv, art⟩ <;> simp [supplied] at result
  obtain ⟨rfl, rfl, rfl, rfl⟩ := result; exact ⟨bytes, j, atRow, parsed, found, supplied⟩
public theorem full_winner {full : Inventory J} {p : Preview ByteArray J} {decode : ByteArray → Option (Path × Option J)}
    {success : ByteArray} {encode : Source → ByteArray} {producer : String} {epoch : Nat}
    {snap : Remote.PageHistory.Snapshot} {o : Observations} {check : Joint.Check} {cut revision : String × Nat}
    {input : Assembly} {lookup : Read} {entries : List (Attempt × List (Path × Receipt))} {a : Attempt} {rows : List (Path × Receipt)}
    (storage : ∀ offset u v page, handle.reader.readPage run.attempt offset limit u = .ok (.page page) v → CoveredPage state page)
    (served : state.CanServe epoch (Remote.PageHistory.log run.attempt snap))
    (read : readFull full m p decode direct success encode run producer epoch handle limit fuel s = .ok (lookup a) t)
    (built : Assembly.validate m o check cut lookup revision input = some entries) (selected : (a, rows) ∈ entries) :
    ∀ row ∈ rows, ∃ bytes job, snap.rows[row.2.job.ordinal]? = some bytes ∧ decode bytes = some (row.1, some job) ∧
      full.order[row.2.job.ordinal]? = some row.1 ∧ (row.1, job) ∈ full.jobs ∧
      m.selection.lookup row.1 = some row.2.job.output ∧ direct job row.2.job.output = some (row.2.job.derivation, row.2.artifact) := by
  obtain ⟨_, _, _, _, ⟨_, got, _⟩, _⟩ := (Assembly.winners built a rows).mp selected
  rw [got] at read; obtain ⟨base, _, _, _, position, allJobs⟩ := full_inventory m direct storage served read
  rw [← got] at base; obtain ⟨_, _, _, _, _, _, cited⟩ := winner m direct storage served base built selected
  exact fun row member => let ⟨bytes, job, pos, parsed, picked⟩ := cited row member
    let name := position _ _ _ _ pos parsed
    ⟨bytes, job, pos, parsed, name, (allJobs _ _).mpr ⟨_, bytes, name, pos, parsed⟩, picked⟩
private theorem preview_job {J : Type} [DecidableEq J] {m : Manifest} {p : Preview ByteArray J}
    {decode : ByteArray → Option (Path × Option J)} {snap : Remote.PageHistory.Snapshot}
    {name : Path} {job : J} {bytes : ByteArray} {index : Nat} {output : String}
    (agree : matchesInventory p.binding snap.source (names m) (p.jobs.map fun (n, j) => (n, some j))
      (inventory m (fun bs => (decode bs).getD ([], none)) snap.rows))
    (atRow : snap.rows[index]? = some bytes) (decoded : decode bytes = some (name, some job))
    (selected : m.selection.lookup name = some output) : p.jobs.lookup name = some job := by
  obtain ⟨_, _, distinct, _, _, same⟩ := (matchesInventory_iff ..).mp agree
  obtain ⟨_, _, eq, _⟩ := List.lookup_eq_some_iff.mp selected
  have hit := (same name (some job)).mp (List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨bytes, List.mem_of_getElem? atRow, by simp [decoded]⟩, by simp [names, eq]⟩)
  exact Assembly.lookup_member (by simpa [Function.comp_def] using distinct) (by simpa using hit)
public theorem delivered {J M Submission : Type} [DecidableEq J] [DecidableEq M] {m : Manifest} {p : Preview ByteArray J}
    {decode : ByteArray → Option (Path × Option J)} {direct : J → String → Option (String × String)} {success : ByteArray}
    {encode : Source → ByteArray} {producer : String} {epoch : Nat} {id : JournalAuthority.Id}
    {handle : JournalAuthority.Reader id} {run : JobsetRunRegistry.Run Submission ByteArray}
    {state : AuthorityPromotion.State Entry} {limit fuel : Nat} {s t : Hydra.WP.World}
    {snap : Remote.PageHistory.Snapshot} {o : Observations} {check : Joint.Check} {cut revision : String × Nat}
    {input : Assembly} {lookup : Read} {entries : List (Attempt × List (Path × Receipt))} {a : Attempt}
    {rows : List (Path × Receipt)} {origin received : List (String × M × List String)} {root : String}
    (storage : ∀ offset u v page, handle.reader.readPage run.attempt offset limit u = .ok (.page page) v → CoveredPage state page)
    (served : state.CanServe epoch (Remote.PageHistory.log run.attempt snap))
    (read : readSeal m p decode direct success encode run producer epoch handle limit fuel s = .ok (lookup a) t)
    (built : Assembly.validate m o check cut lookup revision input = some entries) (selected : (a, rows) ∈ entries)
    (table : input.receiver.objects = Assembly.objects received) (copy : matchesCopy m.destination input.receiver.cut root origin received) :
    cut = (id.val, state.writer.epoch) ∧ a = (producer, run.attempt.invocation.toNat, run.attempt.number.toNat) ∧
    (m.candidates.lookup a).map Prod.fst = some (o.scan a).source ∧ p.binding = run.binding ∧
    encode (o.scan a).source = run.binding ∧ snap.source = run.binding ∧ snap.outcome = some success ∧ rows.map Prod.fst = names m ∧
    (∀ other ∈ Joint.candidates m o (confirmed o check cut lookup), ((policy m o).expected other.1).2 ≤ ((policy m o).expected a).2) ∧
    input.receiver.cut = m.destination ∧ Assembly.Usable input.receiver rows ∧
    ∀ row ∈ rows, row.2 ∈ input.receipts ∧ ∃ bytes job value deps,
      snap.rows[row.2.job.ordinal]? = some bytes ∧ decode bytes = some (row.1, some job) ∧
      p.jobs.lookup row.1 = some job ∧ m.selection.lookup row.1 = some row.2.job.output ∧
      direct job row.2.job.output = some (row.2.job.derivation, row.2.artifact) ∧
      origin.lookup row.2.artifact = some (value, deps) ∧ received.lookup row.2.artifact = some (value, deps) ∧
      input.receiver.objects.lookup row.2.artifact = some deps := by
  obtain ⟨bound, key, candidate, encoded, source, done, cited⟩ := winner m direct storage served read built selected
  obtain ⟨_, _, _, order, ⟨_, found, _⟩, _⟩ := (Assembly.winners built a rows).mp selected
  rw [found] at read; obtain ⟨_, _, _, _, _, binding, _, _, _, _, agree, _⟩ := complete m direct storage served read
  obtain ⟨dest, issued, usable⟩ := Assembly.at_receiver built selected
  refine ⟨bound, key, candidate, binding, encoded, source, done, by rw [← order]; simp [Joint.rows, Function.comp_def],
    fun other mem => by rw [(Assembly.observed built).2] at selected
                        exact of_decide_eq_true (List.all_eq_true.mp (List.mem_filter.mp selected).2 other mem),
    dest, usable, fun row member => ?_⟩
  obtain ⟨bytes, job, pos, parsed, output, decl⟩ := cited row member
  obtain ⟨_, roots, available, _⟩ := (AddressedClosure.usable_iff_exists_closed_subset ..).mp usable
  obtain ⟨value, deps, first, second, refs⟩ := Assembly.metadata table copy (available (roots ⟨row, member, rfl⟩))
  exact ⟨issued row member, bytes, job, value, deps, pos, parsed, preview_job agree pos parsed output,
    output, decl, first, second, refs⟩

end Replay
end
end Hydra.Controller.StandingEvaluation.Release
