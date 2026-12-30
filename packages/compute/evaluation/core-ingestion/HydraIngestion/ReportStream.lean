module

public import HydraIngestion.EvaluationIngestion
import all HydraIngestion.EvaluationIngestion
public import Std.Data.ExtTreeMap.Lemmas

/-!
A receiver can use stable report positions and a terminal count to account for reordering
within one evaluation. The adapter admits reports attributed to that invocation and
retains one authentic marker. The marker gives the producer's final count and any scope
it certifies. Delivery completeness checks receipt alone.
-/

namespace Hydra.Evaluator.ReportStream

open Hydra.Evaluation

public scoped instance {ε α : Type*} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => .isFalse nofun
  | .error _, .ok _ => .isFalse nofun

/-- The terminal observation and exclusive upper bound on the producer's report positions. -/
public structure EndMarker (Name Terminal : Type*) where
  /-- The exclusive upper bound on report positions in this invocation. -/
  reportCount : Nat
  /-- The outcome observed when evaluation terminated. -/
  terminal : Terminal
  /-- The scope within which an unreported name establishes absence after complete delivery. -/
  certificate : Option (Set Name)

/-- The reports received for one invocation, allowing gaps in their position domain.
The invocation assigns a single answer to each reported name. -/
public structure Reports (Name Job Diagnostic : Type*) where
  /-- The name and answer received at each accounted-for position. -/
  positions : Std.ExtTreeMap Nat (Name × Except Diagnostic Job)
  /-- All received reports for a given name agree on its answer. -/
  agreesByName : ∀ (left right : Nat) name first second,
    positions[left]? = some (name, first) →
    positions[right]? = some (name, second) → first = second

namespace Reports

variable {Id Key Provenance Name Job Diagnostic Terminal : Type*}

/-- The inbox before receiving any reports. -/
@[expose] public def empty : Reports Name Job Diagnostic where
  positions := ∅
  agreesByName := by simp

/-- The unique answer at a reported name. An empty inbox needs no traversal;
otherwise stop at the first matching position. -/
@[expose] public def report [DecidableEq Name] (reports : Reports Name Job Diagnostic) (name : Name) :
    Option (Except Diagnostic Job) :=
  if reports.positions.isEmpty then none else
    forIn (m := _root_.Id) reports.positions none fun (_, n, ans) _ =>
      if n = name then .done (some ans) else .yield none

/-- A projected answer corresponds to a received report at some position. -/
public theorem report_eq_some_iff [DecidableEq Name] (reports : Reports Name Job Diagnostic)
    (name : Name) (answer : Except Diagnostic Job) :
    reports.report name = some answer ↔
      ∃ position : Nat, reports.positions[position]? = some (name, answer) := by
  rw [report]
  split
  · rename_i empty
    simp [Std.ExtTreeMap.isEmpty_iff.mp empty]
  rw [Std.ExtTreeMap.forIn_eq_forIn_toList]
  simp only [← Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
  generalize rows : reports.positions.toList = xs
  have sub : xs ⊆ reports.positions.toList := rows ▸ List.Subset.refl _
  clear rows
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨i, n, a⟩ := x
    rw [List.forIn_cons]
    by_cases same : n = name
    · subst n
      simp only [ite_true]
      change some a = some answer ↔ _
      refine ⟨fun eq => ⟨i, by cases eq; exact .head _⟩, ?_⟩
      rintro ⟨j, mem⟩
      exact congrArg some (reports.agreesByName i j name a answer
        (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (sub (.head _)))
        (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (sub mem)))
    · simp only [same, ↓reduceIte, List.mem_cons, Prod.mk.injEq, Ne.symm same, false_and,
        and_false, false_or]
      exact ih (List.cons_subset.mp sub).2

/-- The initial inbox has no visible answers. -/
@[simp] public theorem report_empty [DecidableEq Name] (name : Name) :
    (empty : Reports Name Job Diagnostic).report name = none := by
  simp [report, empty]

private theorem all_compatible_iff [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (reports : Reports Name Job Diagnostic) (name : Name) (answer : Except Diagnostic Job) :
    ((reports.report name).all fun prior => decide (prior = answer)) ↔
      ∀ (other : Nat) prior, reports.positions[other]? = some (name, prior) → prior = answer := by
  simp only [Option.all_eq_true, decide_eq_true_eq, report_eq_some_iff, forall_exists_index]
  exact forall_comm

/-- Record a previously unseen position with a compatible answer. The caller passes the
report count once it has the marker. An occupied or out-of-range position leaves the
inbox unchanged. A conflicting answer for a previously reported name leaves the new
position unaccounted for. -/
public def receive [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (reports : Reports Name Job Diagnostic) (bound : Option Nat)
    (position : Nat) (name : Name) (answer : Except Diagnostic Job) : Reports Name Job Diagnostic :=
  if fresh : bound.all (fun count => decide (position < count)) ∧
      reports.positions[position]? = none ∧
      (reports.report name).all (fun prior => decide (prior = answer)) then
    { positions := reports.positions.insert position (name, answer)
      agreesByName := by
        have compatible := (reports.all_compatible_iff name answer).mp fresh.2.2
        intro left right observedName first second leftReport rightReport
        simp only [Std.ExtTreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq] at leftReport rightReport
        split at leftReport <;> split at rightReport
        · exact congrArg Prod.snd (Option.some.inj (leftReport.symm.trans rightReport))
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj leftReport)
          exact (compatible right second rightReport).symm
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj rightReport)
          exact compatible left first leftReport
        · exact reports.agreesByName left right observedName first second leftReport rightReport }
  else reports

/-- A fresh compatible report accounts for its own position. -/
public theorem receive_fresh [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (reports : Reports Name Job Diagnostic) (bound : Option Nat)
    (position : Nat) (name : Name) (answer : Except Diagnostic Job)
    (inRange : bound.all (fun count => decide (position < count)))
    (vacant : reports.positions[position]? = none)
    (compatible : ∀ (other : Nat) prior, reports.positions[other]? = some (name, prior) → prior = answer) :
    (reports.receive bound position name answer).positions[position]? = some (name, answer) := by
  have fresh := And.intro inRange (And.intro vacant ((reports.all_compatible_iff name answer).mpr compatible))
  simp only [receive, dite_eq_left fresh, Std.ExtTreeMap.getElem?_insert_self]

/-- A delivery affects only its own position. -/
public theorem receive_other [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (reports : Reports Name Job Diagnostic) (bound : Option Nat)
    (position other : Nat) (name : Name) (answer : Except Diagnostic Job)
    (different : position ≠ other) :
    (reports.receive bound position name answer).positions[other]? = reports.positions[other]? := by
  unfold receive
  split
  · simp [Std.ExtTreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq, different]
  · rfl

/-- Receipt never overwrites an occupied position. The same law covers replay and
conflicting deliveries at that position. -/
public theorem receive_occupied [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (reports : Reports Name Job Diagnostic) (bound : Option Nat) (position : Nat)
    (record : Name × Except Diagnostic Job) (recorded : reports.positions[position]? = some record)
    (name : Name) (answer : Except Diagnostic Job) :
    reports.receive bound position name answer = reports := by
  simp [receive, recorded]

/-- Replaying a previously received report preserves the inbox. -/
public theorem receive_replay [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (reports : Reports Name Job Diagnostic) (bound : Option Nat) (position : Nat)
    (name : Name) (answer : Except Diagnostic Job)
    (recorded : reports.positions[position]? = some (name, answer)) :
    reports.receive bound position name answer = reports :=
  reports.receive_occupied bound position (name, answer) recorded name answer

/-- Exactly the declared positions: the cached size counts distinct ordinals,
and a bound on the greatest excludes extras that could mask gaps. -/
public def Complete (reports : Reports Name Job Diagnostic) (reportCount : Nat) : Prop :=
  reports.positions.size = reportCount ∧
    reports.positions.maxKey?.all (fun i => decide (i < reportCount))

private instance (reports : Reports Name Job Diagnostic) (reportCount : Nat) :
    Decidable (reports.Complete reportCount) := by
  unfold Complete
  infer_instance

/-- The domain of a complete inbox is exactly the producer's half-open range. -/
public theorem complete_iff (reports : Reports Name Job Diagnostic) (reportCount : Nat) :
    reports.Complete reportCount ↔
      ∀ position : Nat, (reports.positions[position]?).isSome ↔ position < reportCount := by
  let t := reports.positions
  simp only [Complete, Option.all_eq_true, decide_eq_true_eq, Std.ExtTreeMap.isSome_getElem?_iff_mem]
  constructor
  · rintro ⟨size, bounded⟩ i
    have inside {k} (mem : k ∈ t) : k < reportCount := by
      have maxKey := Option.eq_some_of_isSome (Std.ExtTreeMap.isSome_maxKey?_of_mem mem)
      have le := (Std.ExtTreeMap.maxKey?_eq_some_iff_mem_and_forall.mp maxKey).2 k mem
      exact Nat.lt_of_le_of_lt (Nat.isLE_compare.mp le) (bounded _ maxKey)
    refine ⟨inside, fun lt => ?_⟩
    -- A missing ordinal would yield n+1 distinct elements in a range of length n.
    by_contra missing
    have distinct : (i :: t.keys).Nodup := List.nodup_cons.mpr ⟨by simpa using missing, t.nodup_keys⟩
    have sub : i :: t.keys ⊆ List.range reportCount := List.cons_subset.mpr
      ⟨List.mem_range.mpr lt, fun _ m => List.mem_range.mpr (inside (Std.ExtTreeMap.mem_keys.mp m))⟩
    exact Nat.not_succ_le_self reportCount (by simpa [t, size] using distinct.length_le_of_subset sub)
  · intro exactDomain
    have perm : t.keys.Perm (List.range reportCount) :=
      (List.perm_ext_iff_of_nodup t.nodup_keys List.nodup_range).mpr fun i => by
        simpa using exactDomain i
    exact ⟨by simpa using perm.length_eq, fun i h => (exactDomain i).mp (Std.ExtTreeMap.maxKey?_mem h)⟩

/-- Once a marker can seal discovery, further receipt under that marker preserves the inbox.
An in-range position is already occupied, and an out-of-range report cannot enter. -/
public theorem receive_after_complete [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (reports : Reports Name Job Diagnostic) (bound : Nat)
    (complete : reports.Complete bound) (position : Nat) (name : Name) (answer : Except Diagnostic Job) :
    reports.receive (some bound) position name answer = reports := by
  by_cases inRange : position < bound
  · obtain ⟨record, recorded⟩ := Option.isSome_iff_exists.mp
      ((reports.complete_iff bound).mp complete position |>.mpr inRange)
    exact reports.receive_occupied (some bound) position record recorded name answer
  · simp [receive, inRange]

private def readyMarker (reports : Reports Name Job Diagnostic) (marker : Option (EndMarker Name Terminal)) :
    Option (EndMarker Name Terminal) :=
  marker.filter fun m => decide (reports.Complete m.reportCount)

/-- A terminal marker can seal discovery once all its report positions are present.
Received reports are visible throughout discovery. -/
public def project [DecidableEq Name] (reports : Reports Name Job Diagnostic)
    (source : InputObservation Id Key Provenance) (marker : Option (EndMarker Name Terminal)) :
    Prefix Id Key Provenance Name Job Diagnostic Terminal :=
  ⟨source, reports.report, match reports.readyMarker marker with
    | none => .open
    | some m => .sealed m.terminal m.certificate⟩

/-- The marker and delivery completeness have no effect on observations of received reports. -/
public theorem project_report [DecidableEq Name] (reports : Reports Name Job Diagnostic)
    (source : InputObservation Id Key Provenance) (marker : Option (EndMarker Name Terminal)) :
    (reports.project source marker).report = reports.report := by rfl

/-- Matching received positions give the same discovery prefix for a fixed source and marker,
regardless of how the reports arrived. -/
public theorem project_eq_of_positions [DecidableEq Name] (left right : Reports Name Job Diagnostic)
    (agree : ∀ position : Nat, left.positions[position]? = right.positions[position]?)
    (source : InputObservation Id Key Provenance) (marker : Option (EndMarker Name Terminal)) :
    left.project source marker = right.project source marker := by
  have same : left = right := by
    cases left; cases right; congr; exact Std.ExtTreeMap.ext_getElem? agree
  rw [same]

/-- A received job is observable before the terminal marker and across any delivery gaps. -/
public theorem lookup_present_of_received [DecidableEq Name] (reports : Reports Name Job Diagnostic)
    (source : InputObservation Id Key Provenance) (marker : Option (EndMarker Name Terminal))
    (position : Nat) (name : Name) (job : Job)
    (received : reports.positions[position]? = some (name, .ok job)) :
    (reports.project source marker).discovery.lookup name = .present job := by
  apply (Discovery.lookup_present_iff _ _ _).mpr
  change (reports.project source marker).report name = some (.ok job)
  rw [project_report]
  exact (reports.report_eq_some_iff name (.ok job)).mpr ⟨position, received⟩

/-- With a terminal marker, absence requires every declared report position to have arrived,
an unreported name, and membership in the supplied coverage certificate. -/
public theorem lookup_absent_iff [DecidableEq Name] (reports : Reports Name Job Diagnostic)
    (source : InputObservation Id Key Provenance) (marker : EndMarker Name Terminal) (name : Name) :
    (reports.project source (some marker)).discovery.lookup name = .absent ↔
      reports.Complete marker.reportCount ∧ reports.report name = none ∧
        name ∈ marker.certificate.getD ∅ := by
  rw [Discovery.lookup_absent_iff]
  have empty : name ∉ (∅ : Set Name) := id
  by_cases complete : reports.Complete marker.reportCount <;>
    simp [project, readyMarker, Option.filter_some, complete, Prefix.discovery, Phase.coverage, empty]

/-- A terminal marker arriving ahead of a declared report cannot establish absence. -/
public theorem lookup_not_absent_of_gap [DecidableEq Name] (reports : Reports Name Job Diagnostic)
    (source : InputObservation Id Key Provenance) (marker : EndMarker Name Terminal)
    (position : Fin marker.reportCount) (missing : reports.positions[position.val]? = none)
    (name : Name) : (reports.project source (some marker)).discovery.lookup name ≠ .absent := by
  intro absent
  have complete := ((reports.lookup_absent_iff source marker name).mp absent).1
  simpa [missing] using ((reports.complete_iff _).mp complete position.val).mpr position.isLt

/-- A marker inconsistent with an already received position cannot establish absence. -/
public theorem lookup_not_absent_of_out_of_range [DecidableEq Name] (reports : Reports Name Job Diagnostic)
    (source : InputObservation Id Key Provenance) (marker : EndMarker Name Terminal)
    (position : Nat) (outOfRange : ¬position < marker.reportCount)
    (observed : (reports.positions[position]?).isSome) (name : Name) :
    (reports.project source (some marker)).discovery.lookup name ≠ .absent := by
  intro absent
  have complete := ((reports.lookup_absent_iff source marker name).mp absent).1
  exact outOfRange (((reports.complete_iff marker.reportCount).mp complete position).mp observed)

/-- Delivery with the retained marker preserves the sealed projection. -/
public theorem project_after_complete [DecidableEq Name] [DecidableEq Job] [DecidableEq Diagnostic]
    (reports : Reports Name Job Diagnostic)
    (source : InputObservation Id Key Provenance) (marker : EndMarker Name Terminal)
    (complete : reports.Complete marker.reportCount)
    (position : Nat) (name : Name) (answer : Except Diagnostic Job) :
    (reports.receive (some marker.reportCount) position name answer).project source (some marker) =
      reports.project source (some marker) := by
  rw [reports.receive_after_complete marker.reportCount complete]

end Reports

/-- With position one received and position zero delayed, the available job can be
observed while a query about the delayed job still cannot be answered with absence. -/
public theorem terminal_before_report_example :
    let inbox := (Reports.empty : Reports Bool Unit Unit).receive none 1 true (.ok ())
    let source : InputObservation Unit Unit Unit := ⟨(), (), ()⟩
    let marker : EndMarker Bool Unit := ⟨2, (), some Set.univ⟩
    (inbox.project source (some marker)).discovery.lookup true = .present () ∧
      (inbox.project source (some marker)).discovery.lookup false ≠ .absent := by
  intro inbox source marker
  have received : inbox.positions[1]? = some (true, .ok ()) :=
    Reports.receive_fresh _ _ _ _ _ rfl (by simp [Reports.empty]) (by simp [Reports.empty])
  have missing : inbox.positions[0]? = none := by
    unfold inbox
    rw [Reports.receive_other _ _ _ _ _ _ (by decide)]
    simp [Reports.empty]
  exact ⟨inbox.lookup_present_of_received source (some marker) 1 true () received,
    inbox.lookup_not_absent_of_gap source marker ⟨0, by decide⟩ missing false⟩

end Hydra.Evaluator.ReportStream
