module

public import Hydra.Denotation.EvaluationIngestion
import all Hydra.Denotation.EvaluationIngestion
public import Std.Data.HashMap.Lemmas

/-!
A receiver can use stable report positions and a terminal count to account for reordering
within one evaluation. The adapter admits reports attributed to that invocation and
retains one authentic marker. The marker gives the producer's final count and any scope
it certifies. Delivery completeness checks receipt alone.
-/

namespace Hydra.Evaluator.ReportStream

open Hydra.Evaluation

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
  positions : Std.HashMap Nat (Name × Except Diagnostic Job)
  /-- All received reports for a given name agree on its answer. -/
  agreesByName : ∀ (left right : Nat) name first second,
    positions[left]? = some (name, first) →
    positions[right]? = some (name, second) → first = second

namespace Reports

variable {Id Key Provenance Name Job Diagnostic Terminal : Type*}

/-- The inbox before receiving any reports. -/
public def empty : Reports Name Job Diagnostic where
  positions := ∅
  agreesByName := by simp

/-- The unique answer at a reported name. -/
public noncomputable def report (reports : Reports Name Job Diagnostic) (name : Name) :
    Option (Except Diagnostic Job) := by
  classical
  exact if received : ∃ answer, ∃ position : Nat, reports.positions[position]? = some (name, answer)
    then some (Classical.choose received)
    else none

/-- A projected answer corresponds to a received report at some position. -/
public theorem report_eq_some_iff (reports : Reports Name Job Diagnostic) (name : Name)
    (answer : Except Diagnostic Job) :
    reports.report name = some answer ↔
      ∃ position : Nat, reports.positions[position]? = some (name, answer) := by
  classical
  by_cases received : ∃ answer, ∃ position : Nat, reports.positions[position]? = some (name, answer)
  · obtain ⟨position, recorded⟩ := Classical.choose_spec received
    simp only [report, dite_eq_left received, Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨position, recorded⟩
    · rintro ⟨other, prior⟩
      exact reports.agreesByName position other name _ _ recorded prior
  · constructor
    · simp [report, received]
    · intro recorded
      exact (received ⟨answer, recorded⟩).elim

/-- Record a previously unseen position with a compatible answer. The caller passes the
report count once it has the marker. An occupied or out-of-range position leaves the
inbox unchanged. A conflicting answer for a previously reported name leaves the new
position unaccounted for. -/
public noncomputable def receive (reports : Reports Name Job Diagnostic) (bound : Option Nat)
    (position : Nat) (name : Name) (answer : Except Diagnostic Job) : Reports Name Job Diagnostic := by
  classical
  exact if fresh : bound.all (fun count => decide (position < count)) ∧
      reports.positions[position]? = none ∧
      (∀ (other : Nat) prior, reports.positions[other]? = some (name, prior) → prior = answer) then
    { positions := reports.positions.insert position (name, answer)
      agreesByName := by
        intro left right observedName first second leftReport rightReport
        simp only [Std.HashMap.getElem?_insert, beq_iff_eq] at leftReport rightReport
        split at leftReport <;> split at rightReport
        · exact congrArg Prod.snd (Option.some.inj (leftReport.symm.trans rightReport))
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj leftReport)
          exact (fresh.2.2 right second rightReport).symm
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj rightReport)
          exact fresh.2.2 left first leftReport
        · exact reports.agreesByName left right observedName first second leftReport rightReport }
  else reports

/-- A fresh compatible report accounts for its own position. -/
public theorem receive_fresh (reports : Reports Name Job Diagnostic) (bound : Option Nat)
    (position : Nat) (name : Name) (answer : Except Diagnostic Job)
    (inRange : bound.all (fun count => decide (position < count)))
    (vacant : reports.positions[position]? = none)
    (compatible : ∀ (other : Nat) prior, reports.positions[other]? = some (name, prior) → prior = answer) :
    (reports.receive bound position name answer).positions[position]? = some (name, answer) := by
  classical
  have fresh : bound.all (fun count => decide (position < count)) ∧
      reports.positions[position]? = none ∧
      (∀ (other : Nat) prior, reports.positions[other]? = some (name, prior) → prior = answer) :=
    ⟨inRange, vacant, compatible⟩
  simp only [receive, dite_eq_left fresh, Std.HashMap.getElem?_insert_self]

/-- A delivery affects only its own position. -/
public theorem receive_other (reports : Reports Name Job Diagnostic) (bound : Option Nat)
    (position other : Nat) (name : Name) (answer : Except Diagnostic Job)
    (different : position ≠ other) :
    (reports.receive bound position name answer).positions[other]? = reports.positions[other]? := by
  classical
  unfold receive
  split
  · simp [Std.HashMap.getElem?_insert, different]
  · rfl

/-- Receipt never overwrites an occupied position. The same law covers replay and
conflicting deliveries at that position. -/
public theorem receive_occupied (reports : Reports Name Job Diagnostic) (bound : Option Nat) (position : Nat)
    (record : Name × Except Diagnostic Job) (recorded : reports.positions[position]? = some record)
    (name : Name) (answer : Except Diagnostic Job) :
    reports.receive bound position name answer = reports := by
  classical
  simp [receive, recorded]

/-- Replaying a previously received report preserves the inbox. -/
public theorem receive_replay (reports : Reports Name Job Diagnostic) (bound : Option Nat) (position : Nat)
    (name : Name) (answer : Except Diagnostic Job)
    (recorded : reports.positions[position]? = some (name, answer)) :
    reports.receive bound position name answer = reports :=
  reports.receive_occupied bound position (name, answer) recorded name answer

/-- Receipt accounts for exactly the report positions declared by the producer. -/
public def Complete (reports : Reports Name Job Diagnostic) (reportCount : Nat) : Prop :=
  (∀ position : Fin reportCount, (reports.positions[position.val]?).isSome) ∧
    reports.positions.keys.all (fun position => decide (position < reportCount))

private instance (reports : Reports Name Job Diagnostic) (reportCount : Nat) :
    Decidable (reports.Complete reportCount) := by
  unfold Complete
  infer_instance

/-- The domain of a complete inbox is exactly the producer's half-open range. -/
public theorem complete_iff (reports : Reports Name Job Diagnostic) (reportCount : Nat) :
    reports.Complete reportCount ↔
      ∀ position : Nat, (reports.positions[position]?).isSome ↔ position < reportCount := by
  constructor
  · intro ⟨covered, bounded⟩ position
    refine ⟨fun recorded => ?_, fun within => covered ⟨position, within⟩⟩
    have memMap := Std.HashMap.isSome_getElem?_iff_mem.mp recorded
    have memKeys := Std.HashMap.mem_keys.mpr memMap
    simpa using (List.all_eq_true.mp bounded) position memKeys
  · intro exactDomain
    refine ⟨fun position => (exactDomain position).mpr position.isLt, List.all_eq_true.mpr ?_⟩
    intro position memKeys
    simpa using (exactDomain position).mp
      (Std.HashMap.isSome_getElem?_iff_mem.mpr (Std.HashMap.mem_keys.mp memKeys))

/-- Once a marker can seal discovery, further receipt under that marker preserves the inbox.
An in-range position is already occupied, and an out-of-range report cannot enter. -/
public theorem receive_after_complete (reports : Reports Name Job Diagnostic) (bound : Nat)
    (complete : reports.Complete bound) (position : Nat) (name : Name) (answer : Except Diagnostic Job) :
    reports.receive (some bound) position name answer = reports := by
  by_cases inRange : position < bound
  · obtain ⟨record, recorded⟩ := Option.isSome_iff_exists.mp
      ((reports.complete_iff bound).mp complete position |>.mpr inRange)
    exact reports.receive_occupied (some bound) position record recorded name answer
  · classical
    simp [receive, inRange]

private noncomputable def openPrefix (reports : Reports Name Job Diagnostic)
    (source : InputObservation Id Key Provenance) :
    Prefix Id Key Provenance Name Job Diagnostic Terminal :=
  ⟨source, reports.report, .open⟩

/-- A terminal marker can seal discovery once all its report positions are present.
Received reports are visible throughout discovery. -/
public noncomputable def project (reports : Reports Name Job Diagnostic)
    (source : InputObservation Id Key Provenance) (marker : Option (EndMarker Name Terminal)) :
    Prefix Id Key Provenance Name Job Diagnostic Terminal :=
  match marker with
  | none => openPrefix reports source
  | some endMarker =>
    if reports.Complete endMarker.reportCount then
      (openPrefix reports source).finish endMarker.terminal endMarker.certificate
    else openPrefix reports source

/-- The marker and delivery completeness have no effect on observations of received reports. -/
public theorem project_report (reports : Reports Name Job Diagnostic)
    (source : InputObservation Id Key Provenance) (marker : Option (EndMarker Name Terminal)) :
    (reports.project source marker).report = reports.report := by
  cases marker with
  | none => rfl
  | some endMarker =>
    by_cases complete : reports.Complete endMarker.reportCount <;>
      simp [project, complete, Prefix.finish, openPrefix]

/-- Matching received positions give the same discovery prefix for a fixed source and marker,
regardless of how the reports arrived. -/
public theorem project_eq_of_positions (left right : Reports Name Job Diagnostic)
    (agree : ∀ position : Nat, left.positions[position]? = right.positions[position]?)
    (source : InputObservation Id Key Provenance) (marker : Option (EndMarker Name Terminal)) :
    left.project source marker = right.project source marker := by
  have reportsAgree : left.report = right.report := by
    funext name
    apply Option.ext
    intro answer
    simp only [report_eq_some_iff, agree]
  cases marker with
  | none => simp [project, openPrefix, reportsAgree]
  | some endMarker =>
    have completeAgree : left.Complete endMarker.reportCount ↔ right.Complete endMarker.reportCount := by
      simp only [complete_iff, agree]
    by_cases complete : left.Complete endMarker.reportCount
    · simp [project, openPrefix, reportsAgree, complete, completeAgree.mp complete]
    · simp [project, openPrefix, reportsAgree, complete, mt completeAgree.mpr complete]

/-- A received job is observable before the terminal marker and across any delivery gaps. -/
public theorem lookup_present_of_received (reports : Reports Name Job Diagnostic)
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
public theorem lookup_absent_iff (reports : Reports Name Job Diagnostic)
    (source : InputObservation Id Key Provenance) (marker : EndMarker Name Terminal) (name : Name) :
    (reports.project source (some marker)).discovery.lookup name = .absent ↔
      reports.Complete marker.reportCount ∧ reports.report name = none ∧
        name ∈ marker.certificate.getD ∅ := by
  by_cases complete : reports.Complete marker.reportCount
  · simpa [project, complete, openPrefix] using
      (openPrefix reports source).finish_lookup_absent_iff marker.terminal marker.certificate rfl name
  · have empty : name ∉ (∅ : Set Name) := id
    simp [project, complete, Discovery.lookup_absent_iff, Prefix.discovery, openPrefix, Phase.coverage, empty]

/-- A terminal marker arriving ahead of a declared report cannot establish absence. -/
public theorem lookup_not_absent_of_gap (reports : Reports Name Job Diagnostic)
    (source : InputObservation Id Key Provenance) (marker : EndMarker Name Terminal)
    (position : Fin marker.reportCount) (missing : reports.positions[position.val]? = none)
    (name : Name) : (reports.project source (some marker)).discovery.lookup name ≠ .absent := by
  intro absent
  have complete := ((reports.lookup_absent_iff source marker name).mp absent).1
  simpa [missing] using complete.1 position

/-- A marker inconsistent with an already received position cannot establish absence. -/
public theorem lookup_not_absent_of_out_of_range (reports : Reports Name Job Diagnostic)
    (source : InputObservation Id Key Provenance) (marker : EndMarker Name Terminal)
    (position : Nat) (outOfRange : ¬position < marker.reportCount)
    (observed : (reports.positions[position]?).isSome) (name : Name) :
    (reports.project source (some marker)).discovery.lookup name ≠ .absent := by
  intro absent
  have complete := ((reports.lookup_absent_iff source marker name).mp absent).1
  exact outOfRange (((reports.complete_iff marker.reportCount).mp complete position).mp observed)

/-- Delivery with the retained marker preserves the sealed projection. -/
public theorem project_after_complete (reports : Reports Name Job Diagnostic)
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
  let empty : Reports Bool Unit Unit := Reports.empty
  let inbox := empty.receive none 1 true (.ok ())
  let source : InputObservation Unit Unit Unit := ⟨(), (), ()⟩
  let marker : EndMarker Bool Unit := ⟨2, (), some Set.univ⟩
  change (inbox.project source (some marker)).discovery.lookup true = .present () ∧
    (inbox.project source (some marker)).discovery.lookup false ≠ .absent
  have jobReceived : inbox.positions[1]? = some (true, .ok ()) :=
    empty.receive_fresh none 1 true (.ok ()) rfl (by simp [empty, Reports.empty])
      (by simp [empty, Reports.empty])
  have zeroMissing : inbox.positions[0]? = none := by
    change (empty.receive none 1 true (.ok ())).positions[0]? = none
    rw [empty.receive_other none 1 0 true (.ok ()) (by decide)]
    simp [empty, Reports.empty]
  exact ⟨inbox.lookup_present_of_received source (some marker) 1 true () jobReceived,
    inbox.lookup_not_absent_of_gap source marker ⟨0, by decide⟩ zeroMissing false⟩

end Hydra.Evaluator.ReportStream
