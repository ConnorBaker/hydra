module

public import HydraStoreApi.Evaluation
public import Mathlib.Logic.Function.Basic

/-! Accept reports belonging to one evaluation while its discovery is in progress. -/

namespace Hydra.Evaluation

/-- Whether the evaluation can still accept reports. A sealed evaluation records
the terminal observation and any independently supplied coverage certificate. -/
public inductive Phase (Name Terminal : Type*) where
  | open
  | sealed (terminal : Terminal) (certificate : Option (Set Name))

/-- The disposition of offering a report for one name. -/
public inductive OfferDisposition where
  | inserted
  | duplicate
  | conflict
  | closed
  deriving DecidableEq

namespace Phase

variable {Name Terminal Answer : Type*}

/-- The names whose missing reports establish absence in this phase. -/
@[expose] public def coverage : Phase Name Terminal → Set Name
  | .open => ∅
  | .sealed _ certificate => certificate.getD ∅

/-- Classify an incoming answer given the accepted answer for that name. -/
@[expose] public def offerDisposition [DecidableEq Answer] (phase : Phase Name Terminal)
    (previous : Option Answer) (answer : Answer) : OfferDisposition :=
  match phase with
  | .sealed _ _ => .closed
  | .open =>
    match previous with
    | none => .inserted
    | some accepted => if accepted = answer then .duplicate else .conflict

/-- Record the first terminal observation and its supplied certificate. -/
@[expose] public def finish (phase : Phase Name Terminal) (terminal : Terminal)
    (certificate : Option (Set Name)) : Phase Name Terminal :=
  match phase with
  | .open => .sealed terminal certificate
  | .sealed _ _ => phase

end Phase

/-- The source, accepted reports, and phase of one evaluation. -/
public structure Prefix (Id Key Provenance Name Job Diagnostic Terminal : Type*) where
  /-- The input observation that initiated discovery. -/
  source : InputObservation Id Key Provenance
  /-- The accepted answer for each reported name. -/
  report : Name → Option (Except Diagnostic Job)
  /-- Whether discovery remains open and any terminal coverage certificate. -/
  phase : Phase Name Terminal

namespace Prefix

variable {Id Key Provenance Name Job Diagnostic Terminal : Type*}

/-- Begin an open discovery for a fixed input observation. -/
@[expose] public def initial (source : InputObservation Id Key Provenance) :
    Prefix Id Key Provenance Name Job Diagnostic Terminal :=
  ⟨source, fun _ => none, .open⟩

/-- Interpret the currently established answers and coverage. -/
@[expose] public def discovery (state : Prefix Id Key Provenance Name Job Diagnostic Terminal) :
    Discovery Name Job Diagnostic :=
  ⟨state.report, state.phase.coverage⟩

/-- Interpret the discoveries together with their original source. -/
@[expose] public def result (state : Prefix Id Key Provenance Name Job Diagnostic Terminal) :
    Result Id Key Provenance Name Job Diagnostic :=
  ⟨state.source, state.discovery⟩

/-- Accept a report at a fresh name in an open discovery. The caller supplies an
answer belonging to this evaluation. A duplicate, a conflict, or an offer
after termination leaves the prefix unchanged. -/
@[expose] public def offer [DecidableEq Name] [DecidableEq (Except Diagnostic Job)]
    (state : Prefix Id Key Provenance Name Job Diagnostic Terminal) (name : Name)
    (answer : Except Diagnostic Job) :
    OfferDisposition × Prefix Id Key Provenance Name Job Diagnostic Terminal :=
  let disposition := state.phase.offerDisposition (state.report name) answer
  (disposition, if disposition = .inserted then
    { state with report := Function.update state.report name (some answer) }
  else state)

/-- Seal the evaluation. The caller supplies any scope for which it has
established coverage. The terminal observation by itself leaves coverage empty. -/
@[expose] public def finish (state : Prefix Id Key Provenance Name Job Diagnostic Terminal)
    (terminal : Terminal) (certificate : Option (Set Name) := none) :
    Prefix Id Key Provenance Name Job Diagnostic Terminal :=
  { state with phase := state.phase.finish terminal certificate }

section Offer

variable [DecidableEq Name] [DecidableEq (Except Diagnostic Job)]
variable (state : Prefix Id Key Provenance Name Job Diagnostic Terminal)
variable (name : Name) (answer : Except Diagnostic Job)

/-- Insertion requires both an open evaluation and a previously unreported name. -/
public theorem offer_inserted_iff :
    (state.offer name answer).1 = .inserted ↔
      state.phase = .open ∧ state.report name = none := by
  cases phase : state.phase with
  | «open» =>
    cases reported : state.report name with
    | none => simp [offer, Phase.offerDisposition, phase, reported]
    | some accepted =>
      by_cases equal : accepted = answer <;>
        simp [offer, Phase.offerDisposition, phase, reported, equal]
  | sealed terminal certificate => simp [offer, Phase.offerDisposition, phase]

/-- Only an inserted report changes the prefix. -/
public theorem offer_unchanged (notInserted : (state.offer name answer).1 ≠ .inserted) :
    (state.offer name answer).2 = state := by
  change state.phase.offerDisposition (state.report name) answer ≠ .inserted at notInserted
  simp [offer, notInserted]

/-- An inserted report is observed at its offered name. -/
public theorem offer_lookup_of_inserted (inserted : (state.offer name answer).1 = .inserted) :
    (state.offer name answer).2.discovery.lookup name =
      answer.recOn Outcome.error Outcome.present := by
  apply (Discovery.lookup_report_iff _ _ _).mpr
  change state.phase.offerDisposition (state.report name) answer = .inserted at inserted
  simp [offer, discovery, inserted]

/-- Every offer preserves every previously accepted report. -/
public theorem offer_extendsReports :
    state.discovery.ExtendsReports (state.offer name answer).2.discovery := by
  by_cases inserted : (state.offer name answer).1 = .inserted
  · obtain ⟨_, fresh⟩ := (offer_inserted_iff state name answer).mp inserted
    intro other prior recorded
    change state.report other = some prior at recorded
    change state.phase.offerDisposition (state.report name) answer = .inserted at inserted
    by_cases same : other = name
    · subst other
      simp [fresh] at recorded
    · simpa [offer, discovery, inserted, Function.update_of_ne same] using recorded
  · rw [offer_unchanged state name answer inserted]
    exact fun _ _ recorded => recorded

/-- Accepting reports preserves the source observation. -/
public theorem offer_preserves_result_source :
    (state.offer name answer).2.result.source = state.result.source := by
  simp only [offer, result]
  split <;> rfl

end Offer

variable (state : Prefix Id Key Provenance Name Job Diagnostic Terminal)
variable (terminal : Terminal) (certificate : Option (Set Name))

/-- Finishing changes the phase while preserving the accepted report map and provenance. -/
public theorem finish_preserves_source_and_reports :
    (state.finish terminal certificate).result.source = state.result.source ∧
      (state.finish terminal certificate).discovery.report = state.discovery.report :=
  ⟨rfl, rfl⟩

/-- For the first terminal event, absence requires both a missing report and
membership in the supplied coverage certificate. -/
public theorem finish_lookup_absent_iff (openPhase : state.phase = .open) (name : Name) :
    (state.finish terminal certificate).discovery.lookup name = .absent ↔
      state.report name = none ∧ name ∈ certificate.getD ∅ := by
  rw [Discovery.lookup_absent_iff]
  simp [finish, discovery, Phase.coverage, Phase.finish, openPhase]

/-- Subsequent terminal events preserve the first terminal observation and certificate. -/
public theorem finish_idempotent (later : Terminal) (laterCertificate : Option (Set Name)) :
    (state.finish terminal certificate).finish later laterCertificate =
      state.finish terminal certificate := by
  cases phase : state.phase <;> simp [finish, Phase.finish, phase]

end Prefix

end Hydra.Evaluation
