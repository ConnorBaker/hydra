module

public import Hydra.Denotation.EvaluationIngestion
import all Hydra.Denotation.EvaluationIngestion

/-!
# Historical job membership

A historical lookup names the invocation that discovered the job. An
invocation has its own identity and retains the source input observation.
Several invocations can use the same source. Positive membership records the
reported job, including its derivation and outputs when the job carries them.
-/

namespace Hydra.Evaluation

namespace Result

variable {Id Key Provenance Name Job Diagnostic : Type*}

/-- A successful report establishes membership with the original source. -/
public def membership (result : Result Id Key Provenance Name Job Diagnostic)
    (name : Name) : Option (InputObservation Id Key Provenance × Job) :=
  match result.discovery.report name with
  | some (.ok job) => some (result.source, job)
  | _ => none

/-- Positive discovery and the original source characterize a membership answer. -/
public theorem membership_iff_lookup (result : Result Id Key Provenance Name Job Diagnostic)
    (name : Name) (source : InputObservation Id Key Provenance) (job : Job) :
    result.membership name = some (source, job) ↔
      source = result.source ∧ result.discovery.lookup name = .present job := by
  rw [Discovery.lookup_present_iff]
  cases reported : result.discovery.report name with
  | none => simp [membership, reported]
  | some answer =>
    cases answer <;> simp [membership, reported, eq_comm, and_comm]

end Result

/-- A history assigns the accepted discovery result to each invocation. -/
public abbrev MembershipHistory (Invocation Id Key Provenance Name Job Diagnostic : Type*) :=
  Invocation → Option (Result Id Key Provenance Name Job Diagnostic)

namespace MembershipHistory

variable {Invocation Id Key Provenance Name Job Diagnostic : Type*}

/-- Observe the positive membership for a name in one invocation. -/
public def lookup (history : MembershipHistory Invocation Id Key Provenance Name Job Diagnostic)
    (invocation : Invocation) (name : Name) : Option (InputObservation Id Key Provenance × Job) :=
  (history invocation).bind fun result => result.membership name

/-- An invocation can record a first result or extend its accepted reports
with the same source. Validating invocation and source attribution belongs to
the caller of this operation. -/
public def Accepts (history : MembershipHistory Invocation Id Key Provenance Name Job Diagnostic)
    (invocation : Invocation) (result : Result Id Key Provenance Name Job Diagnostic) : Prop :=
  match history invocation with
  | none => True
  | some prior => result.source = prior.source ∧ prior.discovery.ExtendsReports result.discovery

/-- Record an accepted view for one invocation. An incompatible offer leaves
the history unchanged. -/
public noncomputable def record
    (history : MembershipHistory Invocation Id Key Provenance Name Job Diagnostic)
    (invocation : Invocation) (result : Result Id Key Provenance Name Job Diagnostic) :
    MembershipHistory Invocation Id Key Provenance Name Job Diagnostic := by
  classical
  exact if history.Accepts invocation result then
    Function.update history invocation (some result)
  else history

/-- An accepted update exposes the supplied result's memberships at its invocation. -/
public theorem lookup_record_of_accepts
    (history : MembershipHistory Invocation Id Key Provenance Name Job Diagnostic)
    (invocation : Invocation) (result : Result Id Key Provenance Name Job Diagnostic)
    (name : Name) (accepts : history.Accepts invocation result) :
    (history.record invocation result).lookup invocation name = result.membership name := by
  classical
  simp [lookup, record, accepts]

private theorem record_of_ne
    (history : MembershipHistory Invocation Id Key Provenance Name Job Diagnostic)
    {invocation other : Invocation} (result : Result Id Key Provenance Name Job Diagnostic)
    (different : other ≠ invocation) :
    history.record invocation result other = history other := by
  classical
  by_cases accepts : history.Accepts invocation result
  all_goals simp [record, accepts, Function.update_of_ne different]

/-- Recording any result preserves lookup at another invocation. -/
public theorem lookup_record_of_ne
    (history : MembershipHistory Invocation Id Key Provenance Name Job Diagnostic)
    {invocation other : Invocation} (result : Result Id Key Provenance Name Job Diagnostic)
    (name : Name) (different : other ≠ invocation) :
    (history.record invocation result).lookup other name = history.lookup other name := by
  simp only [lookup, record_of_ne history result different]

/-- Offering an answer within an invocation refines a view that is already
recorded in its history. The prefix governs report admission. -/
public theorem accepts_offer_of_recorded
    (history : MembershipHistory Invocation Id Key Provenance Name Job Diagnostic)
    {Terminal : Type*} [DecidableEq Name] [DecidableEq (Except Diagnostic Job)]
    (invocation : Invocation) (state : Prefix Id Key Provenance Name Job Diagnostic Terminal)
    (name : Name) (answer : Except Diagnostic Job) (recorded : history invocation = some state.result) :
    history.Accepts invocation (state.offer name answer).2.result := by
  simp only [Accepts, recorded]
  exact ⟨state.offer_preserves_result_source name answer, state.offer_extendsReports name answer⟩

/-- Finishing an invocation preserves the source and reports already recorded. -/
public theorem accepts_finish_of_recorded
    (history : MembershipHistory Invocation Id Key Provenance Name Job Diagnostic)
    {Terminal : Type*} (invocation : Invocation)
    (state : Prefix Id Key Provenance Name Job Diagnostic Terminal)
    (terminal : Terminal) (certificate : Option (Set Name))
    (recorded : history invocation = some state.result) :
    history.Accepts invocation (state.finish terminal certificate).result := by
  simp only [Accepts, recorded]
  obtain ⟨source, reports⟩ := state.finish_preserves_source_and_reports terminal certificate
  refine ⟨source, ?_⟩
  intro name answer previous
  exact (congrFun reports name).trans previous

/-- A previously observed membership retains its job and original provenance. -/
public theorem lookup_record_preserved
    (history : MembershipHistory Invocation Id Key Provenance Name Job Diagnostic)
    (invocation : Invocation) (result : Result Id Key Provenance Name Job Diagnostic)
    {other : Invocation} {name : Name} {source : InputObservation Id Key Provenance} {job : Job}
    (observed : history.lookup other name = some (source, job)) :
    (history.record invocation result).lookup other name = some (source, job) := by
  classical
  by_cases same : other = invocation
  · subst other
    by_cases accepts : history.Accepts invocation result
    · cases recorded : history invocation with
      | none => simp [lookup, recorded] at observed
      | some prior =>
        have old : prior.membership name = some (source, job) := by
          simpa [lookup, recorded] using observed
        have extension : result.source = prior.source ∧ prior.discovery.ExtendsReports result.discovery :=
          by simpa [Accepts, recorded] using accepts
        obtain ⟨source_eq, present⟩ := (prior.membership_iff_lookup name source job).mp old
        rw [lookup_record_of_accepts history invocation result name accepts, result.membership_iff_lookup]
        exact ⟨source_eq.trans extension.1.symm,
          Discovery.lookup_present_of_extendsReports extension.2 present⟩
    · simpa [record, accepts] using observed
  · rw [lookup_record_of_ne history result name same]
    exact observed

/-- Any finite sequence of proposed records preserves previously observed membership. -/
public theorem lookup_foldl_record_preserved
    (history : MembershipHistory Invocation Id Key Provenance Name Job Diagnostic)
    (records : List (Invocation × Result Id Key Provenance Name Job Diagnostic))
    {invocation : Invocation} {name : Name} {source : InputObservation Id Key Provenance} {job : Job}
    (observed : history.lookup invocation name = some (source, job)) :
    (records.foldl (fun current (key, result) => current.record key result) history).lookup
      invocation name = some (source, job) := by
  induction records generalizing history with
  | nil => exact observed
  | cons entry entries ih =>
    rw [List.foldl_cons]
    exact ih _ (lookup_record_preserved history entry.1 entry.2 observed)

/-- Two invocations can discover different jobs at the same name from the
same input observation. An input observation alone cannot index both answers. -/
public theorem input_observation_does_not_determine_membership :
    ∃ (source : InputObservation Unit Unit Unit) (history : MembershipHistory Bool Unit Unit Unit Unit Bool Unit),
      history.lookup false () = some (source, false) ∧
      history.lookup true () = some (source, true) ∧
      ¬ ∃ byInput : InputObservation Unit Unit Unit → Option Bool,
        ∀ (invocation job : Bool), history.lookup invocation () = some (source, job) →
          byInput source = some job := by
  let source : InputObservation Unit Unit Unit := ⟨(), (), ()⟩
  let result : Bool → Result Unit Unit Unit Unit Bool Unit :=
    fun job => ⟨source, ⟨fun _ => some (.ok job), ∅⟩⟩
  let empty : MembershipHistory Bool Unit Unit Unit Unit Bool Unit := fun _ => none
  let first := empty.record false (result false)
  let history := first.record true (result true)
  have accepts_first : empty.Accepts false (result false) := by simp [Accepts, empty]
  have first_lookup : first.lookup false () = some (source, false) :=
    lookup_record_of_accepts empty false (result false) () accepts_first
  have accepts_second : first.Accepts true (result true) := by
    have different : true ≠ false := by decide
    have unseen : first true = none := record_of_ne empty (result false) different
    simp [Accepts, unseen]
  have earlier : history.lookup false () = some (source, false) :=
    lookup_record_preserved first true (result true) first_lookup
  have later : history.lookup true () = some (source, true) :=
    lookup_record_of_accepts first true (result true) () accepts_second
  refine ⟨source, history, earlier, later, ?_⟩
  rintro ⟨byInput, agrees⟩
  exact Bool.false_ne_true (Option.some.inj ((agrees false false earlier).symm.trans (agrees true true later)))

end MembershipHistory

end Hydra.Evaluation
