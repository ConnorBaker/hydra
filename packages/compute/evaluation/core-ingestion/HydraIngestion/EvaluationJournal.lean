module

public import HydraStoreApi.AdmissibleRealization
public import HydraIngestion.ReportDelivery
import HydraStoreApi.Evaluation
import all HydraIngestion.EvaluationIngestion
import all HydraIngestion.ReportDelivery
import all HydraIngestion.ReportStream

/-! Replay of finite, invocation-attributed evaluation deliveries. A checkpoint
is an inbox with its retained marker. A caller-facing discovery prefix has a
different purpose from that checkpoint. -/

namespace Hydra.Evaluation.Journal

open Hydra.Evaluator.ReportDelivery (Event State)
open Hydra.Evaluator.ReportStream (EndMarker Reports)

variable {Invocation Id Key Provenance Name Job Diagnostic Terminal : Type*}

/-- Resume one invocation from its checkpoint, applying only its attributed deliveries. -/
public def replay [DecidableEq Invocation] [DecidableEq Name] [DecidableEq Job]
    [DecidableEq Diagnostic] (invocation : Invocation)
    (checkpoint : State Name Job Diagnostic Terminal)
    (receipts : List (Invocation × Event Name Job Diagnostic Terminal)) :
    State Name Job Diagnostic Terminal :=
  checkpoint.run (receipts.filterMap fun (reported, event) =>
    if reported = invocation then some event else none)

/-- Recovering a checkpoint from the earlier receipts and then replaying the suffix agrees
with replaying the whole attributed sequence. -/
public theorem replay_append [DecidableEq Invocation] [DecidableEq Name] [DecidableEq Job]
    [DecidableEq Diagnostic] (invocation : Invocation)
    (checkpoint : State Name Job Diagnostic Terminal)
    (earlier later : List (Invocation × Event Name Job Diagnostic Terminal)) :
    replay invocation checkpoint (earlier ++ later) =
      replay invocation (replay invocation checkpoint earlier) later := by
  simp only [replay, State.run, List.filterMap_append, List.foldl_append]

private abbrev Inbox := State Bool Unit Unit Unit

private def exampleSource : InputObservation Unit Unit Unit := ⟨(), (), ()⟩

private def exampleMarker : EndMarker Bool Unit := ⟨1, (), some Set.univ⟩

private def exampleReport : Event Bool Unit Unit Unit := .report 0 true (.ok ())

private theorem initial_gap : ¬ (Reports.empty : Reports Bool Unit Unit).Complete 1 := by
  intro complete
  have zero := ((Reports.complete_iff _ 1).mp complete 0).mpr (by decide)
  simp [Reports.empty] at zero

private theorem pending_projects_initial :
    ((State.initial : Inbox).deliver (.ended exampleMarker)).project exampleSource =
      (State.initial : Inbox).project exampleSource := by
  simp [State.initial, State.deliver, State.project, Reports.project, exampleMarker, initial_gap]

private theorem unreported_false (bound : Option Nat) :
    ((Reports.empty : Reports Bool Unit Unit).receive bound 0 true (.ok ())).report false = none := by
  rw [Option.eq_none_iff_forall_ne_some]
  intro answer reported
  obtain ⟨position, recorded⟩ := (Reports.report_eq_some_iff _ _ _).mp reported
  by_cases here : 0 = position
  · subst position
    unfold Reports.receive at recorded
    split at recorded <;> simp [Reports.empty] at recorded
  · rw [Reports.receive_other _ _ _ _ _ _ here] at recorded
    simp [Reports.empty] at recorded

private theorem unmarked_suffix_unknown :
    (((State.initial : Inbox).deliver exampleReport).project exampleSource).discovery.lookup false =
      .unknown :=
  State.lookup_unknown_of_pending _ _ _ rfl (unreported_false none)

private theorem marked_suffix_absent :
    ((((State.initial : Inbox).deliver (.ended exampleMarker)).deliver exampleReport).project
      exampleSource).discovery.lookup false = .absent := by
  let filled := (Reports.empty : Reports Bool Unit Unit).receive (some 1) 0 true (.ok ())
  have received : filled.positions[0]? = some (true, .ok ()) :=
    Reports.receive_fresh _ _ _ _ _ (by decide) (by simp [Reports.empty]) (by simp [Reports.empty])
  have complete : filled.Complete 1 := by
    apply (filled.complete_iff 1).mpr
    intro position
    cases position with
    | zero => simp [received]
    | succ position =>
      change (((Reports.empty : Reports Bool Unit Unit).receive (some 1) 0 true (.ok ())).positions[
        position + 1]?).isSome ↔ position + 1 < 1
      rw [Reports.receive_other _ _ _ _ _ _ (by omega)]
      simp [Reports.empty]
  change (filled.project exampleSource (some exampleMarker)).discovery.lookup false = .absent
  exact (filled.lookup_absent_iff exampleSource exampleMarker false).mpr
    ⟨complete, unreported_false (some 1), Set.mem_univ _⟩

/-- Two reachable inboxes have the same visible prefix before a late report. The same report
establishes absence only in the inbox that retained its earlier terminal marker. Continuing
from the prefix alone therefore cannot reproduce every delivery update. -/
public theorem prefix_does_not_determine_continuation :
    let source : InputObservation Unit Unit Unit := ⟨(), (), ()⟩
    ¬ ∃ advance : Prefix Unit Unit Unit Bool Unit Unit Unit → Event Bool Unit Unit Unit →
        Prefix Unit Unit Unit Bool Unit Unit Unit,
      ∀ (past : List (Event Bool Unit Unit Unit)) (event : Event Bool Unit Unit Unit),
        advance ((State.initial.run past).project source) event =
          (State.initial.run (past ++ [event])).project source := by
  dsimp only
  intro ⟨advance, agrees⟩
  have unmarked := agrees [] exampleReport
  have retained := agrees [.ended exampleMarker] exampleReport
  change advance ((State.initial : Inbox).project exampleSource) exampleReport =
    ((State.initial : Inbox).deliver exampleReport).project exampleSource at unmarked
  change advance (((State.initial : Inbox).deliver (.ended exampleMarker)).project exampleSource)
    exampleReport =
      (((State.initial : Inbox).deliver (.ended exampleMarker)).deliver exampleReport).project
        exampleSource at retained
  rw [pending_projects_initial, unmarked] at retained
  have sameLookup := congrArg (fun view => view.discovery.lookup false) retained
  rw [unmarked_suffix_unknown, marked_suffix_absent] at sameLookup
  cases sameLookup

/-- Invocations with the same source keep separate gaps. The first invocation's marker and
the second invocation's report would wrongly seal discovery if their tags were erased. -/
public theorem mixing_attempts_can_seal :
    let source : InputObservation Unit Unit Unit := ⟨(), (), ()⟩
    let marker : EndMarker Bool Unit := ⟨1, (), some Set.univ⟩
    let report : Event Bool Unit Unit Unit := .report 0 true (.ok ())
    let receipts := [(false, Event.ended marker), (true, report)]
    ((replay false State.initial receipts).project source).discovery.lookup false = .unknown ∧
      ((replay true State.initial receipts).project source).discovery.lookup true = .present () ∧
      ((State.initial.run (receipts.map Prod.snd)).project source).discovery.lookup false = .absent := by
  change (((State.initial : Inbox).deliver (.ended exampleMarker)).project exampleSource).discovery.lookup
    false = .unknown ∧
    (((State.initial : Inbox).deliver exampleReport).project exampleSource).discovery.lookup true =
      .present () ∧
    ((((State.initial : Inbox).deliver (.ended exampleMarker)).deliver exampleReport).project
      exampleSource).discovery.lookup false = .absent
  refine ⟨?_, ?_, marked_suffix_absent⟩
  · rw [pending_projects_initial]
    exact State.lookup_unknown_of_pending _ _ _ rfl (by simp [State.initial, Reports.report, Reports.empty])
  · have received : ((Reports.empty : Reports Bool Unit Unit).receive none 0 true (.ok ())).positions[0]? =
        some (true, .ok ()) :=
      Reports.receive_fresh _ _ _ _ _ rfl (by simp [Reports.empty]) (by simp [Reports.empty])
    exact Reports.lookup_present_of_received _ exampleSource none 0 true () received

/-- A received report provides the whole cited result set for that job, with its original
source and name. Its realization demand and acceptance policy are supplied by the caller.
The terminal marker and delivery completeness are immaterial to this positive evidence. -/
public theorem cited_results_of_received {Fact Answer : Type*} [DecidableEq Name]
    (inbox : State Name Job Diagnostic Terminal) (source : InputObservation Id Key Provenance)
    (position : Nat) (name : Name) (job : Job)
    (received : inbox.reports.positions[position]? = some (name, .ok job))
    (realize : Job → Demand Fact Answer) (facts : Set Fact) :
    Realization.citedResults (inbox.project source).result name realize facts =
      (fun answer => (source, name, answer)) '' realize job facts := by
  have source_eq : (inbox.project source).result.source = source := by
    cases marker : inbox.marker with
    | none =>
      simp only [State.project, marker, Reports.project]
      rfl
    | some ended =>
      simp only [State.project, marker, Reports.project]
      split <;> rfl
  have reported : (inbox.project source).result.discovery.report name = some (.ok job) :=
    (Discovery.lookup_present_iff _ _ _).mp
      (inbox.reports.lookup_present_of_received source inbox.marker position name job received)
  ext ⟨citedSource, citedName, answer⟩
  simp [Realization.citedResults, source_eq, reported, Prod.ext_iff]
  constructor
  · rintro ⟨sameSource, sameName, realized⟩
    exact ⟨realized, sameSource.symm, sameName.symm⟩
  · rintro ⟨realized, sameSource, sameName⟩
    exact ⟨sameSource.symm, sameName.symm, realized⟩

end Hydra.Evaluation.Journal
