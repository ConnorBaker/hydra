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

open Hydra.Evaluator.ReportDelivery
open Hydra.Evaluator.ReportStream

variable {Invocation Id Key Provenance Name Job Diagnostic Terminal : Type*}

/-- Resume one invocation from its checkpoint, applying only its attributed deliveries. -/
public def replay [DecidableEq Invocation] [Ord Name] [Std.TransOrd Name] [Std.LawfulEqOrd Name] [DecidableEq Job]
    [DecidableEq Diagnostic] (invocation : Invocation)
    (checkpoint : State Name Job Diagnostic Terminal)
    (receipts : List (Invocation × Event Name Job Diagnostic Terminal)) :
    State Name Job Diagnostic Terminal :=
  checkpoint.run (receipts.filterMap fun (reported, event) =>
    if reported = invocation then some event else none)

/-- Recovering a checkpoint from the earlier receipts and then replaying the suffix agrees
with replaying the whole attributed sequence. -/
public theorem replay_append [DecidableEq Invocation] [Ord Name] [Std.TransOrd Name] [Std.LawfulEqOrd Name] [DecidableEq Job]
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

private theorem pending_projects_initial :
    ((State.initial : Inbox).deliver (.ended exampleMarker)).project exampleSource =
      (State.initial : Inbox).project exampleSource := by
  simp [State.project_eq, State.ready, Reports.readyMarker, Option.filter_some, State.initial,
    State.deliver, Reports.Complete, Reports.empty, exampleMarker]

private theorem unreported_false (s : Inbox) (missing : s.reports.report false = none) :
    (s.deliver exampleReport).reports.report false = none := by
  simp [exampleReport, State.report_other, missing]

private theorem unmarked_suffix_unknown :
    (((State.initial : Inbox).deliver exampleReport).project exampleSource).discovery.lookup false =
      .unknown :=
  State.lookup_unknown_of_pending _ _ _ rfl (unreported_false _ (Reports.report_empty _))

private theorem marked_suffix_absent :
    ((((State.initial : Inbox).deliver (.ended exampleMarker)).deliver exampleReport).project
      exampleSource).discovery.lookup false = .absent := by
  let marked := (State.initial : Inbox).deliver (.ended exampleMarker)
  have complete : (marked.deliver exampleReport).reports.Complete 1 := by
    simp [marked, exampleReport, exampleMarker, State.initial, State.deliver, Reports.Complete, Reports.receive]
    simp [Reports.empty, Std.ExtTreeMap.size_insert, Std.ExtTreeMap.maxKey?_insert]
  exact (Reports.lookup_absent_iff _ exampleSource exampleMarker false).mpr
    ⟨complete, unreported_false marked (Reports.report_empty _), Set.mem_univ _⟩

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
  intro source ⟨advance, agrees⟩
  have unmarked := agrees [] exampleReport
  have retained := agrees [.ended exampleMarker] exampleReport
  change advance ((State.initial : Inbox).project exampleSource) exampleReport = _ at unmarked
  change advance (((State.initial : Inbox).deliver (.ended exampleMarker)).project exampleSource)
    exampleReport = _ at retained
  rw [pending_projects_initial, unmarked] at retained
  have sameLookup := congrArg (fun view => view.discovery.lookup false) retained
  cases unmarked_suffix_unknown.symm.trans (sameLookup.trans marked_suffix_absent)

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
  intro source marker report receipts
  refine ⟨?_, ?_, marked_suffix_absent⟩
  · change (((State.initial : Inbox).deliver (.ended exampleMarker)).project exampleSource).discovery.lookup
      false = .unknown
    rw [pending_projects_initial]
    exact State.lookup_unknown_of_pending _ _ _ rfl (Reports.report_empty _)
  · apply Reports.lookup_present_of_received _ _ _ 0
    exact Reports.receive_fresh Reports.empty none 0 true (.ok ()) rfl (by simp [Reports.empty])
      (by simp [Reports.empty])

/-- A received report provides the whole cited result set for that job, with its original
source and name. Its realization demand and acceptance policy are supplied by the caller.
The terminal marker and delivery completeness are immaterial to this positive evidence. -/
public theorem cited_results_of_received {Fact Answer : Type*} [Ord Name] [Std.TransOrd Name] [Std.LawfulEqOrd Name]
    (inbox : State Name Job Diagnostic Terminal) (source : InputObservation Id Key Provenance)
    (position : Nat) (name : Name) (job : Job)
    (received : inbox.reports.positions[position]? = some (name, .ok job))
    (realize : Job → Demand Fact Answer) (facts : Set Fact) :
    Realization.citedResults (inbox.project source).result name realize facts =
      (fun answer => (source, name, answer)) '' realize job facts := by
  have source_eq : (inbox.project source).result.source = source := rfl
  have reported : (inbox.project source).result.discovery.report name = some (.ok job) :=
    (inbox.reports.report_eq_some_iff _ _).mpr ⟨position, received⟩
  ext ⟨citedSource, citedName, answer⟩
  simp [Realization.citedResults, source_eq, reported, Prod.ext_iff]
  constructor
  · rintro ⟨sameSource, sameName, realized⟩
    exact ⟨realized, sameSource.symm, sameName.symm⟩
  · rintro ⟨realized, sameSource, sameName⟩
    exact ⟨sameSource.symm, sameName.symm, realized⟩

end Hydra.Evaluation.Journal
