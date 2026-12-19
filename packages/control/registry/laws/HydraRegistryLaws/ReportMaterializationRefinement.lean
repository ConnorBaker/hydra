module

public import HydraIngestion.EvaluationIngestion
public import HydraRegistryLaws.Protocol.ReportMaterialization
import all HydraIngestion.EvaluationIngestion
import all HydraRegistryLaws.Execution.RealizationRegistration
import all HydraEvaluationSession.Protocol.EvaluationPages
import all HydraRegistryLaws.Protocol.ReportMaterialization

/-! A checked ablation of report compatibility from page materialization. -/

namespace Hydra.Controller.ReportMaterialization

open Hydra.Completion (Key)
open Hydra.Evaluation (InputObservation OfferDisposition Prefix)
open Hydra.Evaluator.Journal (Attempt Page ReportAt)
open Hydra.Protocol.EvaluationPages (Accepts Cursor)
open Hydra.Protocol.ReportMaterialization (Batch Path recorded)
open Hydra.Realization.Registration (Intent State)

section Checkpoint

variable {Source Id InputKey Provenance Name Job Diagnostic Outcome Selection Evidence : Type}
variable [DecidableEq Name] [DecidableEq (Except Diagnostic Job)]

private def acceptReport (before : Prefix Id InputKey Provenance Name Job Diagnostic Outcome)
    (row : ReportAt (Name × Except Diagnostic Job)) :
    Except (Nat × Name × OfferDisposition) (Prefix Id InputKey Provenance Name Job Diagnostic Outcome) :=
  let (disposition, next) := before.offer row.report.1 row.report.2
  match disposition with
  | .inserted | .duplicate => .ok next
  | .conflict | .closed => .error (row.ordinal, row.report.1, disposition)

/-- Accept reports in source order. A duplicate preserves the first binding.
The first rejected offer retains its ordinal, name, and reason. -/
public def acceptReports (before : Prefix Id InputKey Provenance Name Job Diagnostic Outcome)
    (reports : List (ReportAt (Name × Except Diagnostic Job))) :
    Except (Nat × Name × OfferDisposition) (Prefix Id InputKey Provenance Name Job Diagnostic Outcome) :=
  reports.foldlM acceptReport before

/-- Page boundaries do not change the accepted prefix or first rejection
when accepting the same ordered report sequence. -/
public theorem acceptReports_append (before : Prefix Id InputKey Provenance Name Job Diagnostic Outcome)
    (earlier later : List (ReportAt (Name × Except Diagnostic Job))) :
    acceptReports before (earlier ++ later) = (do
      let accepted ← acceptReports before earlier
      acceptReports accepted later) :=
  List.foldlM_append

/-- A checkpoint at the batch's next cursor joins report acceptance for the
bound source with coverage of the selected registration obligations. -/
public structure Checkpoint (batch : Batch Source (Name × Except Diagnostic Job) Outcome Name Selection Evidence)
    (encodeSource : InputObservation Id InputKey Provenance → Source)
    (before after : Prefix Id InputKey Provenance Name Job Diagnostic Outcome)
    (secured : Set (Intent Attempt Name Selection Evidence)) : Prop where
  /-- The prior accepted prefix belongs to the source bound to this cursor. -/
  sourceMatches : encodeSource before.source = batch.cursor.source
  /-- The next accepted prefix comes from processing the entire framed page. -/
  reportsAccepted : acceptReports before batch.page.reports.toList = .ok after
  /-- Every selected registration has been secured by the consumer. -/
  covered : batch.selected ⊆ secured

/-- Forgetting report acceptance projects the guarded step onto the existing
registration session. The registration working state still requires its own path. -/
public theorem Checkpoint.project {batch : Batch Source (Name × Except Diagnostic Job) Outcome Name Selection Evidence}
    {encodeSource : InputObservation Id InputKey Provenance → Source}
    {before after : Prefix Id InputKey Provenance Name Job Diagnostic Outcome}
    {recorded : Intent Attempt Name Selection Evidence → Key → Prop}
    {retained : Intent Attempt Name Selection Evidence → Prop}
    {requested secured : Set (Intent Attempt Name Selection Evidence)}
    (checked : Checkpoint batch encodeSource before after secured)
    (working : Path batch.selected recorded retained .ready (.working requested secured)) :
    Path batch.selected recorded retained .ready (.checkpointed secured) :=
  working.tail ⟨.checkpoint checked.covered⟩

end Checkpoint

private abbrev Answer := Unit × Except Unit Bool
private abbrev ReportBatch := Batch Unit Answer Unit Unit Unit Bool
private abbrev Registry := State Attempt Unit Unit Bool

private def evaluation : Attempt := ⟨1, 0⟩
private def cursor : Cursor Unit Unit := .initial evaluation ()
private def intent : Intent Attempt Unit Unit Bool := ⟨⟨evaluation, (), ()⟩, 0, true⟩
private def page : Page Unit Answer Unit :=
  ⟨evaluation, (), 0, #[⟨0, ((), .ok true)⟩, ⟨1, ((), .ok false)⟩], some ⟨2, ()⟩⟩

private def batch : ReportBatch where
  cursor := cursor
  limit := 2
  positive := by decide
  page := page
  accepted := {
    sameAttempt := rfl
    sameSource := rfl
    sameStart := rfl
    withinLimit := by decide
    contiguous := by
      intro index
      have bound : index.val < 2 := index.isLt
      have positions : index.val = 0 ∨ index.val = 1 := by omega
      rcases positions with zero | one
      · rw [show index = ⟨0, by decide⟩ from Fin.ext zero]
        rfl
      · rw [show index = ⟨1, by decide⟩ from Fin.ext one]
        rfl
    sameTerminal := by simp [cursor, Cursor.initial]
    withinTerminal := by
      intro marker known
      have same : marker = ⟨2, ()⟩ := by simpa [Cursor.advance, cursor, Cursor.initial, page] using known.symm
      subst marker
      decide
    includesUnread := by intros; decide
  }
  intents := [intent]
  justifies := fun _ answer requested => answer = (requested.origin.name, .ok requested.evidence)
  attributed := by
    intro requested member
    have same : requested = intent := List.mem_singleton.mp member
    subst requested
    exact ⟨rfl, ⟨⟨0, by decide⟩, rfl, rfl⟩⟩

/-- A valid page reaching its terminal count can justify and register the
first positive report and reach a receipt-only checkpoint. The guarded
checkpoint refuses the subsequent contradiction at ordinal one. It preserves
the original acceptance and the exact registration still replays. -/
public theorem receipt_checkpoint_can_contain_conflicting_report :
    ∃ (batch : Batch Unit (Unit × Except Unit Bool) Unit Unit Unit Bool)
      (intent : Intent Attempt Unit Unit Bool) (registry : State Attempt Unit Unit Bool) (key : Key),
      batch.intents = [intent] ∧ batch.next.Drained ∧
      (State.empty 0).ensure 1 intent = (.registered key, registry) ∧
      Path batch.selected (recorded registry) (fun _ => False) .ready (.checkpointed batch.selected) ∧
      ∃ first later : Fin batch.page.reports.size,
        first.val = 0 ∧ later.val = 1 ∧ intent.ordinal = batch.page.reports[first].ordinal ∧
        let before : Prefix Unit Unit Unit Unit Bool Unit Unit := .initial ⟨(), (), ()⟩
        let earlier := before.offer batch.page.reports[first].report.1 batch.page.reports[first].report.2
        let conflict := earlier.2.offer batch.page.reports[later].report.1 batch.page.reports[later].report.2
        earlier.1 = .inserted ∧ conflict.1 = .conflict ∧ conflict.2 = earlier.2 ∧
        conflict.2.report intent.origin.name = some (.ok intent.evidence) ∧
        registry.ensure 1 intent = (.registered key, registry) ∧
        acceptReports before batch.page.reports.toList = .error (1, (), .conflict) ∧
        ∀ after secured, ¬ Checkpoint batch (fun _ => ()) before after secured := by
  let empty : Registry := .empty 0
  let room : empty.next < 1 ∧ empty.next < UInt64.size := by decide
  let key : Key := ⟨UInt64.ofNatLT empty.next room.2, 0⟩
  let registry : Registry := ⟨empty.next.succ,
    Function.update empty.bindings intent.origin (some ⟨intent.ordinal, intent.evidence, key⟩)⟩
  have firstReceipt : recorded registry intent key := by simp [recorded, registry]
  have registered : empty.ensure 1 intent = (.registered key, registry) :=
    empty.ensure_fresh 1 intent rfl room
  have selected : intent ∈ batch.selected := by simp [Batch.selected, batch]
  have cover : batch.selected ⊆ insert intent ∅ := by simp [Batch.selected, batch]
  have path : Path batch.selected (recorded registry) (fun _ => False) .ready
      (.checkpointed (insert intent ∅)) :=
    .tail (.tail (.tail (.single ⟨.receivePage⟩) ⟨.request intent selected⟩)
      ⟨.registered intent key (Set.mem_insert _ _) firstReceipt⟩) ⟨.checkpoint cover⟩
  have set_eq : insert intent ∅ = batch.selected := by simp [Batch.selected, batch]
  refine ⟨batch, intent, registry, key, rfl, ⟨⟨2, ()⟩, rfl, rfl⟩, registered, set_eq ▸ path,
    ⟨0, by decide⟩, ⟨1, by decide⟩, rfl, rfl, rfl, ?_⟩
  let before : Prefix Unit Unit Unit Unit Bool Unit Unit := .initial ⟨(), (), ()⟩
  let earlier := before.offer () (.ok true)
  let conflict := earlier.2.offer () (.ok false)
  change earlier.1 = .inserted ∧ conflict.1 = .conflict ∧ conflict.2 = earlier.2 ∧
    conflict.2.report () = some (.ok true) ∧ registry.ensure 1 intent = (.registered key, registry) ∧
    acceptReports before page.reports.toList = .error (1, (), .conflict) ∧
    ∀ after secured, ¬ Checkpoint batch (fun _ => ()) before after secured
  have inserted : earlier.1 = .inserted := rfl
  have accepted : earlier.2.report () = some (.ok true) :=
    (earlier.2.discovery.lookup_present_iff () true).mp (before.offer_lookup_of_inserted () _ inserted)
  have remainsOpen : earlier.2.phase = .open := rfl
  have rejected : conflict.1 = .conflict := by
    change earlier.2.phase.offerDisposition (earlier.2.report ()) (.ok false) = .conflict
    simp [remainsOpen, accepted, Hydra.Evaluation.Phase.offerDisposition]
  have preserved : conflict.2 = earlier.2 := by
    apply earlier.2.offer_unchanged () (.ok false)
    change conflict.1 ≠ .inserted
    rw [rejected]
    decide
  have rejectedPage : acceptReports before page.reports.toList = .error (1, (), .conflict) := by
    change acceptReports before [⟨0, ((), .ok true)⟩, ⟨1, ((), .ok false)⟩] = _
    have firstDisposition : (before.offer () (.ok true)).1 = .inserted := inserted
    have secondDisposition : ((before.offer () (.ok true)).2.offer () (.ok false)).1 = .conflict := rejected
    simp [acceptReports, List.foldlM_cons, acceptReport, firstDisposition, secondDisposition,
      Bind.bind, Except.bind]
  refine ⟨inserted, rejected, preserved, preserved ▸ accepted, registry.ensure_replay 1 intent key firstReceipt,
    rejectedPage, ?_⟩
  intro after secured checkpoint
  have acceptedPage := checkpoint.reportsAccepted
  change acceptReports before page.reports.toList = .ok after at acceptedPage
  rw [rejectedPage] at acceptedPage
  contradiction

end Hydra.Controller.ReportMaterialization
