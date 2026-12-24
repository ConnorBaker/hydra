module

public import HydraEvaluationLaws.ReportReordering
public import HydraSystemLaws.Queue.NamedEvaluationMaterialization.Recovery
public import HydraStoreNixLaws.Retention

/-!
# Remote report discovery refinement

Combines reordered/replayed delivery accounting (`ReportDelivery.State`),
named checkpoint membership and origin attribution (`History.saved_iff`,
`History.admitted_origin`, `History.drained`), and open-run selected dispatch
paired with consuming-store closure usability (`OpenRun.selected`,
`Retained.usable`).
-/

namespace Hydra.Controller.NamedEvaluationMaterialization.Visit

open Hydra.Completion (Key)
open Hydra.Completion.ResourceReservation (Limit)
open Hydra.Completion.ResourceReservedSQLite (RecordedGrant)
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Hydra.Controller.RemoteEvaluationWork
open Hydra.Controller.ReportMaterialization
open Hydra.Evaluator
open Hydra.Evaluator.Journal (ReportAt)
open Hydra.Protocol.ReportMaterialization (recorded)
open Hydra.WP

/-- Checkpoint delivery refinement on a single attributed report history:
1. Checkpoint membership and registry replay for any positive registration in
   the attributed history (`History.saved_iff`).
2. Admission provenance of that registration back to its exact poll,
   first-occurrence row, and `SuppliesIntent` (`History.admitted_origin`).
3. Complete coverage and replay at any drained seal (`History.drained`). -/
public theorem checkpoint_delivery_refines
    {sqlite ledger : System.FilePath} {scope : SQLite.Scope}
    {limits : Array Limit} {rules : Array Rule} {grant : RecordedGrant}
    {work : Descriptor} {stream xs : List (ReportAt (Iets.Report × String))}
    {outcome : IetsJournal.TerminalOutcome} {pos : SQLite.Position}
    {state : Hydra.Realization.Registration.State Journal.Attempt (List String) String ByteArray}
    {all saved : List (Item ByteArray × Key)}
    {intent : SelectedIntent} {key : Key}
    (history : History sqlite ledger scope limits rules grant work stream outcome xs pos state all saved)
    (positive : (intent, key) ∈ all)
    (sealed : ∀ m, pos.terminal = some m → pos.next = m.reportCount) :
    (((intent, key) ∈ saved ↔ intent.ordinal < pos.next) ∧
      ∀ upper, state.ensure upper intent = (.registered key, state)) ∧
    (∃ (ε : Type) (endpoint : Endpoint ε) (journal : SQLite.Journal) (before : SQLite.Position)
      (limit : Nat) (s t : World)
      (page input : Journal.Page ByteArray (Iets.Report × String) IetsJournal.TerminalOutcome)
      (row : ReportAt (Iets.Report × String)) (index : Nat),
      Opened sqlite ledger journal ∧ journal.scope = scope ∧
      PollAdmission endpoint journal grant work before limit s t input page ∧
      CitedPass journal limits rules grant work page.reports t intent key ∧
      input.reports.toList[index]? = some row ∧ stream[intent.ordinal]? = some row ∧
      intent.ordinal = before.next + index ∧
      (∃ earlier later, stream = earlier ++ row :: later ∧ earlier.length = intent.ordinal ∧
        intent.origin.name ∉ earlier.map (·.report.1.name)) ∧
      SuppliesIntent limits rules grant work row intent) ∧
    (∀ m, pos.terminal = some m →
      xs = stream ∧ saved.map Prod.fst = requests limits rules grant work stream ∧
        ∀ p ∈ all, p ∈ saved ∧ ∀ upper, state.ensure upper p.1 = (.registered p.2, state)) :=
  ⟨history.saved_iff positive,
    history.admitted_origin positive,
    fun m hm => history.drained hm (sealed m hm)⟩

/-- Dispatch from a committed open report (without requiring a terminal seal)
recovers the exact registration intent, evidence, replayable key, and
acknowledged checkpoint write, and when `retained.observation.roots` contains
the dispatched `(job.drvPath, rule.output)` artifact path, a coherent retained
closure at the consuming store establishes usability of those roots. -/
public theorem open_dispatch_usable
    {sqlite ledger : System.FilePath} {scope : SQLite.Scope}
    {limits : Array Limit} {rules : Array Rule} {grant : RecordedGrant}
    {work : Descriptor} {source : Remote.PageHistory.Snapshot → Prop}
    {raw : List ByteArray} {stream xs : List (ReportAt (Iets.Report × String))}
    {state : Hydra.Realization.Registration.State Journal.Attempt (List String) String ByteArray}
    {attempts : List (Bool × List (Item ByteArray × Key))}
    (run : OpenRun sqlite ledger scope limits rules grant work source raw xs state attempts)
    (aligned : Aligned raw stream)
    {rule : Rule} {job : Iets.Job} {path : Option String} {line : String}
    {earlier rest : List (ReportAt (Iets.Report × String))} {ordinal : Nat}
    (found : xs = earlier ++ ⟨ordinal, ⟨rule.name, .ok job⟩, line⟩ :: rest)
    (fresh : rule.name ∉ earlier.map (·.report.1.name))
    (chosen : rule ∈ rules)
    (output : (rule.output, path) ∈ job.outputs)
    {retained : Hydra.Store.Retention.Retained}
    {artifact : Hydra.Store.PublicationEvidence.Artifact}
    (rootOf : artifact ∈ retained.observation.roots ∧ path = some artifact.path)
    {declared : Hydra.Store.PublicationEvidence.Artifact → Set String}
    {resolution : String → Option Hydra.Store.PublicationEvidence.Artifact}
    {accepted : Set Hydra.Store.PublicationEvidence.Artifact}
    (coherent : Hydra.Store.PublicationEvidence.Coherent retained.observation.table
      declared resolution accepted) :
    (ordinal = earlier.length ∧ ∃ bytes key,
      let item : Item ByteArray := ⟨⟨parent grant, rule.name, rule.output⟩, ordinal, bytes⟩
      build limits rules grant ⟨work.attempt, ⟨grant.call, work.source, work.authority⟩,
        ordinal, rule.name, job⟩ rule.output = .ok bytes ∧
      (item, key) ∈ savedCalls attempts ∧ recorded state item key ∧
      (∀ bound, state.ensure bound item = (.registered key, state)) ∧
      ∃ journal registry prior before page s t u v calls,
        Opened sqlite ledger journal ∧ journal.scope = scope ∧
        Registered registry limits rules grant work prior page.reports s t ∧
        Runtime.Rounds registry (fun _ _ => pure ()) s calls t ∧ (item, key) ∈ calls ∧
        registry.ensure item u = .ok (.registered key) v ∧ CheckpointWrite journal grant before page t true true) ∧
    (artifact ∈ retained.observation.roots ∧ path = some artifact.path ∧
      Hydra.AddressedClosure.usable declared resolution accepted
        {root | root ∈ retained.observation.roots}) :=
  ⟨run.selected aligned found fresh chosen output,
    rootOf.1, rootOf.2, retained.usable coherent⟩

end Hydra.Controller.NamedEvaluationMaterialization.Visit
