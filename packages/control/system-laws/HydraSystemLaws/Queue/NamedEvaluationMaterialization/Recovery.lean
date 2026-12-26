module

public import HydraQueueLaws.NamedEvaluationMaterialization.Port
public import HydraStoreNixLaws.Retention

/-!
# Backend-neutral checkpoint journal port and remote report discovery refinement

Re-exports `CheckpointJournal` and `Port` from `HydraQueueLaws` and composes
reordered/replayed delivery accounting, named checkpoint membership and origin
attribution (`checkpoint_delivery_refines`), and open-run selected dispatch
paired with consuming-store closure usability (`open_dispatch_usable`).
-/

namespace Hydra.Controller.NamedEvaluationMaterialization.Visit

open Hydra.Completion (Key)
open Hydra.Completion.ResourceReservation (Limit)
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Hydra.Controller.RemoteEvaluationWork
open Hydra.Controller.ReportMaterialization
open Hydra.Evaluator
open Hydra.Protocol.ReportMaterialization (recorded)
open Hydra.WP

/-- Checkpoint delivery refinement on a single attributed report history:
1. Checkpoint membership and registry replay for any positive registration.
2. Admission provenance of that registration.
3. Complete coverage and replay at any drained seal. -/
public theorem checkpoint_delivery_refines
    {J : CheckpointJournal} (port : Port J)
    {scope : J.Scope} {limits : Array Limit} {rules : Array Rule}
    {grant : J.Grant} {work : Descriptor}
    {stream xs : List (Journal.ReportAt (Iets.Report × String))}
    {outcome : IetsJournal.TerminalOutcome} {pos : J.Position}
    {state : Hydra.Realization.Registration.State Journal.Attempt (List String) String ByteArray}
    {all saved : List (Item ByteArray × Key)}
    {intent : SelectedIntent} {key : Key}
    (history : port.History scope limits rules grant work stream outcome xs pos state all saved)
    (positive : (intent, key) ∈ all)
    (sealed : ∀ m, J.terminal pos = some m → J.next pos = m.reportCount) :
    (((intent, key) ∈ saved ↔ intent.ordinal < J.next pos) ∧
      ∀ upper, state.ensure upper intent = (.registered key, state)) ∧
    port.AdmittedOrigin scope limits rules grant work stream intent key ∧
    (∀ m, J.terminal pos = some m →
      xs = stream ∧ saved.map Prod.fst = port.requests limits rules grant work stream ∧
        ∀ p ∈ all, p ∈ saved ∧ ∀ upper, state.ensure upper p.1 = (.registered p.2, state)) :=
  ⟨port.saved_iff history positive,
   port.admitted_origin history positive,
   fun m hm => port.drained history hm (sealed m hm)⟩

/-- Dispatch from a committed open report (without requiring a terminal seal)
recovers the exact registration intent, evidence, replayable key, and
acknowledged checkpoint write, and when `retained.observation.roots` contains
the dispatched `(job.drvPath, rule.output)` artifact path, a coherent retained
closure at the consuming store establishes usability of those roots. -/
public theorem open_dispatch_usable
    {J : CheckpointJournal} (port : Port J)
    {scope : J.Scope} {limits : Array Limit} {rules : Array Rule}
    {grant : J.Grant} {work : Descriptor}
    {source : Remote.PageHistory.Snapshot → Prop}
    {raw : List ByteArray} {stream xs : List (Journal.ReportAt (Iets.Report × String))}
    {state : Hydra.Realization.Registration.State Journal.Attempt (List String) String ByteArray}
    {attempts : List (Bool × List (Item ByteArray × Key))}
    (run : port.OpenRun scope limits rules grant work source raw xs state attempts)
    (aligned : port.Aligned raw stream)
    {rule : Rule} {job : Iets.Job} {path : Option String} {line : String}
    {earlier rest : List (Journal.ReportAt (Iets.Report × String))} {ordinal : Nat}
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
      let item : Item ByteArray := ⟨⟨port.parentAttempt grant, rule.name, rule.output⟩, ordinal, bytes⟩
      port.buildEvidence limits rules grant ⟨work.attempt, ⟨J.grantCall grant, work.source, work.authority⟩,
        ordinal, rule.name, job⟩ rule.output = .ok bytes ∧
      (item, key) ∈ port.savedCalls attempts ∧ recorded state item key ∧
      (∀ bound, state.ensure bound item = (.registered key, state)) ∧
      port.DispatchedWrite scope grant item key) ∧
    (artifact ∈ retained.observation.roots ∧ path = some artifact.path ∧
      Hydra.AddressedClosure.usable declared resolution accepted
        {root | root ∈ retained.observation.roots}) :=
  ⟨port.open_selected run aligned found fresh chosen output,
   rootOf.1, rootOf.2, retained.usable coherent⟩

end Hydra.Controller.NamedEvaluationMaterialization.Visit
