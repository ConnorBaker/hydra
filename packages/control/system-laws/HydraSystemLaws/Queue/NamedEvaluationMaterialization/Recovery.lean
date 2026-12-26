module

public import HydraAdmission.RemoteEvaluationWork
public import HydraCompletionApi.Completion
public import HydraCompletionApi.ResourceReservation
public import HydraEvaluation.IetsJournal.Reader
public import HydraEvaluationLaws.ReportRanges.Reader
public import HydraEvaluationLaws.ReportReordering
public import HydraFoundationProof.WP
public import HydraQueue.NamedEvaluationMaterialization.Selection
public import HydraQueue.ReportMaterialization.Core
public import HydraRegistryLaws.Execution.RealizationRegistration
public import HydraRegistryLaws.Protocol.ReportMaterialization
public import HydraStoreNixLaws.Retention

/-!
# Backend-neutral checkpoint journal port and remote report discovery refinement

Defines `CheckpointJournal` and `Port` abstracting durable report-checkpoint
histories, open-range visits, and admission provenance without depending on
SQLite. Composes reordered/replayed delivery accounting, named checkpoint
membership and origin attribution (`checkpoint_delivery_refines`), and
open-run selected dispatch paired with consuming-store closure usability
(`open_dispatch_usable`).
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

public abbrev Item (Evidence : Type) :=
  Hydra.Realization.Registration.Intent Journal.Attempt (List String) String Evidence

/-- Backend-neutral durable checkpoint-journal state and admission interface. -/
public structure CheckpointJournal where
  /-- Backend cursor position (next ordinal and optional terminal marker). -/
  Position : Type
  /-- Next unread ordinal at a checkpoint position. -/
  next : Position → Nat
  /-- Optional terminal marker retained at a checkpoint position. -/
  terminal : Position → Option (Journal.Terminal IetsJournal.TerminalOutcome)
  /-- Backend scope identity. -/
  Scope : Type
  /-- Backend handle type. -/
  Handle : Type
  /-- Backend recorded grant type. -/
  Grant : Type
  /-- Underlying grant proposal call. -/
  grantCall : Grant → GrantCall
  /-- Backend registration source predicate. -/
  Opened : Handle → Prop
  /-- Scope pinned on an opened handle. -/
  scopeOf : Handle → Scope

/-- Backend-neutral port capturing the checkpoint history, open-run dispatch,
and receipt provenance obligations consumed by `checkpoint_delivery_refines`
and `open_dispatch_usable`. -/
public structure Port (J : CheckpointJournal) where
  /-- Ordered parent request list for a row prefix. -/
  requests : Array Limit → Array Rule → J.Grant → Descriptor →
    List (Journal.ReportAt (Iets.Report × String)) → List (Item ByteArray)
  /-- Evidence builder for a selected output. -/
  buildEvidence : Array Limit → Array Rule → J.Grant →
    Core.AcceptedReport GrantCall ByteArray String Iets.Job → String → Except String ByteArray
  /-- Parent attempt identifier derived from a grant. -/
  parentAttempt : J.Grant → Journal.Attempt
  /-- Finite checkpoint history relation. -/
  History : J.Scope → Array Limit → Array Rule → J.Grant → Descriptor →
    List (Journal.ReportAt (Iets.Report × String)) → IetsJournal.TerminalOutcome →
    List (Journal.ReportAt (Iets.Report × String)) → J.Position →
    Hydra.Realization.Registration.State Journal.Attempt (List String) String ByteArray →
    List (Item ByteArray × Key) → List (Item ByteArray × Key) → Prop
  /-- Admission provenance witness for a positive registration in `History`. -/
  AdmittedOrigin : J.Scope → Array Limit → Array Rule → J.Grant → Descriptor →
    List (Journal.ReportAt (Iets.Report × String)) → SelectedIntent → Key → Prop
  /-- Checkpoint membership and idempotent replay for a positive registration. -/
  saved_iff : ∀ {scope limits rules grant work stream outcome xs pos state all saved intent key},
    History scope limits rules grant work stream outcome xs pos state all saved →
    (intent, key) ∈ all →
    ((intent, key) ∈ saved ↔ intent.ordinal < J.next pos) ∧
      ∀ upper, state.ensure upper intent = (.registered key, state)
  /-- Origin attribution for a positive registration. -/
  admitted_origin : ∀ {scope limits rules grant work stream outcome xs pos state all saved intent key},
    History scope limits rules grant work stream outcome xs pos state all saved →
    (intent, key) ∈ all →
    AdmittedOrigin scope limits rules grant work stream intent key
  /-- Complete coverage and replay at a drained seal. -/
  drained : ∀ {scope limits rules grant work stream outcome xs pos state all saved m},
    History scope limits rules grant work stream outcome xs pos state all saved →
    J.terminal pos = some m → J.next pos = m.reportCount →
    xs = stream ∧ saved.map Prod.fst = requests limits rules grant work stream ∧
      ∀ p ∈ all, p ∈ saved ∧ ∀ upper, state.ensure upper p.1 = (.registered p.2, state)
  /-- Open-run execution relation. -/
  OpenRun : J.Scope → Array Limit → Array Rule → J.Grant → Descriptor →
    (Remote.PageHistory.Snapshot → Prop) → List ByteArray →
    List (Journal.ReportAt (Iets.Report × String)) →
    Hydra.Realization.Registration.State Journal.Attempt (List String) String ByteArray →
    List (Bool × List (Item ByteArray × Key)) → Prop
  /-- Stream alignment predicate. -/
  Aligned : List ByteArray → List (Journal.ReportAt (Iets.Report × String)) → Prop
  /-- Calls saved across committed attempts. -/
  savedCalls : List (Bool × List (Item ByteArray × Key)) → List (Item ByteArray × Key)
  /-- Acknowledged checkpoint write witness for a dispatched item. -/
  DispatchedWrite : J.Scope → J.Grant → Item ByteArray → Key → Prop
  /-- Selected output dispatch proof on an open run. -/
  open_selected : ∀ {scope limits rules grant work source raw stream xs state attempts
      rule job path line earlier rest ordinal},
    OpenRun scope limits rules grant work source raw xs state attempts →
    Aligned raw stream →
    xs = earlier ++ ⟨ordinal, ⟨rule.name, .ok job⟩, line⟩ :: rest →
    rule.name ∉ earlier.map (·.report.1.name) →
    rule ∈ rules →
    (rule.output, path) ∈ job.outputs →
    ordinal = earlier.length ∧ ∃ bytes key,
      let item : Item ByteArray := ⟨⟨parentAttempt grant, rule.name, rule.output⟩, ordinal, bytes⟩
      buildEvidence limits rules grant ⟨work.attempt, ⟨J.grantCall grant, work.source, work.authority⟩,
        ordinal, rule.name, job⟩ rule.output = .ok bytes ∧
      (item, key) ∈ savedCalls attempts ∧ recorded state item key ∧
      (∀ bound, state.ensure bound item = (.registered key, state)) ∧
      DispatchedWrite scope grant item key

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
