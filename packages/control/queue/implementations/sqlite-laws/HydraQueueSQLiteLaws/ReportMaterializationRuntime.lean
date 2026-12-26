module

public import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Recovery

/-! System-level report-materialization runtime refinement laws composing
open-range durable runs, partial-page recovery across competing writers,
SQLite readback agreement, drained-history replay, and acknowledged scheduler
returns. -/

namespace Hydra.SystemLaws.Queue.ReportMaterializationRuntime

open Hydra.Completion (Key)
open Hydra.Completion.ResourceReservation (Limit Store)
open Hydra.Completion.ResourceReservedSQLite (RecordedGrant)
open Hydra.Controller.RemoteEvaluationWork
open Hydra.Controller.ReportMaterialization
open Hydra.Controller.NamedEvaluationMaterialization
open Hydra.Controller.NamedEvaluationMaterialization.Visit
open Hydra.Evaluator
open Hydra.Evaluator.Journal (ReportAt)
open Hydra.Protocol.ReportMaterialization (recorded)
open Hydra.WP

local notation "Writer" => Hydra.Controller.RealizationHandoff.Registry Journal.Attempt (List String) String ByteArray
local notation "Batch" => Journal.Page ByteArray (Iets.Report × String) IetsJournal.TerminalOutcome
local notation "Model" => Hydra.Realization.Registration.State Journal.Attempt (List String) String ByteArray
local notation "Row" => ReportAt (Iets.Report × String)
local notation "Pairs" => List (Visit.Item ByteArray × Key)
local notation "Attempts" => List (Bool × Pairs)

/-- Across an open-range durable run, the committed prefix matches the
authenticated producer stream at the published-pass frontier, while every
selected first output occurrence recovers its exact ordinal, encoded evidence,
recorded parent binding, idempotent replay, and checkpoint write. -/
public theorem open_run_selected_and_frontier
    {sqlite ledger : System.FilePath} {scope : SQLite.Scope}
    {limits : Array Limit} {rules : Array Rule} {grant : RecordedGrant}
    {work : Descriptor} {source : Remote.PageHistory.Snapshot → Prop}
    {raw : List ByteArray} {stream xs : List Row} {state : Model} {attempts : Attempts}
    (run : OpenRun sqlite ledger scope limits rules grant work source raw xs state attempts)
    (aligned : Aligned raw stream)
    {rule : Rule} {job : Iets.Job} {path : Option String} {line earlier rest ordinal}
    (found : xs = earlier ++ ⟨ordinal, ⟨rule.name, .ok job⟩, line⟩ :: rest)
    (fresh : rule.name ∉ earlier.map (·.report.1.name))
    (chosen : rule ∈ rules) (output : (rule.output, path) ∈ job.outputs) :
    xs = stream.take (attempts.filter Prod.fst).length ∧
      (savedCalls attempts).map Prod.fst = Visit.requests limits rules grant work xs ∧
      (∀ p ∈ attempts.flatMap Prod.snd, recorded state p.1 p.2) ∧
      ordinal = earlier.length ∧ ∃ bytes key,
        let item : Visit.Item ByteArray := ⟨⟨parent grant, rule.name, rule.output⟩, ordinal, bytes⟩
        build limits rules grant ⟨work.attempt, ⟨grant.call, work.source, work.authority⟩,
          ordinal, rule.name, job⟩ rule.output = .ok bytes ∧
        (item, key) ∈ savedCalls attempts ∧ recorded state item key ∧
        (∀ bound, state.ensure bound item = (.registered key, state)) ∧
        ∃ journal registry prior before page s t u v calls,
          Opened sqlite ledger journal ∧ journal.scope = scope ∧
          Registered registry limits rules grant work prior page.reports s t ∧
          Runtime.Rounds registry (fun _ _ => pure ()) s calls t ∧ (item, key) ∈ calls ∧
          registry.ensure item u = .ok (.registered key) v ∧
          CheckpointWrite journal grant before page t true true := by
  obtain ⟨prefixEq, reqs, allRec⟩ := run.frontier aligned
  exact ⟨prefixEq, reqs, allRec, run.selected aligned found fresh chosen output⟩

/-- Once a materialization history has drained to the terminal marker's report
count, it covers the entire stream and replays every previously issued parent
receipt idempotently even at an exhausted allocation bound. -/
public theorem history_drained_replays_all
    {sqlite ledger : System.FilePath} {scope : SQLite.Scope}
    {limits : Array Limit} {rules : Array Rule} {grant : RecordedGrant}
    {work : Descriptor} {stream xs : List Row} {outcome : IetsJournal.TerminalOutcome}
    {pos : SQLite.Position} {state : Model} {all saved : Pairs}
    (history : History sqlite ledger scope limits rules grant work stream outcome xs pos state all saved)
    {m} (seen : pos.terminal = some m) (done : pos.next = m.reportCount) :
    xs = stream ∧ saved.map Prod.fst = Visit.requests limits rules grant work stream ∧
      ∀ p ∈ all, p ∈ saved ∧ ∀ upper, state.ensure upper p.1 = (.registered p.2, state) :=
  history.drained seen done

/-- Matching a SQLite readback range against a common continuation of the
parent registry recovers the exact committed row prefix, receipt key prefix,
and retained terminal seal, even when a competing writer supplied the range. -/
public theorem pass_readback_common_continuation
    {sqlite ledger : System.FilePath} {scope : SQLite.Scope}
    {journal reopened : SQLite.Journal} {registry : Writer}
    {limits : Array Limit} {rules : Array Rule} {grant : RecordedGrant} {work : Descriptor}
    {stream xs ys : List Row} {outcome : IetsJournal.TerminalOutcome}
    {before after : SQLite.Position} {state final current : Model}
    {all saved more receipts pairs hidden : Pairs}
    {page : Batch} {prior : SQLite.Rows} {s t u r z : World}
    {complete : Bool} {lost : Option (Visit.Item ByteArray)}
    {left right : List (Nat × Visit.Item ByteArray)}
    (pass : Pass registry limits rules grant work prior page.reports s t complete pairs lost)
    (effect : Hidden lost hidden)
    (earlier : History sqlite ledger scope limits rules grant work stream outcome xs before state all saved)
    (opened : Opened sqlite ledger journal) (pinned : journal.scope = scope)
    (lookup : Lookup sqlite ledger scope grant xs before.next page.reports u)
    (read : journal.prior grant page.reports u = .ok prior s)
    (bounds : ∀ row ∈ prior, row.ordinal < before.next)
    (source : xs ++ page.reports.toList <+: stream)
    (linear : Linear state (pairs ++ hidden) final)
    (later : History sqlite ledger scope limits rules grant work stream outcome ys after current more receipts)
    (common : Runtime.history final left = Runtime.history current right)
    (handle : Opened sqlite ledger reopened) (same : reopened.scope = scope)
    (matched : reopened.readback grant before page.reports page.terminal r = .ok (some after) z) :
    Recorded sqlite ledger scope grant before page.reports page.terminal r z after ∧
      xs ++ page.reports.toList <+: ys ∧ saved ++ (pairs ++ hidden) <+: receipts ∧
      (∀ m, page.terminal = some m → after.terminal = some m) ∧
      ∀ p ∈ saved ++ (pairs ++ hidden), recorded current p.1 p.2 :=
  pass.readback effect earlier opened pinned lookup read bounds source linear later common handle same matched

/-- An acknowledged append on a ready consumer handle witnesses the actual
scheduler return and preserves exact prior-ordinal bounds. -/
public theorem ready_acknowledged_advances
    {ε : Type} {sqlite _ledger : System.FilePath}
    {registrations : RegistrationSource} {store : Store}
    {resolve : String → Option (Endpoint ε)} {endpoint : Endpoint ε}
    {config : Config} {journal : SQLite.Journal} {registry : Writer}
    {limits : Array Limit} {rules : Array Rule} {grant : RecordedGrant} {work : Descriptor}
    {entry a b c s t u : World} {before : SQLite.Position} {page : Batch} {prior : SQLite.Rows}
    (ready : Ready sqlite registrations store resolve endpoint config rules grant work entry a)
    (position : journal.position grant a = .ok before b)
    (polled : Remote.pollFresh (admittedReader journal grant work before endpoint.reader)
      work.attempt work.source before.next before.terminal 1 b = .ok (.ok page) c)
    (proceed : (page.reports.isEmpty && page.terminal.isNone) = false)
    (read : journal.prior grant page.reports c = .ok prior s)
    (bounds : ∀ row ∈ prior, row.ordinal < before.next)
    (done : Submitted sqlite registrations journal registry limits rules grant work prior before page s t (.ok () u)) :
    Returned sqlite registrations store resolve journal registry limits config grant entry u :=
  ready.acknowledged position polled proceed read bounds done

end Hydra.SystemLaws.Queue.ReportMaterializationRuntime
