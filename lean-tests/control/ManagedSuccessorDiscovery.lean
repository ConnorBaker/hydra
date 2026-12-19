import HydraQueuePostgres.NamedEvaluationMaterialization.Roster
import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledConfig
import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Discovery
import HydraQueuePostgresLaws.NamedEvaluationMaterialization
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Roster
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor.Discovery

open Lean Hydra Hydra.Completion Hydra.Controller Hydra.Evaluator
open NamedEvaluationMaterialization.Postgres

private def check (ok : Bool) (reason : String) : IO Unit :=
  unless ok do throw (IO.userError reason)

private def reject (op : IO α) : IO Unit := do
  let .error _ ← op.toBaseIO | throw (IO.userError "accepted invalid successor history")

private def reopen (psql : System.FilePath) (cfg : Json) (target : JournalAuthority.Id) : IO Roster.Config := do
  let project ← IO.ofExcept (cfg.getObjValAs? String "project")
  let jobset ← IO.ofExcept (cfg.getObjValAs? String "jobset")
  let scope := (toJson (project, jobset)).compress
  let c ← IO.ofExcept (cfg.getObjValAs? ScheduledConfig.Config "managedWarmQueue")
  let openHistory := fun (h : ScheduledConfig.History) scopes mode => do
    let observed ← h.open psql scopes mode
    return (⟨(h.registry.connection psql).transaction, (h.ledger.connection psql).transaction,
      observed.config⟩ : ManagedWarm.Ledger)
  let e ← openHistory c.evaluator #[scope] .ordinary
  let d ← openHistory c.destination #[] .managedWarm
  let #[worker] := c.rule.placements | throw (IO.userError "expected one worker")
  return ⟨⟨e, d, ⟨c.wireHistory, c.scope, worker.claimant⟩, c.rule⟩, scope, c.evaluationPlacement, false, some (target, false)⟩

def main (args : List String) : IO Unit := do
  let [psql, settings] := args | throw (IO.userError "expected psql and protected configuration")
  let cfg ← IO.ofExcept (Json.parse (← IO.FS.readFile settings))
  let route ← IO.ofExcept (cfg.getObjVal? "managedSuccessor")
  let target ← IO.ofExcept (JournalAuthority.parse (← IO.ofExcept (route.getObjValAs? String "authority")))
  let a ← reopen psql cfg target
  let b ← reopen psql cfg target
  let original ← IO.ofExcept (JournalAuthority.parse a.link.rule.authority)
  let discover := fun (c : Roster.Config) => Successor.discover c.link c.scope c.placement original target
  let verify := fun (c : Roster.Config) token => do
    let some d ← discover c token | throw (IO.userError "missing transfer for registered parent")
    let r := d.receipt
    let i := d.intent
    let work := d.producer
    check (i.trigger.token == token && i.trigger.scope == c.scope &&
      i.trigger.run.attempt == r.retained.attempt && i.frontier == 2 &&
      r.retained.reports.map (·.ordinal) == #[0, 1] &&
      r.retained.reports[0]?.map (·.report.2) == r.retained.reports[1]?.map (·.report.2) &&
      work.authority == target.val && work.attempt.invocation == i.trigger.run.attempt.invocation &&
      work.attempt.number == i.attempt && work.operation == i.token &&
      r.successor.key == r.original.call.key && r.successor.operation == i.operation &&
      d.decision.charged == some true && d.active == (token == "fast".toUTF8))
      "crossed trigger, frozen reports, producer or current grant"
    return d
  -- Suspend one visit after its discovery. A second connection can finish
  -- the same logical turn. Exactly one marker comparison may advance.
  let ready ← IO.mkRef (none : Option Successor.Discovery)
  let resume ← IO.mkRef false
  let peer ← IO.asTask (prio := .dedicated) (Roster.runOnce a fun token => do
    let d ← verify a token
    ready.set (some d)
    for _ in [:2000] do
      if ← resume.get then break
      IO.sleep 10
    check (← resume.get) "coordinator release timed out"
    return d.active)
  try
    for _ in [:2000] do
      if (← ready.get).isSome || (← IO.hasFinished peer) then break
      IO.sleep 10
    let some earlier ← ready.get | throw (IO.userError "first coordinator failed")
    let some won ← Roster.runOnce b fun token => do
      let d ← verify b token
      check (d.producer == earlier.producer && d.receipt.successor == earlier.receipt.successor &&
        d.intent.token == earlier.intent.token) "competing discovery changed authority"
      return d.active
      | throw (IO.userError "missing competing turn")
    let .ok false := won.outcome | throw (IO.userError "reactivated cancelled successor")
    check (won.advanced && won.invocation == 1) "missed original roster order"
  finally resume.set true
  let some lost ← IO.ofExcept (← IO.wait peer) | throw (IO.userError "missing superseded turn")
  let .ok false := lost.outcome | throw (IO.userError "changed cancelled history")
  check (!lost.advanced && lost.invocation == 1) "two advancing readers"
  let some ordinary ← Roster.runOnce b fun token => do
    check (token == "next".toUTF8 && (← discover b token).isNone) "invented a replacement"
    return false
    | throw (IO.userError "missing ordinary turn")
  check (ordinary.advanced && ordinary.outcome.isOk) "misclassified ordinary grant"
  let some last ← Roster.runOnce a fun token => return (← verify a token).active
    | throw (IO.userError "missing last turn")
  let .ok true := last.outcome | throw (IO.userError "missing pending successor")
  check (last.advanced && last.invocation == 3) "skipped pending successor"
  let token := "fast".toUTF8
  reject (Successor.discover a.link a.scope a.placement original original token)
  reject (discover {a with scope := "another"} token)
  reject (discover {a with placement.operation := 99} token)
  for relation in ["report_successors", "recoverable_grants", "report_cursor"] do
    let hide : Hydra.Sql.Postgres.Transaction := fun sql ro => do
      if sql.contains "s.request_id IS NULL AND g.request_id IS NULL" then
        let table := "hydra_resource_reserved." ++ relation
        return ← a.link.evaluator.writer (sql.replace table s!"(SELECT * FROM {table} WHERE false)") ro
      a.link.evaluator.writer sql ro
    let .error (.userError "incomplete managed successor history") ←
        (discover {a with link.evaluator.writer := hide} token).toBaseIO
      | throw (IO.userError s!"missing {relation} permitted ordinary fallback")
  let tamper : Hydra.Sql.Postgres.Transaction := fun sql ro => do
    if sql.contains "s.request_id IS NULL AND g.request_id IS NULL" then
      return ← a.link.evaluator.writer (sql.replace "encode(g.descriptor, 'hex')" "'ff'") ro
    a.link.evaluator.writer sql ro
  let .error (.userError "invalid successor descriptor") ←
      (discover {a with link.evaluator.writer := tamper} token).toBaseIO
    | throw (IO.userError "malformed successor descriptor did not stop discovery")
  let missing : Hydra.Sql.Postgres.Transaction := fun sql ro => do
    if sql.contains "SELECT EXISTS (SELECT FROM hydra_resource_reserved.report_successors" then return "f"
    a.link.evaluator.writer sql ro
  let .error (.userError "missing successor transfer") ←
      (discover {a with link.evaluator.writer := missing} token).toBaseIO
    | throw (IO.userError "discovery ignored the immutable receipt")
  IO.println "Independent roster readers rediscovered the active and cancelled successors without operator files"
