import HydraElasticityPostgres.Managed
import HydraQueuePostgres.NamedEvaluationMaterialization.Roster.Group
import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledConfig
import HydraRegistryPostgres.RealizationRegistration
import HydraQueuePostgresLaws.NamedEvaluationMaterialization
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Roster

open Lean Hydra Hydra.Completion Hydra.Controller Hydra.Controller.DurableQueue
open NamedEvaluationMaterialization.Postgres PostgresAdmission.Identity

private def check (ok : Bool) (reason : String) : IO Unit :=
  unless ok do throw (IO.userError reason)

private def reject (op : IO α) : IO Unit := do
  let .error _ ← op.toBaseIO | throw (IO.userError "accepted a changed or missing group roster")

private def jobsetScope := (toJson ("demo", "ci")).compress
private def pin (c : Char) := String.ofList (List.replicate 64 c)
private def limits : Array ResourceReservation.Limit := #[⟨"cpu", 2⟩]
private def rule : NamedEvaluationMaterialization.Rule :=
  { authority := "hydra-journal-v1:" ++ pin 'e', profile := "source", name := ["early"], output := "out"
    originStore := "local", placements := #[
      { id := "first", worker := "left", operation := 81, claimant := 19, profile := "ci",
        targetStore := "local", demand := #[⟨"cpu", 1⟩] },
      { id := "second", worker := "right", operation := 82, claimant := 20, profile := "ci",
        targetStore := "local", demand := #[⟨"cpu", 1⟩] }] }

private def prepare (tx : Sql.Postgres.Transaction) (c : Config)
    (mode : ResourceReservedPostgres.Mode) : IO Unit := do
  discard <| PostgresJobsetRunRegistry.openWith tx
  discard <| PostgresRealizationRegistration.openWith tx firstRealization lastRealization
  provisionSource tx c
  provisionLedger tx tx c mode
  provisionCaller tx tx c mode
  provisionEnrollment tx tx c mode

-- Reconstruct both protected service clients from configuration alone.
private def replica (psql services : String) (pins : String × String) : IO Roster.Group.Config := do
  let openLedger := fun name history a b scopes mode => do
    let target : Sql.Postgres.ServiceTarget := ⟨name, services⟩
    let source : ScheduledConfig.History :=
      ⟨target, target, pin a, pin b, history, name, limits, none, none⟩
    let saved ← source.open psql scopes mode
    let tx := (target.connection psql).transaction
    return (⟨tx, tx, saved.config⟩ : ManagedWarm.Ledger)
  let evaluator ← openLedger "evaluation" pins.1 '1' '2' #[jobsetScope] .ordinary
  let destination ← openLedger "destination" pins.2 '3' '4' #[] .managedWarm
  return ⟨⟨evaluator, destination, ⟨pin 'b', pin 'c'⟩, rule⟩, jobsetScope,
    ⟨"eval", 3, 4, #[⟨"cpu", 1⟩]⟩, false⟩

private def install (psql services : String) : IO (String × String) := do
  let tx := fun name => ((⟨name, services⟩ : Sql.Postgres.ServiceTarget).connection psql).transaction
  let store ← ResourceReservedPostgres.openWith (tx "evaluation") "evaluation" limits
  let some ledger := store.authority.lineage | throw (IO.userError "missing evaluation lineage")
  let fleet ← WarmPool.Postgres.Managed.provision (tx "destination")
    ⟨"", pin 'b', "destination", limits, pin 'c', #[19, 20]⟩
  let pins := (ledger.identity, fleet.history)
  let c ← replica psql services pins
  prepare c.link.evaluator.writer c.link.evaluator.config .ordinary
  prepare c.link.destination.writer c.link.destination.config .managedWarm
  ManagedWarm.installGroup c.link
  reject (Roster.Group.next c)
  Roster.Group.install c
  reject (Roster.Group.install c)
  return pins

private def controls (c : Roster.Group.Config) : IO Unit := do
  check (← Roster.Group.next c).isNone "fresh group was not empty"
  let reversed := { c with link.rule.placements := rule.placements.reverse }
  reject (Roster.Group.verify reversed)
  let single : ManagedWarm.Link := ⟨c.link.evaluator, c.link.destination, ⟨pin 'b', pin 'c', 19⟩,
    {rule with placements := rule.placements.take 1}⟩
  reject (Roster.next ⟨single, jobsetScope, c.placement, false, none⟩)
  let original := Roster.Group.marker c (1, 2)
  for other in [reversed, {c with scope := "other"}, {c with placement.operation := 9},
      {c with trustDirectSuccess := true}, {c with link.route.scope := pin 'd'},
      {c with link.destination.config.origin.evaluation := pin 'f'},
      {c with link.evaluator.config.origin.realization := pin 'f'}] do
    check (!((Roster.Group.cursor other).validate original).isOk) "accepted a foreign group marker"
    reject (Roster.Group.next other)

private def visit (c : Roster.Group.Config) (name : String)
    (f : IO Bool := pure false) : IO Roster.Result := do
  let some result ← Roster.Group.runOnce c (fun token => do
    check (token == name.toUTF8) "wrong token reached visitor"
    f) | throw (IO.userError "missing visit")
  return result

private def compete (first second : Roster.Group.Config) : IO Unit := do
  let registry ← Scheduled.registry first.link.evaluator
  let add := fun (name : String) => do
    let .accepted run ← registry.ensure jobsetScope.toUTF8 name.toUTF8 "request".toUTF8 name.toUTF8
      | throw (IO.userError "missing fresh trigger")
    return run.attempt.invocation
  let start ← add "one"
  let cut ← add "two"
  -- Losing access to the protected destination after the visit must
  -- leave this exact registration available to another replica.
  let unavailable ← IO.mkRef false
  let target : Sql.Postgres.Transaction := fun sql ro => do
    if ← unavailable.get then throw (IO.userError "lost group authority")
    first.link.destination.writer sql ro
  let .error denied ← (visit {first with link.destination.writer := target} "one" do
    unavailable.set true
    return false).toBaseIO | throw (IO.userError "advanced without rechecking the fleet")
  check (denied.toString.contains "lost group authority") "failed outside the protected recheck"
  let outer ← visit first "one" do
    -- The second poller reads the same revision while this visit is in flight.
    let task ← IO.asTask (prio := .dedicated) (visit second "one" do
      check ((← add "late") > cut) "late registration did not append"
      return true)
    let winner ← IO.ofExcept (← IO.wait task)
    check (winner.advanced && winner.invocation == start && (← IO.ofExcept winner.outcome))
      "independent poller failed to advance"
    return false
  check (!outer.advanced && outer.invocation == start && !(← IO.ofExcept outer.outcome))
    "stale comparison erased the attempt or advanced twice"
  let some next ← Roster.Group.next first | throw (IO.userError "lost unfinished cut")
  check (next.through == cut && next.trigger.run.attempt.invocation == cut)
    "late arrival displaced the retained cut"
  let tx := first.link.evaluator.writer
  let mask : Sql.Postgres.Transaction := fun sql ro => do
    let reply ← tx sql ro
    if !ro && sql.contains "UPDATE hydra_resource_reserved.trigger_cursor" && reply == "advanced" then
      throw (IO.userError "lost comparison reply")
    return reply
  let attempted ← IO.mkRef false
  let .error lost ← (visit {first with link.evaluator.writer := mask} "two" do
    attempted.set true
    return false).toBaseIO
    | throw (IO.userError "unmasked comparison")
  check ((← attempted.get) && lost.toString.contains "lost comparison reply") "failed before winning the comparison"

private def resume (c : Roster.Group.Config) : IO Unit := do
  let cursor := Roster.Group.cursor c
  let sql ← IO.ofExcept (PostgresCursor.statement cursor)
  let (revision, saved) ← IO.ofExcept (PostgresCursor.snapshot cursor (← c.link.evaluator.writer sql true))
  check (revision == 2 && saved == some (Roster.Group.marker c (2, 2)))
    "replacement lost the committed comparison or the original cut"
  let failed ← visit c "one" (throw (IO.userError "visit failed"))
  let .error cause := failed.outcome | throw (IO.userError "lost visitor error")
  check (failed.advanced && failed.invocation == 1 && cause.toString.contains "visit failed")
    "failed callback blocked the fresh traversal"
  for (name, expected) in [("two", 2), ("late", 3)] do
    let result ← visit c name
    check (result.advanced && result.invocation == expected && !(← IO.ofExcept result.outcome))
      "missing visit after replacement"

def main (args : List String) : IO Unit := do
  let [mode, psql, services, file] := args | throw (IO.userError "expected mode psql services pins")
  match mode with
  | "seed" =>
    let pins ← install psql services
    let first ← replica psql services pins
    controls first
    compete first (← replica psql services pins)
    IO.FS.writeFile file (toJson pins).compress
  | "resume" =>
    let pins ← IO.ofExcept <| fromJson? (← IO.ofExcept (Json.parse (← IO.FS.readFile file)))
    resume (← replica psql services pins)
  | _ => throw (IO.userError "expected seed or resume")
