import HydraCompletionPostgres.Reserved
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import HydraWeb.Jobsets.EvaluationAdmission
import HydraWeb.Jobsets.PostgresMode

open Hydra.Completion Hydra.Controller Hydra.Evaluator
open Hydra.Web.Jobsets
open Hydra.Web.Jobsets.EvaluationAdmission (Pool PostgresPolicy openPostgres postgresPolicy)

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def reject (action : IO α) (reason : String) : IO Unit := do
  let .error error ← action.toBaseIO
    | throw (IO.userError s!"unexpected success while checking {reason}")
  require (error.toString.contains reason) s!"unexpected refusal while checking {reason}: {error}"

private abbrev Registry := JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray

private def setup (execute : Hydra.Sql.Postgres.Transaction) : IO Registry := do
  let registry ← PostgresJobsetRunRegistry.openWith execute
  discard (PostgresRealizationRegistration.openWith execute 0 100)
  discard (Postgres.openGuardedWith execute)
  return registry

private def policy (scope : Option String) (authorities := #["journal-a", "journal-b"])
    (managed := false) (slots := 1) : IO PostgresPolicy :=
  IO.ofExcept (postgresPolicy (some (⟨"evaluations", slots⟩, authorities)) managed scope)

private def openGateway (execute : Hydra.Sql.Postgres.Transaction) (scope : Option String) (selected : PostgresPolicy) :
    IO (Option Pool) :=
  openPostgres execute selected (PostgresMode.statement none scope selected.poolBinding)

private def requirePool (execute : Hydra.Sql.Postgres.Transaction) (scope : Option String) (selected : PostgresPolicy) :
    IO Pool := do
  let some pool ← openGateway execute scope selected
    | throw (IO.userError "configured gateway did not acquire the evaluation adapter")
  return pool

private def noPool (execute : Hydra.Sql.Postgres.Transaction) : IO Unit := do
  require ((← execute "SELECT to_regnamespace('hydra_reserved_evaluation') IS NULL" true) == "t")
    "refused bootstrap left a provisioning schema"

private def endpoint : Grpc.Endpoint := ⟨"127.0.0.1", 1, 100⟩
private def profile : Profiles.Profile := ⟨"fixture", "source", #[], none⟩

private def producer (pool : Pool) (authority : String) (invocation : UInt64) (token : UInt8) :
    IO EvaluationAdmission.Producer :=
  pool.producer authority endpoint ⟨⟨invocation, 0⟩, profile.key⟩ (profile.binding "/fixture-iets")
    ⟨Array.replicate 32 token⟩

private def checkGrant (execute inspect : Hydra.Sql.Postgres.Transaction) (scope : Option String) : IO Unit := do
  let configured ← policy scope
  let equivalent ← policy scope #["journal-b", "journal-a", "journal-a"]
  let lost := "fixture lost the committed evaluation grant response"
  let cut : Hydra.Sql.Postgres.Transaction := fun statement readOnly => do
    let reply ← execute statement readOnly
    if statement.startsWith "SELECT hydra_reserved_evaluation.reserve_slot_grant(" then throw (IO.userError lost)
    return reply
  let opening ← IO.asTask (prio := .dedicated) (requirePool cut scope configured)
  let pool ← requirePool execute scope equivalent
  let firstPool ← IO.ofExcept (← IO.wait opening)
  let first ← producer firstPool "journal-a" 7 81
  reject (producer pool "journal-other" 7 81) "outside the configured pool"
  reject first.start lost
  let reopened ← requirePool execute scope configured
  let exact ← producer reopened "journal-a" 7 81
  exact.checkOpen
  reject ((← producer reopened "journal-a" 7 82).checkOpen) "no matching grant"
  reject ((← producer reopened "journal-b" 7 81).checkOpen) "no matching grant"
  reject ((← producer reopened "journal-b" 8 82).start) "Waiting for an evaluator slot"
  let held ← inspect "SELECT request_id FROM hydra_reserved_evaluation.slot_grants WHERE held" true
  require (held == "7") "response loss or a mismatched caller changed the held grant"
  reject (PostgresMode.bind execute none scope) "different"
  let differentRoster ← policy scope #["journal-a", "journal-c"]
  reject (openPostgres execute differentRoster) "different evaluator admission policy"
  let differentLimit ← policy scope (slots := 2)
  reject (openPostgres execute differentLimit) "different evaluator admission policy"
  let differentExecution ← policy scope (managed := true)
  reject (openPostgres execute differentExecution) "different evaluator admission policy"
  let differentScope ← policy (if scope.isNone then some "fixture" else none)
  reject (openPostgres execute differentScope) "different evaluator admission policy"

private def checkRace (execute : Hydra.Sql.Postgres.Transaction) : IO Unit := do
  let pooled ← policy none
  let ordinary ← IO.ofExcept (postgresPolicy none)
  let optIn ← IO.asTask (prio := .dedicated) (openGateway execute none pooled)
  let direct ← (openGateway execute none ordinary).toBaseIO
  match ← IO.wait optIn, direct with
  | .ok (some _), .error loser =>
    require (loser.toString.contains "different") s!"ordinary startup lost for an unrelated reason: {loser}"
    discard (requirePool execute none pooled)
  | .error loser, .ok none =>
    require (loser.toString.contains "different") s!"pooled startup lost for an unrelated reason: {loser}"
    noPool execute
  | _, _ => throw (IO.userError "ordinary and pooled gateways did not choose exactly one startup mode")

private def checkHistory (execute : Hydra.Sql.Postgres.Transaction) (registry : Registry) : IO Unit := do
  let pooled ← policy none
  let ordinary ← IO.ofExcept (postgresPolicy none)
  let failure := "fixture aborted bootstrap before its commit"
  let cut : Hydra.Sql.Postgres.Transaction := fun statement readOnly =>
    execute (statement ++ s!"\nDO $fixture$ BEGIN RAISE EXCEPTION '{failure}'; END $fixture$;") readOnly
  reject (openGateway cut none pooled) failure
  noPool execute
  require ((← execute "SELECT to_regnamespace('hydra_web_gateway') IS NULL" true) == "t")
    "failure left the gateway policy behind"
  discard (ReservedPostgres.openEvaluationWith execute "separately provisioned pool" 2 "")
  reject (openGateway execute none pooled) "already owns a different slot pool"
  require ((← execute "SELECT to_regnamespace('hydra_web_gateway') IS NULL" true) == "t")
    "an incompatible pool left the gateway policy behind"
  let .accepted _ ← registry.ensure "old-scope".toUTF8 "old-trigger".toUTF8 "request".toUTF8 "binding".toUTF8
    | throw (IO.userError "fixture could not populate prior history")
  reject (openPostgres execute pooled) "requires an unused jobset registry"
  reject (openGateway execute none pooled) "used"
  require (← (openGateway execute none ordinary).map Option.isNone)
    "an ordinary gateway could not recover its existing history"
  require ((← execute "SELECT slots FROM hydra_reserved_evaluation.slot_pool WHERE singleton" true) == "2")
    "a refused gateway changed the earlier pool"

private def checkRouted (client : IO.Process.SpawnArgs) (database : String) : IO Unit := do
  let scope := "fixture"
  let writer : Promotion.Route := ⟨"writer", 0⟩
  let target : Postgres.Gate.Connection := ⟨client.cmd, database⟩
  let fixed := Hydra.Sql.Postgres.transactionOn client
  let execute := Postgres.routedTransaction scope (pure (some (writer, client)))
  require (← Postgres.Gate.provision target scope writer "SELECT 1 WHERE false") "route did not provision"
  discard (setup execute)
  checkGrant execute fixed (some scope)
  let configured ← policy (some scope)
  let pool ← requirePool execute (some scope) configured
  let exact ← producer pool "journal-a" 7 81
  let change : Promotion.Request := ⟨"close-fixture", scope, writer, ⟨"next", 1⟩, ⟨"fixture-lineage", 0⟩⟩
  require (← (Postgres.Gate.close target change "SELECT 1 WHERE false").map Option.isSome)
    "fixture did not close the route"
  reject exact.checkOpen "Hydra writer incarnation is closed or stale"
  reject exact.start "Hydra writer incarnation is closed or stale"
  reject (openGateway execute (some scope) configured) "Hydra writer incarnation is closed or stale"
  require ((← fixed "SELECT request_id FROM hydra_reserved_evaluation.slot_grants WHERE held" true) == "7")
    "a stale route changed the previously committed grant"

def main (args : List String) : IO Unit := do
  let [mode, psql, database] := args | throw (IO.userError "expected MODE PSQL DATABASE")
  let client : IO.Process.SpawnArgs := { cmd := psql, args := #["--dbname", database] }
  if mode == "routed" then
    checkRouted client database
  else
    let execute := Hydra.Sql.Postgres.transactionOn client
    let registry ← setup execute
    match mode with
    | "fixed" => checkGrant execute execute none
    | "race" => checkRace execute
    | "history" => checkHistory execute registry
    | _ => throw (IO.userError "expected fixed, routed, race, or history")
  IO.println s!"PostgreSQL evaluation admission checked {mode}"
