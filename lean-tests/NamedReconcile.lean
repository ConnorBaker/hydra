import HydraCompletionApi.ResourceReservation.Json
import HydraCompletionPostgres.ResourceReserved
import HydraQueue.DurableQueue.RequestRange
import HydraQueuePostgres.RegistrationAdmission.Identity
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import HydraSqlPostgres.Service

/-! The operator provisions two independent histories and one retained
placement. A separate login runs only the installed ordinary issuer. -/

open Hydra.Completion Hydra.Controller Hydra.Controller.DurableQueue
open PostgresAdmission.Identity
open Lean (Json toJson)

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def limits : Array ResourceReservation.Limit := #[⟨"cpu", 3⟩]

private def item : RealizationHandoff.SelectedIntent :=
  let evidence := Json.mkObj [("placements", toJson #[Json.mkObj [
    ("id", toJson "build"), ("worker", toJson "builder"),
    ("claimant", toJson (19 : UInt64)), ("operation", toJson (73 : UInt64)),
    ("descriptor", toJson "compile"),
    ("demand", toJson #[Json.mkObj [("name", toJson "cpu"), ("units", toJson 2)]])]])]
  ⟨⟨⟨1, 0⟩, ["build"], "out"⟩, 0, evidence.compress.toUTF8⟩

private def setup (source ledger : Postgres.Transaction) (dir : System.FilePath) : IO Unit := do
  let store ← ResourceReservedPostgres.openWith ledger "ordinary" limits
  let some pin := store.authority.lineage | throw (IO.userError "missing history")
  let origin ← freshOrigin
  let config : Config := ⟨pin, origin, "ordinary", limits, #[]⟩
  discard <| PostgresJobsetRunRegistry.openWith source
  let registry ← PostgresRealizationRegistration.openWith source firstRealization lastRealization
  provisionSource source config
  provisionLedger source ledger config
  provisionCaller source ledger config
  provisionEnrollment source ledger config
  let .registered _ ← registry.ensure item | throw (IO.userError "missing realization")
  discard <| ledger "CREATE ROLE named_issuer LOGIN;
    GRANT USAGE ON SCHEMA hydra_resource_reserved, hydra_grant_proposals TO named_issuer;
    GRANT SELECT, INSERT, UPDATE ON ALL TABLES IN SCHEMA hydra_resource_reserved, hydra_grant_proposals
      TO named_issuer;
    REVOKE INSERT, UPDATE ON hydra_resource_reserved.proposal_enrollment FROM named_issuer" false
  discard <| source "GRANT USAGE ON SCHEMA hydra_jobset_run_registry, hydra_realization_registration
      TO named_issuer;
    GRANT SELECT ON ALL TABLES IN SCHEMA hydra_jobset_run_registry, hydra_realization_registration
      TO named_issuer;
    GRANT SELECT ON SEQUENCE hydra_jobset_run_registry.invocations TO named_issuer" false
  let some host ← IO.getEnv "PGHOST" | throw (IO.userError "expected socket")
  let port := (← IO.getEnv "PGPORT").getD "5432"
  let service := fun name db => s!"[{name}]\nhost={host}\nport={port}\ndbname={db}\nuser=named_issuer\n"
  IO.FS.writeFile (dir / "issuer.conf") (
    service "issuer_source" "issuer_source" ++ "target_session_attrs=read-write\n" ++
    service "issuer_ledger" "issuer_ledger" ++ "target_session_attrs=read-write\n" ++
    service "readonly" "issuer_source" ++ "options=-cdefault_transaction_read_only=on\n")
  IO.FS.writeFile (dir / "issuer.pins") s!"{pin.identity}:{origin.evaluation}:{origin.realization}"

private def snapshot (ledger : Postgres.Transaction) :=
  ledger "SELECT json_build_array(
    (SELECT json_agg(t) FROM hydra_resource_reserved.registration_cursor t),
    (SELECT json_agg(t) FROM hydra_grant_proposals.calls t),
    (SELECT json_agg(t) FROM hydra_resource_reserved.recoverable_requests t),
    (SELECT json_agg(t) FROM hydra_resource_reserved.recoverable_grants t),
    (SELECT json_agg(t) FROM hydra_resource_reserved.slot_grants t))" true

private def event (out : IO.Process.Output) (stage status : String) : IO Json := do
  for line in out.stdout.splitOn "\n" do
    if line.isEmpty then continue
    let row ← IO.ofExcept (Json.parse line)
    if row.getObjValAs? String "stage" == .ok stage && row.getObjValAs? String "status" == .ok status then
      check (row.getObjValAs? String "request" == .ok (toString firstRealization) &&
        row.getObjValAs? String "generation" == .ok "0" && row.getObjValAs? String "operation" == .ok "73")
        "changed proposal identity"
      return row
  throw (IO.userError s!"missing {stage} {status}: {out.stderr} {out.stdout}")

def main (args : List String) : IO Unit := do
  let [phase, runner, psql, lost, directory] := args | throw (IO.userError "expected issuer fixture arguments")
  let seed := phase == "seed"
  check (seed || phase == "recover") "unexpected phase"
  let dir := System.FilePath.mk directory
  let source := Postgres.transactionOn {cmd := psql, args := #["-d", "issuer_source"]}
  let ledger := Postgres.transactionOn {cmd := psql, args := #["-d", "issuer_ledger"]}
  if seed then setup source ledger dir
  let [history, evaluation, realization] := (← IO.FS.readFile (dir / "issuer.pins")).splitOn ":"
    | throw (IO.userError "missing issuer pins")
  let service := fun name => toJson (Hydra.Sql.Postgres.ServiceTarget.mk name (dir / "issuer.conf"))
  let config := Json.mkObj [
    ("registry", service "issuer_source"), ("ledger", service "issuer_ledger"),
    ("evaluationOrigin", toJson evaluation), ("realizationOrigin", toJson realization),
    ("evaluationScopes", toJson (#[] : Array String)), ("ledgerHistory", toJson history),
    ("pool", toJson "ordinary"), ("resourceLimits", toJson limits), ("admissionBatch", toJson 1)]
  let file := dir / "issuer.json"
  let run := fun (cfg : Json) client => do
    IO.FS.writeFile file cfg.compress
    IO.Process.output {cmd := runner, args := #[client, "unused", "unused", "reconcile", file.toString, "--once"]}
  let before ← snapshot ledger
  let readOnly ← run (config.setObjVal! "registry" (service "readonly")) psql
  check (readOnly.exitCode != 0 && readOnly.stderr.contains "expected a writable primary" &&
    (← snapshot ledger) == before) "read-only source alias was not rejected before effects"
  let stale ← freshOrigin
  for (field, bad) in [("evaluationOrigin", toJson stale.evaluation), ("ledgerHistory", toJson (evaluation.take 32).toString),
      ("evaluationScopes", toJson #["extra"]), ("registry", service "issuer_ledger"),
      ("ledger", service "issuer_source"), ("worker", toJson "builder"), ("admissionBatch", toJson 0)] do
    check ((← run (config.setObjVal! field bad) psql).exitCode != 0) s!"accepted changed {field}"
    check ((← snapshot ledger) == before) "invalid configuration moved the cursor, journal or authority"
  let store ← ResourceReservedPostgres.reopen ledger "ordinary" limits history
  let some pin := store.authority.lineage | throw (IO.userError "missing reopened history")
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"compile", #[⟨"cpu", 2⟩]⟩)
  let call : Hydra.GrantProposal.Call UInt64 UInt64 String :=
    ⟨⟨firstRealization, 0⟩, 73, ⟨19, none, descriptor⟩⟩
  let pending := ledger "SELECT count(*) FROM hydra_grant_proposals.calls WHERE receipt IS NULL" true
  if seed then
    let skipped ← run config psql
    check (skipped.exitCode == 0) skipped.stderr
    let row ← event skipped "authorization" "deferred"
    check (row.getObjValAs? String "reason" == .ok "policy" &&
      (← store.authority.held).isEmpty && (← pending) == "0") "unenrolled call was prepared or granted"
    retain source ledger ⟨pin, ⟨evaluation, realization⟩, "ordinary", limits, #[]⟩ call
      ⟨.realization item, "build", "builder"⟩
    let dropped ← run config lost
    check (dropped.exitCode != 0 && (← pending) == "1") "lost reply was treated as settled"
    discard <| event dropped "submission" "submissionUncertain"
  else
    check ((← pending) == "1") "pending call lost across restart"
    let recovered ← run config psql
    check (recovered.exitCode == 0) recovered.stderr
    let row ← event recovered "recovery" "grantReceipt"
    check (row.getObjValAs? String "assignment" == .ok "0" &&
      row.getObjValAs? String "journalSettlement" == .ok "settled") "missing recovered grant"
    let again ← run config psql
    check (again.exitCode == 0 && (← ledger "SELECT receipt FROM hydra_grant_proposals.calls" true) == "0")
      "journal lost the receipt on replay"
  let some dispatch ← store.authority.dispatch call.key | throw (IO.userError "missing dispatch")
  check (dispatch.operation == 73 && dispatch.claimant == 19 && dispatch.assignment == 0 &&
    dispatch.descriptor == descriptor && (← store.authority.held) == #[(call.key, 0)] &&
    (← store.capacity).map (·.held) == #[2]) "changed assignment, dispatch or charges"
  check ((← ledger "SELECT to_regclass('hydra_resource_reserved.launches') IS NULL" true) == "t")
    "ordinary admission installed a launch ledger"
