import HydraCompletionApi.ResourceReservation.Json
import HydraCompletionPostgres.ResourceReserved
import HydraSqlPostgres.Service

/-! Run the fixed-writer scheduler under an independent login.
NamedAdmission supplies the enrolled issuer and managed worker. -/

open Hydra.Completion
open Lean (Json toJson)

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def deny (action : IO α) : IO Unit := do
  check (!(← action.toBaseIO).isOk) "unexpected authority"

private def restricted (tx : Postgres.Transaction) (schemas : String) : IO Unit := do
  discard <| tx s!"GRANT USAGE ON SCHEMA {schemas} TO held_visitor;
    GRANT SELECT, INSERT, UPDATE ON ALL TABLES IN SCHEMA {schemas} TO held_visitor;
    GRANT USAGE ON ALL SEQUENCES IN SCHEMA {schemas} TO held_visitor" false

private def limits : Array ResourceReservation.Limit := #[⟨"io", 1⟩, ⟨"cpu", 3⟩]

private def settle (admin tx : Postgres.Transaction) : IO Unit := do
  let missing := String.ofList (List.replicate 32 'a')
  deny (ResourceReservedPostgres.reopen admin "probe" limits missing)
  check ((← admin "SELECT to_regnamespace('hydra_resource_reserved') IS NULL" true) == "t")
    "reopen installed a missing ledger"
  let owner ← ResourceReservedPostgres.openWith admin "probe" limits
  let some pin := owner.authority.lineage | throw (IO.userError "missing probe pin")
  restricted admin "hydra_resource_reserved"
  deny (tx "CREATE TABLE hydra_resource_reserved.denied (id bigint)" false)
  deny (ResourceReservedPostgres.reopen tx "probe" limits missing)
  deny (ResourceReservedPostgres.reopen tx "probe" #[] pin.identity)
  let store := (← ResourceReservedPostgres.reopen tx "probe" limits.reverse pin.identity).authority
  let key : Key := ⟨7, 0⟩
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"unused", #[⟨"cpu", 1⟩]⟩)
  store.reserve key
  let .grant (.recorded (.granted 0)) ← store.grant key 1 ⟨19, none, descriptor⟩
    | throw (IO.userError "missing scoped grant")
  let .committed ← store.resolve key 19 0 .cancelled | throw (IO.userError "missing cancellation")
  check ((← store.release key 0) && (← owner.authority.held).isEmpty)
    "failed settlement without schema creation privileges"

def main (args : List String) : IO Unit := do
  let [phase, runner, psql, nix, nixStore, dir] := args
    | throw (IO.userError "expected phase and scheduler tools")
  let base := System.FilePath.mk dir
  let file := base / "consumer.json"
  let services := base / "consumer.conf"
  let service := fun name => Hydra.Sql.Postgres.ServiceTarget.mk name services
  let admin := fun db => Postgres.transactionOn {cmd := psql, args := #["-d", db]}
  let ledger := admin "named_source"
  let empty := admin "named_round"
  let [id, evaluation, realization] ← (·.splitOn ":") <$> admin "named_admission"
    "SELECT value FROM public.fixture_pins" true | throw (IO.userError "missing issuer pins")
  let [history, token] := (← IO.FS.readFile (base / "worker-scope")).splitOn ":"
    | throw (IO.userError "missing activation")
  if phase == "seed" then
    let some host ← IO.getEnv "PGHOST" | throw (IO.userError "missing socket")
    let some port ← IO.getEnv "PGPORT" | throw (IO.userError "missing port")
    IO.FS.writeFile services (String.join (["named_source", "named_other", "named_child", "named_round"].map
      fun name => s!"[{name}]\nhost={host}\nport={port}\nuser=held_visitor\ndbname={name}\n"))
    discard <| empty "CREATE ROLE held_visitor LOGIN" false
    restricted ledger "hydra_resource_reserved, hydra_grant_proposals"
    restricted (admin "named_other") "hydra_jobset_run_registry, hydra_realization_registration"
    restricted (admin "named_child") "hydra_reserved_evidenced"
  let config := Json.mkObj [
    ("registry", toJson (service "named_other")), ("ledger", toJson (service "named_source")),
    ("evaluationOrigin", toJson evaluation), ("realizationOrigin", toJson realization),
    ("evaluationScopes", toJson #["consumer"]), ("ledgerHistory", toJson id),
    ("pool", toJson "paired"), ("resourceLimits", toJson limits),
    ("workerLedger", toJson (service "named_child")), ("workerHistory", toJson history),
    ("workerPool", toJson "child"), ("workerSlots", toJson (1 : Nat)),
    ("worker", toJson "builder"), ("token", toJson token),
    ("route", Json.mkObj [("host", toJson "127.0.0.1"), ("port", toJson (1 : Nat)),
      ("claimant", toJson (19 : UInt64))]),
    ("profile", toJson "ci"), ("systems", toJson #["x86_64-linux"]),
    ("realizationBatch", toJson (1 : Nat))]
  let run := fun cfg => do
    IO.FS.writeFile file (Json.compress cfg)
    IO.Process.output {cmd := runner, args := #[psql, nix, nixStore,
      "execute-realizations", file.toString, "--once"]}
  let revision := ledger "SELECT sum(revision) FROM hydra_resource_reserved.held_cursor" true
  let before ← revision
  if phase == "seed" then
    let result ← run config
    check (result.exitCode == 0) result.stderr
    for (field, value) in [("worker", toJson "other"), ("token", toJson evaluation),
        ("workerHistory", toJson id), ("ledgerHistory", toJson history),
        ("registry", toJson (service "named_source")), ("evaluationOrigin", toJson realization),
        ("workerLedger", toJson (service "named_round"))] do
      check ((← run (config.setObjVal! field value)).exitCode != 0) s!"accepted changed {field}"
    check ((← revision) == before &&
      (← empty "SELECT to_regnamespace('hydra_reserved_evidenced') IS NULL" true) == "t")
      "misrouted opening moved a marker or created an authority"
    settle empty ((service "named_round").connection psql).transaction
  else
    -- NamedAdmission cancels the slot after caching pending. Both this
    -- child and an unrelated lower row remain charged on the issuer.
    for error in ["named realization requires an exact launch descriptor",
        "managed grant unavailable or unsuccessful"] do
      let answer ← run config
      check (answer.exitCode != 0 && answer.stderr.contains error) answer.stderr
    check ((← revision).toNat? == before.toNat?.map (· + 2)) "refused visits lost cursor progress"
