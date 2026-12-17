import HydraSqlPostgres.Service

open Hydra.Sql.Postgres

private def check (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def refused (read : IO String) : IO Unit := do
  if let .ok result ← read.toBaseIO then
    throw (IO.userError s!"unexpected PostgreSQL read: {result.take 64}")

private def stalled (service : Service) (sql : String) : IO Unit := do
  let start ← IO.monoMsNow
  refused (service.readUntil (start + 500) sql)
  let elapsed := (← IO.monoMsNow) - start
  check (500 ≤ elapsed && elapsed < 4000) s!"{service.name} waited {elapsed}ms"

private def gone (program : String) (marker : System.FilePath) : IO Unit := do
  let pid := (← IO.FS.readFile marker).trimAscii.toString
  check pid.toNat?.isSome "missing client PID"
  for _ in [:50] do
    let result ← IO.Process.output {cmd := program, args := #["probe", pid]}
    if result.exitCode == 1 then return
    IO.sleep 20
  throw (IO.userError "timed-out client still present")

def main (args : List String) : IO Unit := do
  let [psql, serviceFile, program] := args
    | throw (IO.userError "expected psql, service file and test client")
  let real : Service := ⟨psql, serviceFile, "deadline"⟩
  let client := fun name => {real with psql := program, name}
  let marker := fun name => System.FilePath.mk s!"{serviceFile}.{name}"
  refused ((client "expired").readUntil (← IO.monoMsNow) "SELECT 1")
  check (!(← (marker "expired").pathExists)) "expired read started a client"
  let big := String.ofList (List.replicate 1048576 'x')
  for name in ["blocked", "delayed"] do
    stalled (client name) (if name == "blocked" then big else "SELECT 1")
    gone program (marker name)
  for name in ["warning", "failed", "invalid"] do
    refused ((client name).readUntil ((← IO.monoMsNow) + 5000) "SELECT 1")
  let result ← (client "duplex").readUntil ((← IO.monoMsNow) + 10000) big
  check (result == "ok") "incomplete duplex exchange"
  let read := fun sql => do real.readUntil ((← IO.monoMsNow) + 10000) sql
  check ((← read "SHOW transaction_read_only") == "on") "missing read-only transaction"
  check ((← read "SELECT current_setting('statement_timeout') <> '0'") == "t") "missing statement timeout"
  discard <| real.transaction "CREATE TABLE public.items (id int PRIMARY KEY); INSERT INTO public.items VALUES (1)" false
  refused (read "INSERT INTO public.items VALUES (2)")
  -- Disable the server timeout for this query to isolate the client deadline.
  stalled real "SET LOCAL statement_timeout = 0; SELECT pg_sleep(8)"
  check ((← read "SELECT id FROM public.items") == "1") "unexpected database state"
  discard <| real.transaction "INSERT INTO public.items VALUES (2)" false
  check ((← read s!"SELECT length('{big}')") == "1048576") "large request truncated"
  check ((← read "SELECT repeat('x', 1048576)") == big) "large response truncated"
  check ((← read "SELECT count(*) FROM public.items") == "2") "ordinary write did not commit"
  IO.println "PostgreSQL read deadlines covered connection and transfer waits"
