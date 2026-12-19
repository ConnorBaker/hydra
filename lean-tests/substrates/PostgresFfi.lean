import HydraSqlPostgresFfi.Connection

open Hydra.Sql.PostgresFfi

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do
    throw (IO.userError message)

private def requireFailure {α : Type} (action : IO α) (message : String) : IO Unit := do
  match ← action.toBaseIO with
  | .ok _ => throw (IO.userError message)
  | .error _ => pure ()

def main (args : List String) : IO Unit := do
  -- Reject relative service file paths and invalid or empty service names.
  requireFailure
    (validateService "relative/pg_service.conf" "hydra")
    "expected relative service file path to be rejected"
  requireFailure
    (validateService "/nonexistent/pg_service.conf" "")
    "expected empty service name to be rejected"
  requireFailure
    (validateService "/nonexistent/pg_service.conf" "bad service!")
    "expected invalid service name characters to be rejected"

  -- Reject embedded NUL bytes and nonexistent service configuration without leaking credentials.
  requireFailure
    (Connection.open "/nonexistent/hydra_pg_service.conf\x00" "hydra")
    "expected embedded NUL in service file path to be rejected"
  requireFailure
    (Connection.open "/nonexistent/hydra_pg_service.conf" "hydra_nonexistent")
    "expected open on nonexistent service config to fail"

  -- When invoked with `<service-file> <service-name>`, exercise live persistent connections.
  match args with
  | [serviceFile, serviceName] =>
    Connection.withConnection serviceFile serviceName fun conn => do
      let one ← conn.queryLines "SELECT 1;"
      require (one == "1") s!"expected SELECT 1 to return 1, got {one}"
      let paramVal ← conn.queryLinesParams "SELECT coalesce($1, 'none'), $2;" #[none, some "ok"]
      require (paramVal == "none|ok") s!"unexpected parameterized result: {paramVal}"
      conn.close
      conn.close
      requireFailure (conn.queryLines "SELECT 1;") "expected closed connection query to fail"
  | _ => pure ()

  IO.println "PostgresFfi: all persistent postgres-ffi checks passed"
