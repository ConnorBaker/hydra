module

public import HydraFoundation.Cli
public import HydraNotificationsPostgres.Postgres
public import HydraNotificationsSQLite.SQLite
public import HydraWeb.Jobsets.Notifications
public import HydraWeb.Jobsets.Remote

/-! Notification ledger provisioning helpers for the web gateway CLI. -/

public section

namespace Hydra.Web.Runtime.Notifications

open Hydra.Web

def provisionSQLite (database : System.FilePath) : IO Unit := do
  unless database.isAbsolute do
    throw (IO.userError "notification provisioning requires an absolute database path")
  let some configured ← IO.getEnv "HYDRA_WEB_SQLITE"
    | throw (IO.userError "set HYDRA_WEB_SQLITE to the absolute SQLite client path")
  let executable := System.FilePath.mk configured
  unless executable.isAbsolute do
    throw (IO.userError "notification provisioning requires an absolute SQLite client path")
  let history ← Hydra.Controller.Notifications.SQLite.provision executable database
  IO.println history.identity

def provisionPostgres (serviceFile service : String) : IO Unit := do
  let writer ← Jobsets.BuildNotifications.postgresService ⟨service, serviceFile⟩
  let history ← Hydra.Controller.Notifications.Postgres.provision writer
  IO.println history.identity

def provisionPostgresSource (file : String) : IO Unit := do
  let remote ← Hydra.Cli.readJsonWith file fun config =>
    Hydra.Config.decodeObj config (Hydra.Config.field (α := Jobsets.RemoteConfig) · "remote")
  IO.println (← remote.provisionNotificationSource)

end Hydra.Web.Runtime.Notifications
