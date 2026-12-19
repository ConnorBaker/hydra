module

public import HydraQueue.Directory.ExecutorDirectory
public import HydraDirectoryPostgres.ExecutorDirectory
public import HydraQueue.DurableQueue.PinnedRoutes
public import HydraQueueSQLite.DurableQueue.Pins
import HydraQueue.NamedEvaluationConsumer.Route
import HydraQueue.NamedRealizationConsumer.Route
import HydraEvaluationApi.JournalAuthority
import HydraFoundation.Config
import Std.Net.Addr

/-! Admission uses the consumers' configured destinations. Changing a
directory entry can withhold a grant but cannot reroute execution. The
trusted configuration must be shared with the actual consumers. -/

namespace Hydra.Controller.ExecutorDirectory.Admission

open Lean (Json fromJson?)

/-- Only omission disables the directory. Use the same PostgreSQL
connection environment as the management commands. -/
public def psql (json : Json) : Except String (Option System.FilePath) :=
  Hydra.Config.decodeObj json fun top =>
    match top.get? "executorDirectory" with
    | none => .ok none
    | some raw =>
      Hydra.Config.Validate.ofExcept <| Hydra.Config.decodeObj raw fun dir =>
        let pathCheck := (Hydra.Config.field (α := System.FilePath) dir "psql").andThen fun path =>
          Hydra.Config.Validate.ensure (path.isAbsolute && !path.toString.contains '\x00')
            "executorDirectory expects only an absolute psql path" (some path)
        Hydra.Config.rejectUnknownFields dir #["psql"] *> pathCheck

private def check (row : Json) (claimant : UInt64) (host : String) (port : Nat)
    (timeout : Option Nat) : Except String Unit :=
  Hydra.Config.decodeObj row fun obj =>
    (Hydra.Config.field (α := String) obj "claimant").andThen fun rawClaimant =>
      Hydra.Config.Validate.guard
        (rawClaimant == toString claimant && !host.trimAscii.isEmpty &&
          !host.contains '\x00' && 0 < port && port < UInt16.size && 0 < timeout.getD 5000)
        "expected canonical claimant, host, valid port and positive timeout"

/-- Each journal has one evaluator claimant. Each realization claimant
has one endpoint. A missing family admits no work of that kind. -/
public def roster (json : Json) : Except String (Std.HashMap Role Address) := do
  let (evaluators, workers) ← Hydra.Config.decodeObj json fun fields =>
    Prod.mk <$>
      Hydra.Config.fieldD (α := Array Json) fields "evaluators" #[] <*>
      Hydra.Config.fieldD (α := Array Json) fields "realizationWorkers" #[]
  let mut fixed := {}
  let mut journals : Std.HashSet String := {}
  for row in evaluators do
    let route ← fromJson? (α := NamedEvaluationConsumer.Route) row
    check row route.claimant route.host route.port route.timeoutMs
    unless !route.authority.trimAscii.isEmpty && !journals.contains route.authority &&
        (route.host == "localhost" || (Std.Net.IPv4Addr.ofString route.host).isSome) do
      throw "expected unique evaluator authorities with IPv4 endpoints"
    if route.enablePrelaunch.getD false then
      discard <| Hydra.Evaluator.JournalAuthority.parse route.authority
    else if route.authority.startsWith Hydra.Evaluator.JournalAuthority.marker then
      throw "enable prelaunch for a protected evaluator"
    journals := journals.insert route.authority
    fixed := fixed.insert (.evaluation route.claimant route.authority) ⟨route.host, route.port⟩
  for row in workers do
    let route ← fromJson? (α := NamedRealizationConsumer.Route) row
    check row route.claimant route.host route.port route.timeoutMs
    let role := Role.realization route.claimant
    if fixed.contains role then throw "expected distinct realization claimants"
    fixed := fixed.insert role ⟨route.host, route.port⟩
  if fixed.isEmpty then throw "executorDirectory requires evaluators or realizationWorkers"
  return fixed

/-- Open only an initialized named queue and its separately provisioned
directory. Read current registrations afresh for every route check. -/
public def openDirectory (json : Json) (config : DurableQueue.Config) : IO DurableQueue.PinnedRoutes := do
  let some path ← IO.ofExcept (psql json) | throw (IO.userError "missing executorDirectory")
  let fixed ← IO.ofExcept (roster json)
  let id ← DurableQueue.Pins.read config
  let provider ← Postgres.openProvider path id
  return ⟨id, observe provider.read id (approves fixed)⟩

end Hydra.Controller.ExecutorDirectory.Admission
