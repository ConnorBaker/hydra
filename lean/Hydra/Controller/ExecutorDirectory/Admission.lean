module

public import Hydra.Controller.ExecutorDirectory.Named
public import Hydra.Controller.ExecutorDirectory.Postgres
public import Hydra.Controller.DurableQueue.Pins
import Hydra.Controller.NamedEvaluationConsumer.SQLite
import Hydra.Controller.NamedRealizationConsumer.SQLite
import Hydra.Evaluator.JournalAuthority
import Std.Net.Addr

/-! Admission uses the consumers' configured destinations. Changing a
directory entry can withhold a grant but cannot reroute execution. The
trusted configuration must be shared with the actual consumers. -/

namespace Hydra.Controller.ExecutorDirectory.Admission

open Lean (Json fromJson?)

/-- Only omission disables the directory. Use the same PostgreSQL
connection environment as the management commands. -/
public def psql (json : Json) : Except String (Option System.FilePath) := do
  let some field := (← json.getObj?).get? "executorDirectory" | return none
  let path ← field.getObjValAs? System.FilePath "psql"
  unless (← field.getObj?).size == 1 && path.isAbsolute && !path.toString.contains '\x00' do
    throw "executorDirectory expects only an absolute psql path"
  return some path

private def check (row : Json) (claimant : UInt64) (host : String) (port : Nat)
    (timeout : Option Nat) : Except String Unit := do
  unless (← row.getObjValAs? String "claimant") == toString claimant &&
      !host.trimAscii.isEmpty && !host.contains '\x00' && 0 < port && port < UInt16.size &&
      0 < timeout.getD 5000 do
    throw "expected canonical claimant, host, valid port and positive timeout"

/-- Each journal has one evaluator claimant. Each realization claimant
has one endpoint. A missing family admits no work of that kind. -/
public def roster (json : Json) : Except String (Std.HashMap Role Address) := do
  let fields ← json.getObj?
  let rows := fun name => do
    return (← (fields.get? name).mapM (fromJson? (α := Array Json))).getD #[]
  let mut fixed := {}
  let mut journals : Std.HashSet String := {}
  for row in ← rows "evaluators" do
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
  for row in ← rows "realizationWorkers" do
    let route ← fromJson? (α := NamedRealizationConsumer.Route) row
    check row route.claimant route.host route.port route.timeoutMs
    let role := Role.realization route.claimant
    if fixed.contains role then throw "expected distinct realization claimants"
    fixed := fixed.insert role ⟨route.host, route.port⟩
  if fixed.isEmpty then throw "executorDirectory requires evaluators or realizationWorkers"
  return fixed

/-- A fixed endpoint may serve successive worker instances. Check
instance-specific permission separately at launch. -/
public def approves (fixed : Std.HashMap Role Address) (role : Role) (entry : Entry Address) : Bool :=
  decide (fixed[role]? = some entry.route)

/-- Each successful route check refers to the same destination in the
configured consumer roster and the active directory entry. -/
public theorem approved_iff (snapshot : Snapshot Address) (id : Identity)
    (fixed : Std.HashMap Role Address) (call : Hydra.GrantProposal.Call UInt64 UInt64 String) :
    snapshot.routes id (approves fixed) call = true ↔
      snapshot.identity = id ∧ ∃ role entry, Role.ofCall call = some role ∧
        snapshot.lookup role = some entry ∧ entry.draining = false ∧ fixed[role]? = some entry.route := by
  simp only [Snapshot.routes_iff, approves, decide_eq_true_eq]

/-- Open only an initialized named queue and its separately provisioned
directory. Read current registrations afresh for every route check. -/
public def openDirectory (json : Json) (config : DurableQueue.Config) : IO DurableQueue.PinnedRoutes := do
  let some path ← IO.ofExcept (psql json) | throw (IO.userError "missing executorDirectory")
  let fixed ← IO.ofExcept (roster json)
  let id ← DurableQueue.Pins.read config
  let provider ← Postgres.openProvider path id
  return ⟨id, observe provider.read id (approves fixed)⟩

end Hydra.Controller.ExecutorDirectory.Admission
