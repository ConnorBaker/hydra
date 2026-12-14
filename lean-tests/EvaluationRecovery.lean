import HydraCompletion.ResourceReservedSQLite
import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraAdmission.RemoteEvaluationWork.NamedCapacity

/-! Seed an ordinary headless grant. Recheck attributed reports against the
exact old and replacement receipts independently of scheduler process state. -/

open Hydra.Completion Hydra.Controller.RemoteEvaluationWork Hydra.Evaluator

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

def main (args : List String) : IO Unit := do
  let [phase, sqlite, dir, authority, current, port, limit] := args
    | throw (IO.userError "expected PHASE SQLITE DIR AUTHORITY CURRENT PORT LIMIT")
  let dir := System.FilePath.mk dir
  let some port := port.toNat? | throw (IO.userError "invalid port")
  let some limit := limit.toNat? | throw (IO.userError "invalid limit")
  let store ← ResourceReservedSQLite.openStore sqlite (dir / "ledger.sqlite") "recovery" #[⟨"cpu", limit⟩]
  let id ← IO.ofExcept (JournalAuthority.parse authority)
  let address : Grpc.Endpoint := ⟨"127.0.0.1", port.toUInt16, 5000⟩
  let endpoint := Endpoint.grpcProtected id 17 address
  let profile : Profiles.Profile := ⟨"gated", "gate", #[], none⟩
  let binding := profile.binding (dir / "producer").toString
  let old ← IO.ofExcept (Descriptor.create ⟨91, 1⟩ authority profile.key binding ⟨Array.replicate 32 11⟩
    (requiresAuthority := true))
  let charged ← IO.ofExcept (ResourceReservation.Binding.encode ⟨old.encode, #[⟨"cpu", 2⟩]⟩)
  let call : GrantCall := ⟨⟨91, 0⟩, 41, ⟨17, none, charged⟩⟩
  if phase == "seed" then
    store.authority.reserve call.key
    let .grant (.recorded (.granted 0)) ← store.authority.grant call.key call.operation call.request
      | throw (IO.userError "original grant failed")
    return
  let .error .wrongEndpoint ← NamedCapacity.confirm store (Endpoint.grpc authority 17 address) call
    | throw (IO.userError "a protected grant was consumable on a legacy endpoint")
  let .ok (prior, 0) ← NamedCapacity.confirm store endpoint call
    | throw (IO.userError "missing original grant")
  check (prior == old) "replacement altered the original descriptor"
  let successor := Endpoint.grpcProtected (← IO.ofExcept (JournalAuthority.parse current)) 17 address
  if current == authority then
    let .page page ← endpoint.reader.readPage prior.attempt 0 2
      | throw (IO.userError "missing interrupted attempt")
    check (page.source == old.source && page.terminal.isNone && page.reports.size == 1)
      "interruption must preserve the original open report prefix"
  else
    let .unknown ← successor.reader.readPage prior.attempt 0 2
      | throw (IO.userError "the fresh journal acquired the predecessor attempt")
    let .error .wrongEndpoint ← NamedCapacity.confirm store successor call
      | throw (IO.userError "the fresh authority could consume the predecessor grant")
  let #[load] ← store.capacity | throw (IO.userError "missing CPU load")
  let held ← store.authority.held
  check (held.contains (call.key, 0)) "an interrupted attempt lost its hold"
  if phase == "old" then
    let some dispatch ← store.authority.dispatch call.key | throw (IO.userError "no old dispatch")
    check (dispatch.assignment == 0 && dispatch.operation == 41 && dispatch.descriptor == charged &&
      held.size == 1 && load.held == 2) "a refused replacement changed the winner or charge"
    return
  let done := phase == "done"
  check (done || phase == "open") "unknown verification phase"
  let encoded ← IO.FS.readFile (dir / "replacement")
  let next : GrantCall := ⟨call.key, 42, ⟨17, some 0, encoded⟩⟩
  if current != authority then
    let .error .wrongEndpoint ← NamedCapacity.confirm store endpoint next
      | throw (IO.userError "the predecessor authority could consume the successor grant")
  unless done do
    let some dispatch ← store.authority.dispatch call.key | throw (IO.userError "no successor dispatch")
    check (dispatch.assignment == 1 && dispatch.operation == 42 && dispatch.descriptor == encoded)
      "the successor did not acquire the dispatch"
  let .ok (work, 1) ← NamedCapacity.confirm store successor next
    | throw (IO.userError "missing successor grant")
  check (work.requiresAuthority && work.attempt == ⟨91, 2⟩ && work.authority == current && work.profile == profile.key &&
    work.profileBinding == old.profileBinding && work.operation == ⟨Array.replicate 32 12⟩)
    "replacement did not preserve the exact profile with a fresh identity"
  let .page fresh ← successor.reader.readPage work.attempt 0 3
    | throw (IO.userError "missing replacement reports")
  check (fresh.source == work.source && fresh.source != old.source &&
    fresh.reports.size == (if done then 2 else 1) && fresh.terminal.isSome == done)
    "replacement work is not independently attributable"
  check (held.contains (call.key, 1) == !done && load.held == (if done then 2 else 4))
    "settlement altered another attempt's resources"
