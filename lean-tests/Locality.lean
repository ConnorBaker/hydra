import HydraQueueSQLite.DurableQueue
import HydraRegistrySQLite.RealizationRegistration
import HydraCompletionSQLite.ResourceReserved
import HydraPlacementHighs.Highs

open Hydra.Completion Hydra.Controller Hydra.Scheduler
open Lean (Json toJson)

private inductive Case where
  | inline | missing | expired | wrongCall | wrongKind | duplicate | conflict | hardLimit | highs | failed
  deriving BEq, Repr

-- Two offers with distinct grant inputs. To avoid relying on HiGHS tie
-- behaviour, the test reporter makes the winner of the first solve cold.
private def check (sqlite dir : System.FilePath) (solver : Highs.Config) (test : Case) : IO Unit := do
  let source := dir / "registrations"
  let ledger := dir / "ledger"
  let estimates := dir / "locality.json"
  let pool := "builders"
  let limits : Array ResourceReservation.Limit := #[⟨"cpu", 2⟩]
  let store ← ResourceReservedSQLite.openStore sqlite ledger pool limits
  let some lineage := store.authority.lineage | throw (IO.userError "expected ledger identity")
  let jobs ← SQLiteRealizationRegistration.openRegistration sqlite source
    DurableQueue.firstRealization DurableQueue.lastRealization
  let units := if test == .hardLimit then 3 else 2
  let offer (id worker op claimant : String) (cpu : Nat) := Json.mkObj [
    ("id", toJson id), ("worker", toJson worker), ("operation", toJson op), ("claimant", toJson claimant),
    ("descriptor", toJson worker), ("demand", toJson (#[⟨"cpu", cpu⟩] : Array ResourceReservation.Charge))]
  let a := offer "a" "A" "10" "11" 1
  let b := offer "b" "B" "20" "21" units
  let binding := (Json.mkObj [("placements", toJson #[a, b])]).compress.toUTF8
  let .registered key ← jobs.ensure ⟨⟨⟨1, 0⟩, ["ci"], "out"⟩, 0, binding⟩
    | throw (IO.userError "could not enroll job")
  let row (entry : Json) (bytes : Nat) : IO Json := do
    let descriptor ← IO.ofExcept (DurableQueue.Capacity.Mode.descriptor (.named limits) entry)
    return entry.setObjVal! "request" (toJson (Planning.requestId key))
      |>.setObjVal! "alternative" (← IO.ofExcept (entry.getObjVal? "id"))
      |>.setObjVal! "machine" (← IO.ofExcept (entry.getObjVal? "worker"))
      |>.setObjVal! "descriptor" (toJson descriptor)
      |>.setObjVal! "kind" (toJson "realization")
      |>.setObjVal! "transferBytes" (toJson bytes)
  let write (cold : String) : IO Unit := do
    let left ← row a (if cold == "A" then 2 else 1)
    let right ← row b (if cold == "B" then 2 else 1)
    let rows := match test with
      | .missing => #[left]
      | .wrongCall => #[left, right.setObjVal! "operation" (toJson "99")]
      | .wrongKind => #[left, right.setObjVal! "kind" (toJson "evaluation")]
      | .duplicate => #[left, right, right]
      | _ => #[left, right]
    IO.FS.writeFile estimates (Json.mkObj [
      ("domain", toJson lineage.domain), ("ledger", toJson lineage.identity), ("pool", toJson pool),
      ("snapshotId", toJson "1/0/0"), ("originMs", toJson 0),
      ("validUntilMs", toJson (if test == .expired then 1 else 4102444800000 : Nat)),
      ("offers", toJson rows)]).compress
  write "A"
  let primary ← IO.mkRef (none : Option String)
  let calls ← IO.mkRef 0
  let planner : DurableQueue.OpenRemotePlanner := fun _ _ => do
    return fun _ => do
      return fun snapshot => do
        calls.modify (· + 1)
        if (← primary.get).isSome && test == .failed then return .error "comparison unavailable"
        let .ok (.candidate result .optimal) ← Highs.solve solver snapshot
          | throw (IO.userError "expected optimal solve")
        if (← primary.get).isNone then
          let #[choice] := result.val.selected | throw (IO.userError "unexpected incumbent")
          primary.set (some choice.alternative.machine)
          write choice.alternative.machine
        return .ok result.val
  let config := Json.mkObj [
    ("sqlite", toJson sqlite), ("registrations", toJson source), ("ledger", toJson ledger),
    ("pool", toJson pool), ("resourceLimits", toJson limits), ("evaluationScopes", .arr #[]),
    ("localityForecast", toJson estimates)]
  let useSolver := test == .highs || test == .failed
  let config := if useSolver then config.setObjVal! "remotePlanner"
    (Json.mkObj [("host", toJson "localhost"), ("port", toJson 50080)]) else config
  if test == .conflict then
    let both ← IO.ofExcept (Lean.fromJson? (α := DurableQueue.Config)
      (config.setObjVal! "forecast" (toJson estimates)))
    let .error _ ← (DurableQueue.run both true).toBaseIO
      | throw (IO.userError "two comparison feeds were accepted")
    unless (← store.authority.held).isEmpty do throw (IO.userError "conflict caused a grant")
    return
  discard <| DurableQueue.run (← IO.ofExcept (Lean.fromJson? config)) true (some planner)
  let some chosen ← store.authority.dispatch key | throw (IO.userError "missing grant")
  let original := (← primary.get).getD "A"
  let expectB := (original == "B") != (test == .inline || test == .highs)
  let expected ← IO.ofExcept (DurableQueue.Capacity.Mode.descriptor (.named limits) (if expectB then b else a))
  unless chosen.operation == (if expectB then 20 else 10) && chosen.claimant == (if expectB then 21 else 11) &&
      chosen.descriptor == expected && (← store.capacity) == #[⟨"cpu", 2, if expectB then 2 else 1⟩] &&
      (← calls.get) == (if useSolver then 2 else 0) do
    throw (IO.userError s!"{repr test} returned a different grant or charge: {chosen.descriptor}")


def main (args : List String) : IO Unit := do
  let [sqlite, solver, timeout] := args | throw (IO.userError "expected SQLite, HiGHS and timeout")
  for test in [Case.inline, .missing, .wrongCall, .wrongKind, .conflict, .expired, .duplicate, .hardLimit, .highs, .failed] do
    IO.FS.withTempDir fun dir => check sqlite dir ⟨solver, timeout, 3000⟩ test
  IO.println "Transfer estimates changed placements only for admissible offers with complete, scoped estimates"
