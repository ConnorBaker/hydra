import Hydra.Controller.RemoteEvaluationWork
import Hydra.Controller.SQLiteJobsetRunRegistry

/-! Register the same two complete evaluator offers in each fresh registry.
Only the scheduler can grant a placement. -/

open Lean Hydra.Controller Hydra.Evaluator

def main (args : List String) : IO Unit := do
  let sqlite :: executable :: profileFile :: databases := args
    | throw (IO.userError "expected SQLite, producer, profile and registry paths")
  let profile : Profiles.Profile ← IO.ofExcept (Json.parse (← IO.FS.readFile profileFile) >>= fromJson?)
  let attempt : Journal.Attempt := ⟨1, 0⟩
  let input := profile.binding executable
  let placements ← #[("A", 10), ("B", 20)].mapM fun (worker, operation) => do
    let work ← IO.ofExcept (RemoteEvaluationWork.Descriptor.create attempt worker profile.key
      input ⟨Array.replicate 32 7⟩)
    return Json.mkObj [
      ("worker", toJson worker), ("id", toJson worker),
      ("operation", toJson (toString operation)), ("claimant", toJson (toString (operation + 1))),
      ("descriptor", toJson work.encode),
      ("demand", toJson #[Json.mkObj [("name", toJson "eval"), ("units", toJson (1 : Nat))]])]
  let binding := (Json.mkObj [("placements", toJson placements)]).compress.toUTF8
  for database in databases do
    let registry ← SQLiteJobsetRunRegistry.openRegistry sqlite database
    let .accepted run ← registry.ensure "jobs".toUTF8 "measure".toUTF8 input binding
      | throw (IO.userError "expected one fresh enrollment")
    unless run.attempt == attempt do throw (IO.userError "unexpected allocated attempt")
