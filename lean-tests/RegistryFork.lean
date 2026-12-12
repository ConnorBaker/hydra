import Hydra.Controller.SQLiteRealizationRegistration
import Hydra.Controller.ReportMaterialization.Core

open Hydra.Completion (Key)
open Hydra.Controller.SQLiteRealizationRegistration
open Hydra.Controller.ReportMaterialization
open Hydra.Controller.RealizationHandoff
open Hydra.Evaluator.Journal

def main (args : List String) : IO Unit := do
  let [executable, scratch] := args
    | throw (IO.userError "expected SQLite and a fresh scratch directory")
  let sqlite := System.FilePath.mk executable
  let dir := System.FilePath.mk scratch
  IO.FS.createDirAll dir
  let db := dir / "registrations.sqlite"
  let fork := dir / "fork.sqlite"
  let prior : Core.State Unit Unit Unit Unit Nat Nat Unit Unit :=
    .initial ⟨1,1⟩ ⟨(),(),()⟩ (fun _ => ())
  let reader : Reader Unit Nat Unit := ⟨fun a offset _ =>
    return .page ⟨a, (), offset, #[⟨0,11⟩], none⟩⟩
  let receipts ← IO.mkRef (#[] : Array (String × Key))
  let run := fun (reg : Registry Attempt (List String) String ByteArray) =>
    Core.step reader (fun n => (["x"], .ok n)) id reg prior 2
      (fun _ => #["out","out","debug"]) (fun _ _ => "job".toUTF8)
      (fun i k => receipts.modify (·.push (i.origin.selection, k)))
  let first ← openRegistration sqlite db 3 9
  let .error (.registrationIO 0 (.userError "cut")) ← run { first with ensure := fun i => do
    if i.origin.selection == "debug" then
      -- Quiescent DELETE-journal database, after both out receipts.
      IO.FS.writeBinFile fork (← IO.FS.readBinFile db)
      let .registered ⟨4, 0⟩ ← first.ensure i
        | throw (IO.userError "expected debug to register at request 4, generation 0")
      throw (IO.userError "cut")
    first.ensure i } | throw (IO.userError "expected a lost debug reply")
  let prefixReceipts : Array (String × Key) := #[("out", ⟨3, 0⟩), ("out", ⟨3, 0⟩)]
  unless (← receipts.get) == prefixReceipts do throw (IO.userError "wrong pre-failure receipts")

  let retry := fun (owner : String) (expected : Key) => do
    let registry ← openRegistration sqlite db 3 9
    let some old ← byKey sqlite db ⟨4,0⟩ | throw (IO.userError "missing request 4")
    unless (← lastRequest sqlite db) == some 4 && old.origin.selection == owner do
      throw (IO.userError "unexpected registry history before retry")
    receipts.set #[]
    let .ok page ← run registry | throw (IO.userError "retry failed")
    unless page.state.cursor.next == 1 && (← receipts.get) == prefixReceipts.push ("debug", expected) do
      throw (IO.userError s!"unexpected retry with request 4 bound to {owner}")
  retry "debug" ⟨4, 0⟩
  -- Deliberately break exclusive history while retaining path, interval and high-water mark.
  let other ← openRegistration sqlite fork 3 9
  let .registered ⟨4, 0⟩ ← other.ensure ⟨⟨⟨1,1⟩,["x"],"extra"⟩,0,"job".toUTF8⟩
    | throw (IO.userError "expected extra to register at request 4, generation 0")
  IO.FS.rename fork db
  retry "extra" ⟨5, 0⟩
  IO.println "lost registration replay and divergent SQLite history control passed"
