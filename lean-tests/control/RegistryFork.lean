import HydraRegistrySQLite.RealizationRegistration
import HydraQueue.ReportMaterialization.Core
import HydraQueueLaws.Registry.ReportMaterialization.Runtime

open Hydra.Completion (Key)
open Hydra.Controller.SQLiteRealizationRegistration (byKey lastRequest openRegistration)
open Hydra.Controller.ReportMaterialization
open Hydra.Controller.RealizationHandoff (Registry SelectedIntent)
open Hydra.Evaluator.Journal

private def lastRequestId (sqlite dir : System.FilePath) : IO Unit := do
  let top : UInt64 := 0xffff_ffff_ffff_ffff
  let registry ← openRegistration sqlite (dir / "last.sqlite") top top
  let item : SelectedIntent := ⟨⟨⟨1, 1⟩, ["x"], "out"⟩, 0, "job".toUTF8⟩
  unless (← registry.ensure item) == .registered ⟨top, 0⟩ do
    throw (IO.userError "failed to allocate the final UInt64 request")
  let .exhausted ← registry.ensure { item with origin.selection := "debug" }
    | throw (IO.userError "allocation continued beyond the final UInt64 request")
  let rows ← registry.observe
  unless rows == #[(item, ⟨top, 0⟩)] && (Inventory.check top top rows).isSome do
    throw (IO.userError "expected a valid singleton inventory at the final UInt64 request")
  unless (Inventory.check top top (rows ++ rows)).isNone do
    throw (IO.userError "accepted an identical inventory row twice")

private def sameOriginFork (sqlite dir : System.FilePath) : IO Unit := do
  let file := dir / "before-use.sqlite"
  let copy := dir / "copied-before-use.sqlite"
  let left ← openRegistration sqlite file 3 9
  IO.FS.writeBinFile copy (← IO.FS.readBinFile file)
  let right ← openRegistration sqlite copy 3 9
  let item : SelectedIntent := ⟨⟨⟨1, 1⟩, ["x"], "out"⟩, 0, "job".toUTF8⟩
  let changed := { item with ordinal := item.ordinal + 1, evidence := item.evidence.push 0 }
  let .registered key ← left.ensure item | throw (IO.userError "original registration failed")
  let .conflict ← left.ensure changed | throw (IO.userError "accepted changed evidence on replay")
  let .registered copiedKey ← right.ensure changed | throw (IO.userError "copied registration failed")
  let before ← left.observe
  let after ← right.observe
  unless key == ⟨3, 0⟩ && key == copiedKey && before == #[(item, key)] && after == #[(changed, key)] &&
      (Inventory.check 3 9 before).isSome && (Inventory.check 3 9 after).isSome &&
      !(Inventory.continues 3 9 before after) do
    throw (IO.userError "same origin and key masked a changed protected binding")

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
    Core.step .sequential reader (fun n => (["x"], .ok n)) id reg prior 2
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

  let committed ← first.observe
  let some (debug, ⟨4, 0⟩) := committed[1]? | throw (IO.userError "missing committed debug binding")
  let retry := fun (owner : Option String) (expected : Key) => do
    let registry ← openRegistration sqlite db 3 9
    let old ← byKey sqlite db ⟨4, 0⟩
    let high := if owner.isSome then 4 else 3
    unless (← lastRequest sqlite db) == some high && old.map (·.origin.selection) == owner do
      throw (IO.userError "unexpected registry history before retry")
    let before ← registry.observe
    let confirmed ← Inventory.confirm registry 3 9 before debug ⟨4, 0⟩
    unless confirmed == (if owner == some "debug" then some before else none) do
      throw (IO.userError "wrong confirmation of the hidden receipt before retry")
    receipts.set #[]
    let .ok page ← run registry | throw (IO.userError "retry failed")
    unless page.state.cursor.next == 1 && (← receipts.get) == prefixReceipts.push ("debug", expected) do
      throw (IO.userError s!"unexpected retry with request 4 bound to {owner}")
    let after ← registry.observe
    unless Inventory.continues 3 9 before after do
      throw (IO.userError "retry failed to extend its own inventory")
    return (before, after, page.registrations)
  let (intact, replayed, registrations) ← retry (some "debug") ⟨4, 0⟩
  unless committed == intact && intact == replayed do
    throw (IO.userError "intact replay changed the registry")

  -- Roll back the hidden commit. Retry allocates the same key anew.
  IO.FS.writeBinFile db (← IO.FS.readBinFile fork)
  let (rolledBack, restored, repeated) ← retry none ⟨4, 0⟩
  unless !(Inventory.continues 3 9 committed rolledBack) &&
      Inventory.continues 3 9 committed restored && restored == committed && repeated == registrations do
    throw (IO.userError "rollback did not converge to identical receipts and inventory")

  -- Deliberately break exclusive history while retaining path, interval and high-water mark.
  let other ← openRegistration sqlite fork 3 9
  let .registered ⟨4, 0⟩ ← other.ensure ⟨⟨⟨1,1⟩,["x"],"extra"⟩,0,"job".toUTF8⟩
    | throw (IO.userError "expected extra to register at request 4, generation 0")
  IO.FS.rename fork db
  let (divergent, extended, _) ← retry (some "extra") ⟨5, 0⟩
  unless Inventory.continues 3 9 rolledBack divergent &&
      !(Inventory.continues 3 9 committed divergent) && !(Inventory.continues 3 9 committed extended) do
    throw (IO.userError "failed to distinguish the common prefix from the hidden commit")
  lastRequestId sqlite dir
  sameOriginFork sqlite dir
  IO.println "lost registration replay, SQLite rollback and divergent history controls passed"
