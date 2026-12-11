import Hydra.Evaluator.IetsInventory

open Hydra.Evaluator
open Hydra.Evaluator.IetsInventory
open Lean

private def check (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def producer : Producer := ⟨"iets worker", ⟨31, 4⟩, "same retained source".toUTF8⟩

private def branch {geometry : ShardPlanner.Geometry} (chunk : Fin geometry.count) : Request geometry :=
  ⟨producer, chunk, ["nested"]⟩

private def checkSlices (full left right : String) : IO Unit := do
  let singleton ← IO.ofExcept (ShardPlanner.geometry 1 1 2)
  let two ← IO.ofExcept (ShardPlanner.geometry 2 2 2)
  let some only := singleton.chunks[0]? | throw (IO.userError "missing singleton chunk")
  let some leftChunk := two.chunks[0]? | throw (IO.userError "missing left chunk")
  let some rightChunk := two.chunks[1]? | throw (IO.userError "missing right chunk")
  let some fullTree ← IO.ofExcept (decode (branch only) producer full)
    | throw (IO.userError "did not read the full branch inventory")
  let some leftTree ← IO.ofExcept (decode (branch leftChunk) producer left)
    | throw (IO.userError "did not read the left branch inventory")
  let some rightTree ← IO.ofExcept (decode (branch rightChunk) producer right)
    | throw (IO.userError "did not read the right branch inventory")
  check (fullTree.excludes ["nested", "missing", "job"]) "the full inventory could not exclude a missing descendant"
  check (leftTree.excludes ["nested", "missing", "job"]) "the owning slice could not exclude a missing descendant"
  check (!(rightTree.excludes ["nested", "missing", "job"])) "the other slice acquired authority over a missing descendant"
  check (!(leftTree.children.contains "a") && !(leftTree.excludes ["nested", "a"]))
    "an existing descendant was inferred absent from the wrong slice"
  check (!(rightTree.children.contains "b") && !(rightTree.excludes ["nested", "b"]))
    "an existing descendant was inferred absent from the other slice"
  check (!(fullTree.excludes ["nested", "inaccessible"])) "a listed but uninspected child certified an absence"
  check (!(fullTree.excludes ["nested", "literal.dot"]) && fullTree.excludes ["nested", "literal", "dot"])
    "inventory treated a literal dot as path segmentation"
  check (!(fullTree.excludes ["nested"]) && !(fullTree.excludes ["different", "missing"]))
    "the branch inventory supplied negative evidence outside its descendants"
  check ((decode (branch only) { producer with attempt := ⟨31, 5⟩ } full).isOk == false)
    "an inventory from a fresh evaluation supplied evidence for the previous one"
  check ((decode (branch only) { producer with binding := "new effective input".toUTF8 } full).isOk == false)
    "a changed binding supplied evidence for the original context"
  check ((decode { branch only with path := ["other"] } producer full).isOk == false)
    "an inventory from a different outstanding command was accepted"
  check ((← IO.ofExcept (decode (branch only) producer "ok")).isNone) "private ok was treated as an inventory"
  let diagnostic := r#"{"attrPath":["nested","missing"],"error":"attribute not found","fatal":false}"#
  check ((← IO.ofExcept (decode (branch only) producer diagnostic)).isNone)
    "untyped diagnostic prose was treated as structural evidence"
  let mixed := r#"{"attrPath":["nested"],"attrs":[],"error":"inaccessible"}"#
  check ((decode (branch only) producer mixed).isOk == false) "mixed diagnostic and inventory was accepted"
  let marked := r#"{"kind":"branchInventory","version":1,"attrPath":["nested"],"attrs":["b","literal.dot"],"chunks":2,"chunk":0,"chunkDepth":2}"#
  let some observed ← IO.ofExcept (decodeCollector (branch leftChunk) producer marked)
    | throw (IO.userError "the collector's marked left slice was not recognized")
  check (observed.children == leftTree.children) "the marked collector row changed the child names"
  check ((decodeCollector (branch rightChunk) producer marked).isOk == false)
    "a collector frame was accepted under a different chunk"
  check ((decodeCollector (branch only) producer marked).isOk == false)
    "a partial collector frame was accepted under an unpartitioned profile"
  check ((decodeCollector (branch leftChunk) producer (marked.replace r#""version":1"# r#""version":2"#)).isOk == false)
    "an unknown collector protocol version acquired coverage"

private def inventoryLine (path : System.FilePath) : IO String := do
  let lines ← IO.FS.lines path
  let some line := lines.find? fun line => Id.run do
    let .ok parsed := Json.parse line | return false
    return (parsed.getObjVal? "attrs").isOk && parsed.getObjValAs? (List String) "attrPath" == .ok ["nested"]
    | throw (IO.userError s!"pinned worker supplied no nested inventory in {path}")
  return line

private def checkNativeCollector (root : System.FilePath) : IO Unit := do
  for (count, chunk) in [(1, 0), (2, 0), (2, 1)] do
    let geometry ← IO.ofExcept (ShardPlanner.geometry count count 2)
    let some assigned := geometry.chunks[chunk]? | throw (IO.userError "no such partition")
    let request := branch assigned
    let witnessed ← inventoryLine (root / s!"collector-{count}-{chunk}.jsonl")
    let privateLine ← inventoryLine (root / s!"worker-{count}-{chunk}.responses")
    let some frame ← IO.ofExcept (decodeCollector request producer witnessed)
      | throw (IO.userError "could not read the native marked collector frame")
    let some original ← IO.ofExcept (decode request producer privateLine)
      | throw (IO.userError "could not read the native private worker response")
    check (frame.children == original.children) "collector export changed the named slice"

def main (args : List String) : IO Unit := do
  checkSlices
    r#"{"attr":"nested","attrPath":["nested"],"attrs":["a","b","inaccessible","literal.dot"]}"#
    r#"{"attr":"nested","attrPath":["nested"],"attrs":["b","literal.dot"]}"#
    r#"{"attr":"nested","attrPath":["nested"],"attrs":["a","inaccessible"]}"#
  match args with
  | [] => pure ()
  | [directory] =>
    let root : System.FilePath := ⟨directory⟩
    let absent ← IO.FS.readBinFile (root / "public-missing.jsonl")
    let scalar ← IO.FS.readBinFile (root / "public-non-job.jsonl")
    let pruned ← IO.FS.readBinFile (root / "public-pruned-descendant.jsonl")
    check (absent == scalar && absent == pruned) "the native public streams did not preserve the observational collision"
    checkSlices (← inventoryLine (root / "worker-1-0.responses"))
      (← inventoryLine (root / "worker-2-0.responses")) (← inventoryLine (root / "worker-2-1.responses"))
    if ← (root / "collector-1-0.jsonl").pathExists then checkNativeCollector root
  | _ => throw (IO.userError "expected an optional pinned transcript directory")
