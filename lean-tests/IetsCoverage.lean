import HydraEvaluationShards.ShardAuthority.IetsCoverage

open Hydra.Controller.ShardAuthority
open Hydra.Controller.ShardAuthority.IetsCoverage
open Hydra.Evaluator
open Hydra.Evaluator.ShardPlanner (geometry)

private def check (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def decode (raw : String) : IO (Iets.Report × String) :=
  return (← IO.ofExcept (Iets.parseLine raw), raw)

private def checkPolicy : IO Unit := do
  let path := ["undiscovered", "a"]
  let expected : Iets.Job := ⟨"expected.drv", #[("out", none)]⟩
  let wrong : Iets.Job := ⟨"other.drv", #[("out", none)]⟩
  check ((Manifest.create #[]).isOk == false) "accepted an empty manifest"
  check ((Manifest.create #[(path, expected), (path, wrong)]).isOk == false)
    "accepted two facts for one name"
  let manifest ← IO.ofExcept (Manifest.create #[(path, expected)])
  let root := manifest.root "root"
  let parent : SQLite.Parent := ⟨"parent", "bound effective input", root⟩
  let chunk0 : SQLite.Obligation := ⟨"chunk-0", "chunk-0 scope"⟩
  let chunk1 : SQLite.Obligation := ⟨"chunk-1", "chunk-1 scope"⟩
  let otherParent : SQLite.Parent := { parent with root := ⟨"root", "other scope"⟩ }
  let partition ← IO.ofExcept (geometry 2 2 2)
  check ((partition.owner ["undiscovered"]).val == 0 && (partition.owner path).val == 1)
    "the diagnostic and descendant no longer illustrate cross-shard coverage"
  let ancestor ← decode r#"{"attrPath":["undiscovered"],"error":"cannot inspect descendant jobs","fatal":false}"#
  let unrelated ← decode r#"{"attrPath":["undeclared"],"error":"other job failed","fatal":false}"#
  let rootDiagnostic ← decode r#"{"attrPath":[],"error":"setup failed","fatal":false}"#
  let fatal ← decode r#"{"attrPath":["undeclared"],"error":"traversal failed","fatal":true}"#
  check (!(manifest.complete parent chunk0 #[ancestor] .completed))
    "a clean exit hid a required name in another shard"
  check (!(manifest.complete parent chunk0 #[rootDiagnostic] .completed))
    "a root diagnostic counted as exact coverage"
  check (!(manifest.complete parent chunk0 #[fatal] .completed))
    "a fatal diagnostic counted as exact coverage"
  check (!(manifest.complete parent chunk0 #[] (.commandFailed 1 "producer failed")))
    "a failed child counted as successful"
  check (manifest.complete parent chunk0 #[unrelated] .completed)
    "an unrelated named diagnostic spoiled the finite request"
  check (!(manifest.complete otherParent chunk0 #[] .completed))
    "the report replay was accepted for a different retained request"

  let old : SQLite.Assignment := ⟨1, "old journal"⟩
  let current : SQLite.Assignment := ⟨2, "replacement journal"⟩
  let first : SQLite.Report := ⟨parent, chunk1.id, old, 4, path, Materialize.positiveFact expected⟩
  let latest : SQLite.Report := { first with assignment := current, ordinal := 0 }
  let mismatched : SQLite.Report := { first with fact := Materialize.positiveFact wrong }
  let settled : SQLite.Entry := ⟨chunk1, some root.id, current.epoch, some current.worker,
    some (.settle chunk1.id current chunk1.scope "settled" #[])⟩
  let observation : Sealing.Observation := ⟨⟨parent, #[settled]⟩, #[first], #[first, latest], none⟩
  check ((manifest.certify { observation with canonical := #[] }).isNone)
    "an unreported required name was certified"
  check (manifest.unsatisfied { observation with canonical := #[] } == some path)
    "the retained manifest did not identify its unmet job"
  check ((manifest.unsatisfied observation).isNone) "a satisfied request produced an unmet name"
  check ((manifest.unsatisfied { observation with frontier := ⟨otherParent, #[settled]⟩ }).isNone)
    "a different bound scope produced an unmet name"
  check ((manifest.certify { observation with physical := #[first] }).isNone)
    "an old receipt supplied coverage without a replacement observation"
  check ((manifest.certify { observation with canonical := #[mismatched] }).isNone)
    "the retained citation disagreed with the fixed fact"
  check ((manifest.certify { observation with physical := #[{latest with fact := mismatched.fact}] }).isNone)
    "an incompatible replacement supplied coverage"
  let some evidence := manifest.certify observation
    | throw (IO.userError "complete compatible receipts did not certify the finite request")
  let receipt : Sealing.Receipt := ⟨parent, .succeeded ⟨evidence, #[]⟩⟩
  let sealed := { observation with receipt := some receipt }
  let .present report := sealed.lookup manifest.member path
    | throw (IO.userError "the finite seal lost the first citation")
  check (report == first) "the finite seal changed the first citation"
  let .unknown := sealed.lookup manifest.member ["undiscovered.a"]
    | throw (IO.userError "an unlisted name received a conclusion")
  check (!(manifest.member otherParent evidence path)) "a different request reused the evidence"
  let named ← IO.ofExcept (Manifest.named #[path])
  let namedParent := { parent with root := named.root root.id }
  let namedFirst := { mismatched with parent := namedParent }
  let namedLatest := { namedFirst with assignment := current, ordinal := 0 }
  let namedObservation := { observation with
    frontier := ⟨namedParent, #[settled]⟩
    canonical := #[namedFirst]
    physical := #[namedFirst, namedLatest] }
  check ((named.certify namedObservation).isSome) "matching facts did not satisfy a name-only request"
  let changedLatest := { namedLatest with fact := first.fact }
  check ((named.certify { namedObservation with physical := #[namedFirst, changedLatest] }).isNone)
    "a name-only manifest accepted a fact change after replacement"
  check (!(named.complete namedParent chunk0 #[ancestor] .completed))
    "name-only mode ignored a diagnostic in another shard"

private def checkNativeLogs (online offline : System.FilePath) : IO Unit := do
  let (positive, _) ← decode (← IO.FS.readFile online)
  let failed ← decode (← IO.FS.readFile offline)
  let .ok job := positive.result | throw (IO.userError "expected the online positive report")
  let .error _ := failed.1.result | throw (IO.userError "expected the offline diagnostic")
  let manifest ← IO.ofExcept (Manifest.create #[(positive.name, job)])
  let root := manifest.root "root"
  let parent : SQLite.Parent := ⟨"fixed-hash-probe", "same declared context", root⟩
  check (positive.name == failed.1.name) "the native attempts returned unrelated names"
  check (!(manifest.complete parent root #[failed] .completed))
    "the native collector's exit zero erased the inherited-context mismatch"

def main (args : List String) : IO Unit := do
  checkPolicy
  match args with
  | [] => pure ()
  | [online, offline] => checkNativeLogs ⟨online⟩ ⟨offline⟩
  | _ => throw (IO.userError "expected either no argument or online and offline JSONL paths")
