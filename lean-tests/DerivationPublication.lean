import HydraEvaluation.DerivationPublication
import HydraEvaluationApi.Capture

open Lean Hydra.Evaluator Hydra.Evaluator.Journal Hydra.Evaluator.DerivationPublication

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def journal (reply : AppendResult) : Store ByteArray ByteArray ByteArray where
  begin := fun _ _ => pure .created
  append := fun _ _ _ => pure reply
  «seal» := fun _ _ => pure .sealed
  reader := ⟨fun _ _ _ => pure .unknown⟩

private def rejected (action : IO Result) (label : String) : IO Unit := do
  if let .ok _ ← action.toBaseIO then throw (IO.userError s!"accepted {label}")

private def infos (cache : System.FilePath) : IO (Array IO.FS.DirEntry) := do
  return (← cache.readDir).filter (·.fileName.endsWith ".narinfo")

def main (args : List String) : IO Unit := do
  let [nix, nixStore, system, root] := args
    | throw (IO.userError "expected NIX NIX-STORE SYSTEM DIRECTORY")
  let root ← IO.FS.realPath root
  let store := s!"local?root={root / "origin"}"
  let cache := root / "cache"
  IO.FS.createDirAll cache
  let config : Config := {
    nix, originStore := store, storeDir := "/nix/store", cacheDirectory := cache
    secretKey := root / "key", signer := "producer-1"
    profile := "jobs", selections := #[⟨["selected"], "out"⟩] }
  let expression := r#"
    let job = derivation {
      name = "publication";
      builder = "/bin/sh";
      system = "# ++ (toJson system).compress ++ r#";
      input = builtins.toFile "publication-input" "fixture";
    }; in { attrPath = [ "selected" ]; inherit (job) drvPath; outputs.out = job.outPath; }
  "#
  let raw ← IO.Process.run {
    cmd := nix
    args := #["--store", store, "eval", "--eval-store", store, "--json", "--expr", expression] }
  let report ← IO.ofExcept (Iets.parseLine raw)
  let .ok job := report.result | throw (IO.userError "expected a positive report")
  let append := fun (policy : Config) profile reply =>
    (onAppend policy profile (journal reply)).append ⟨1, 0⟩ 0 raw.toUTF8
  -- A missing key after an accepted append must not stop discovery or
  -- fabricate a different verdict for the original evaluator.
  let rows ← IO.mkRef (#[] : Array (Nat × ByteArray))
  let terminal ← IO.mkRef (none : Option (Terminal ByteArray))
  let observing := { journal .appended with
    append := fun _ position bytes => do
      rows.modify (·.push (position, bytes))
      return .appended
    «seal» := fun _ marker => do
      terminal.set (some marker)
      return .sealed }
  let diagnostic := r#"{"attrPath":["next"],"error":"fixture","fatal":false}"#.toUTF8
  let .ok (.sealed 2 ()) ← Capture.runStream (onAppend config "jobs" observing) ⟨1, 0⟩ "bound".toUTF8
      (fun emit => emit raw.toUTF8 *> emit diagnostic) id (fun _ => some "done".toUTF8)
    | throw (IO.userError "a missing key stopped report capture")
  require ((← rows.get) == #[(0, raw.toUTF8), (1, diagnostic)] &&
    (← terminal.get) == some ⟨2, "done".toUTF8⟩) "publication altered report order, bytes or terminal"
  discard <| IO.Process.run { cmd := nixStore, args := #["--store", store, "--generate-binary-cache-key",
    config.signer, config.secretKey.toString, (root / "public").toString] }
  require ((← append config "other" .appended) == .appended) "another profile lost its report"
  require ((← append config "jobs" .conflict) == .conflict) "a conflicting append was accepted"
  require ((← publish config { report with name := ["unselected"] }) == .skipped) "unexpected selection"
  require ((← publish config ⟨report.name, .error ⟨"no derivation", false⟩⟩) == .skipped) "published diagnostic"
  let altered := { job with outputs := #[("out", some "/nix/store/wrong")] }
  rejected (publish config ⟨report.name, .ok altered⟩) "mismatched output"
  rejected (publish { config with selections := #[⟨report.name, "missing"⟩] } report) "missing output"
  require (← (·.isEmpty) <$> infos cache) "published unauthorized work"
  require ((← append config "jobs" .replayed) == .replayed) "exact replay changed the append result"
  let entries ← infos cache
  require (entries.size == 2) "expected the derivation and input in the cache"
  for info in entries do
    require ((← IO.FS.readFile info.path).contains "Sig: producer-1:") "unsigned cache entry"
  require ((← publish config report) == .verified) "did not verify the exact replay"
  rejected (publish { config with signer := "different" } report) "wrong signer on a warm cache"
  let unsigned := root / "unsigned"
  discard <| IO.Process.run { cmd := nix, args := #["copy", "--derivation", "--from", store,
    "--to", s!"file://{unsigned}", "--", job.drvPath] }
  rejected (publish { config with cacheDirectory := unsigned } report) "preexisting unsigned cache"
  let some input ← entries.findM? fun entry => do
      return (← IO.FS.readFile entry.path).contains "-publication-input\n"
    | throw (IO.userError "missing input metadata")
  let some url := ((← IO.FS.readFile input.path).splitOn "\n").find? (·.startsWith "URL: nar/")
    | throw (IO.userError "missing input NAR")
  IO.FS.removeFile (cache / (url.drop 5).toString)
  rejected (publish config report) "missing input NAR with surviving cache metadata"
  require ((← append config "jobs" .appended) == .appended) "cache damage changed the journal verdict"
  IO.println "Managed publication filtered reports, signed a derivation closure and detected an incomplete cache."
