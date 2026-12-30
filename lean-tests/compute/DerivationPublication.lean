import Batteries.Tactic.OpenPrivate
import HydraEvaluationNixCache.DerivationPublication
import HydraEvaluationApi.Capture
import HydraTestSupport.Assertions

open Lean Hydra.Evaluator Hydra.Evaluator.Journal Hydra.Evaluator.DerivationPublication
open Hydra.TestSupport (require)

private def journal (reply : AppendResult) : Store ByteArray ByteArray ByteArray where
  begin := fun _ _ => pure .created
  append := fun _ _ _ => pure reply
  «seal» := fun _ _ => pure .sealed
  reader := ⟨fun _ _ _ => pure .unknown⟩

private def rejected (action : IO Result) (label : String) : IO Unit := do
  if let .ok _ ← action.toBaseIO then throw (IO.userError s!"accepted {label}")

private def infos (cache : System.FilePath) : IO (Array IO.FS.DirEntry) := do
  return (← cache.readDir).filter (·.fileName.endsWith ".narinfo")

-- The journal can commit before its reply is lost. Only the new mode
-- must already have the full closure at that cut. Use a different receiver
-- and remove the origin before asking Nix to import the derivation.
private def transferCut (config : Config) (root : System.FilePath) (raw : ByteArray)
    (drv nixStore : String) : IO Unit := do
  let cache := root / "independent"
  IO.FS.createDir cache
  let policy := { config with cacheDirectory := cache }
  let attempt : Attempt := ⟨1, 0⟩
  let committed ← IO.mkRef (none : Option ByteArray)
  let interrupted := { journal .appended with append := fun _ _ bytes => do
    committed.set (some bytes)
    throw (IO.userError "lost append reply") }
  let drop := fun (writer : Writer ByteArray ByteArray ByteArray) => do
    committed.set none
    let .error _ ← (writer.append attempt 0 raw).toBaseIO | throw (IO.userError "append replied")
    require ((← committed.get) == some raw) "lost reply changed the committed report"
  drop (onAppend policy config.profile interrupted)
  require (← (·.isEmpty) <$> infos cache) "published after a lost append reply"
  let writer := beforeAppend policy (some raw.size) interrupted
  drop writer
  let entries ← infos cache
  require (entries.size == 2) "lost reply omitted the independent closure"
  let references ← IO.Process.run {
    cmd := nixStore, args := #["--store", config.originStore, "--query", "--references", drv] }
  let [input] := references.trimAscii.toString.splitOn "\n"
    | throw (IO.userError "expected one origin dependency")
  IO.FS.rename (root / "origin") (root / "offline")
  require (!(← (root / "receiver").pathExists)) "receiver already exists"
  let receiver := "local?root=" ++ (root / "receiver").toString
  let readPaths := fun (args : Array String) => IO.Process.run {
    cmd := config.nix.toString
    args := #["--store", receiver] ++ args }
  let key ← IO.FS.readFile (root / "public")
  discard <| IO.Process.run {
    cmd := config.nix.toString
    args := #["copy", "--derivation", "--extra-trusted-public-keys", key.trimAscii.toString,
      "--from", "file://" ++ cache.toString, "--to", receiver, "--", drv] }
  discard <| readPaths #["store", "verify", "--extra-trusted-public-keys", key.trimAscii.toString,
    "--recursive", "--", drv]
  require ((← IO.FS.readFile (root / "receiver" / (input.drop 1).toString)) == "fixture")
    "wrong payload in the replacement store"

open private Hydra.Evaluator.DerivationPublication.run from HydraEvaluationNixCache.DerivationPublication in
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
  -- Control only the final observation. Even an already finished process
  -- with all stdout available must be refused at the deadline.
  let deadline := (← IO.monoMsNow) + config.timeoutMs
  let completed := fun observed => Hydra.Evaluator.DerivationPublication.run config deadline #["--version"] (pure observed)
  require (!(← completed (deadline - 1)).isEmpty) "missing timely command output"
  for observed in [deadline, deadline + 1] do
    let .error failure ← (completed observed).toBaseIO
      | throw (IO.userError "accepted late command output")
    require (failure.toString == "derivation publication deadline expired") "wrong deadline refusal"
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
  rows.set #[]
  terminal.set none
  let .error (.appendFailed 0 _) ← Capture.runStream (beforeAppend config none observing)
      ⟨2, 0⟩ "bound".toUTF8 (fun emit => emit raw.toUTF8 *> emit diagnostic) id
      (fun _ => some "done".toUTF8)
    | throw (IO.userError "missing key did not block selected publication")
  require ((← rows.get).isEmpty && (← terminal.get).isNone) "publication failure appended or sealed"
  -- A backend can catch the rejection and try another, oversized event. The
  -- first verdict must stick, without offering the suffix or sealing.
  let refusing := { observing with append := fun _ position bytes => do
    rows.modify (·.push (position, bytes))
    return .conflict }
  let .error (.appendRejected 0 .conflict) ← Capture.runStream
      (beforeAppend config (some diagnostic.size) refusing) ⟨2, 2⟩ "bound".toUTF8
      (fun emit => do
        discard (emit diagnostic).toBaseIO
        discard (emit (diagnostic.push 0)).toBaseIO) id (fun _ => some "done".toUTF8)
    | throw (IO.userError "later admission failure masked the first rejection")
  require ((← rows.get) == #[(0, diagnostic)] && (← terminal.get).isNone) "continued after conflict"
  rows.set #[]
  let pass := beforeAppend config none observing
  let unselected := (raw.replace "selected" "ignored").toUTF8
  for bytes in [unselected, diagnostic] do
    require ((← pass.append ⟨2, 1⟩ 0 bytes) == .appended) "unrelated report required publication"
  require ((← rows.get) == #[(0, unselected), (0, diagnostic)]) "changed unselected reports"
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
  let speculative := root / "speculative"
  IO.FS.createDir speculative
  let early := beforeAppend { config with cacheDirectory := speculative }
  rows.set #[]
  let .error _ ← ((early (some (raw.toUTF8.size - 1)) observing).append ⟨3, 0⟩ 0 raw.toUTF8).toBaseIO
    | throw (IO.userError "published an oversized report")
  let wrong := (raw.replace job.drvPath "/nix/store/wrong.drv").toUTF8
  let .error _ ← ((early none observing).append ⟨3, 0⟩ 0 wrong).toBaseIO
    | throw (IO.userError "offered a mismatched derivation")
  require ((← rows.get).isEmpty && (← infos speculative).isEmpty) "signed or appended an invalid report"
  let conflict := { journal .conflict with append := fun _ _ _ => do
    require ((← infos speculative).size == 2) "append preceded verification"
    return .conflict }
  require ((← (early none conflict).append ⟨3, 0⟩ 0 raw.toUTF8) == .conflict &&
    (← infos speculative).size == 2) "speculative copy changed the rejected verdict"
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
  transferCut config root raw.toUTF8 job.drvPath nixStore
  IO.println "Managed publication filtered reports, signed a derivation closure and detected an incomplete cache."
