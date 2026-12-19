import HydraStore.DurablePublication
import HydraStore.DerivationReplica
import HydraStore.Retention
import HydraStoreNixLaws.DurablePublication
import HydraWorkerServer.Grpc
import HydraWorkerServerLaws.Grpc

open Lean Hydra.Evaluator Hydra.Store Hydra.Store.DurablePublication

private def require (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def runCmd (cmd : String) (args : Array String) (stdin : Option String := none) : IO String := do
  let res ← IO.Process.output { cmd, args } stdin
  if res.exitCode != 0 then
    throw (IO.userError s!"{cmd} failed ({res.exitCode}):\n{res.stderr}")
  return res.stdout

private def testSeed (nix nixStore : System.FilePath) (root : System.FilePath) : IO Unit := do
  let root ← IO.FS.realPath root
  if !(← (root / "secret").pathExists) then
    let sec ← runCmd nix.toString #["--extra-experimental-features", "nix-command", "key", "generate-secret",
      "--key-name", "durable-test-1"]
    IO.FS.writeFile (root / "secret") sec
    let pub ← runCmd nix.toString #["--extra-experimental-features", "nix-command", "key", "convert-secret-to-public"]
      (some sec)
    IO.FS.writeFile (root / "public") pub.trimAscii.toString
  if !(← (root / "wrong-secret").pathExists) then
    let wsec ← runCmd nix.toString #["--extra-experimental-features", "nix-command", "key", "generate-secret",
      "--key-name", "wrong-test-1"]
    IO.FS.writeFile (root / "wrong-secret") wsec
    let wpub ← runCmd nix.toString #["--extra-experimental-features", "nix-command", "key", "convert-secret-to-public"]
      (some wsec)
    IO.FS.writeFile (root / "wrong-public") wpub.trimAscii.toString
  let originClient : Nix.Client := ⟨nixStore, s!"local?root={root / "origin"}"⟩
  let cacheDir := root / "durable-cache"
  IO.FS.createDirAll cacheDir
  let buildOut ← runCmd nix.toString #[
    "--extra-experimental-features", "nix-command",
    "--store", originClient.store,
    "build", "--no-link", "--json", "--expr",
    r#"derivation { name = "durable-item2"; system = "builtin"; builder = "builtin:buildenv"; derivations = []; manifest = builtins.toFile "durable-leaf" "payload-item2"; allowSubstitutes = false; }"#
  ]
  let parsed ← IO.ofExcept (Json.parse buildOut)
  let entries ← IO.ofExcept parsed.getArr?
  let some first := entries[0]? | throw (IO.userError "missing build result")
  let outputsJson ← IO.ofExcept (first.getObjVal? "outputs")
  let outPath ← IO.ofExcept (outputsJson.getObjValAs? String "out")
  discard <| runCmd nix.toString #[
    "--extra-experimental-features", "nix-command", "store", "sign",
    "--store", originClient.store, "--key-file", (root / "secret").toString, "--recursive", outPath]
  let scope : PublicationEvidence.Scope := ⟨"durable-origin", "publish-1", "/nix/store"⟩
  let (artifact, captured) ← PublicationEvidence.captureAt nix originClient scope outPath
  let expectedSha := PublicationEvidence.closureSha256 captured.table
  let target ← IO.ofExcept (Target.fromJsonStrict (Json.mkObj [
    ("cache", s!"file://{cacheDir}"),
    ("signingKey", (root / "secret").toString)]))
  discard <| publish nix originClient captured target
  IO.FS.writeFile (root / "published.json") (Json.mkObj [
    ("path", toJson artifact.path),
    ("narHash", toJson artifact.narHash),
    ("narSize", toJson artifact.narSize),
    ("closureSha256", toJson expectedSha)
  ]).compress
  IO.println "Seeded signed durable binary cache publication"

private def testRecover (nix nixStore : System.FilePath) (root : System.FilePath) : IO Unit := do
  let root ← IO.FS.realPath root
  let pubKey := (← IO.FS.readFile (root / "public")).trimAscii.toString
  let wrongPubKey := (← IO.FS.readFile (root / "wrong-public")).trimAscii.toString
  let seedJson ← IO.ofExcept (Json.parse (← IO.FS.readFile (root / "published.json")))
  let artifact : PublicationEvidence.Artifact := ⟨
    ← IO.ofExcept (seedJson.getObjValAs? String "path"),
    ← IO.ofExcept (seedJson.getObjValAs? String "narHash"),
    ← IO.ofExcept (seedJson.getObjValAs? Nat "narSize")⟩
  let expectedSha : String ← IO.ofExcept (seedJson.getObjValAs? String "closureSha256")
  let cacheDir := root / "durable-cache"
  -- Recover into a fresh store WITHOUT any ambient trusted-public-keys in NIX_CONFIG.
  let destClient : Nix.Client := ⟨nixStore, s!"local?root={root / "dest"}"⟩
  let cacheClient : Nix.Client := ⟨nixStore, s!"file://{cacheDir}"⟩
  let recScope : PublicationEvidence.Scope := ⟨"durable-receiver", "recover-1", "/nix/store"⟩
  let badRes ← (recover nix cacheClient destClient recScope artifact (some expectedSha) (some wrongPubKey)).toBaseIO
  require (match badRes with | .error _ => true | .ok _ => false)
    "recover unexpectedly accepted a wrong trustedPublicKey"
  let recovered ← recover nix cacheClient destClient recScope artifact (some expectedSha) (some pubKey)
  require (recovered.roots == #[artifact]) "recovered roots mismatch"
  let opts ← verifyTrustOptions (some pubKey)
  let (registry, _) ← Retention.openLocal nix destClient (root / "pins") "durable-receiver" "/nix/store"
  let retained ← registry.ensureWithVerifyOptions "rec-key-1" recovered opts
  match ← registry.observeReferenceWithVerifyOptions retained.handle.reference "replay-1" opts with
  | .retained current =>
    require (PublicationEvidence.closureSha256 current.observation.table == expectedSha)
      "replayed retention closure digest differs"
  | _ => throw (IO.userError "expected retained observation on replay")
  IO.println "Live self-contained DurablePublication recovery check passed"

private def testPreloadedSigs (nix nixStore : System.FilePath) (root : System.FilePath) : IO Unit := do
  let root ← IO.FS.realPath root
  let secretFile := root / "secret"
  let evalClient : Nix.Client := ⟨nixStore, s!"local?root={root / "eval-origin"}"⟩
  let cacheDir := root / "staging-cache"
  IO.FS.createDirAll cacheDir
  let leafExpr :=
    r#"derivation { name = "preloaded-tool"; system = "builtin"; builder = "builtin:buildenv"; derivations = []; manifest = builtins.toFile "preloaded-manifest" "leaf-bytes"; allowSubstitutes = false; }"#
  let buildLeafOut ← runCmd nix.toString #[
    "--extra-experimental-features", "nix-command",
    "--store", evalClient.store,
    "build", "--no-link", "--json", "--expr", leafExpr]
  let leafParsed ← IO.ofExcept (Json.parse buildLeafOut)
  let leafArr ← IO.ofExcept leafParsed.getArr?
  let some leafEntry := leafArr[0]? | throw (IO.userError "missing built tool entry")
  let leafOutputs ← IO.ofExcept (leafEntry.getObjVal? "outputs")
  let leafOut ← IO.ofExcept (leafOutputs.getObjValAs? String "out")
  let nixInstantiate := (nix.parent.getD (System.FilePath.mk ".") / "nix-instantiate").toString
  let expr :=
    s!"derivation \{ name = \"preloaded-item3\"; system = \"builtin\"; builder = \"builtin:buildenv\"; derivations = []; manifest = builtins.toFile \"preloaded-use\" \"ok\"; tool = builtins.storePath \"{leafOut}\"; allowSubstitutes = false; }"
  let drvPath := (← runCmd nixInstantiate #[
    "--impure", "--store", evalClient.store,
    "--expr", expr]).trimAscii.toString
  -- Sign and copy the derivation AND the built input-addressed tool output into the staging cache.
  discard <| runCmd nix.toString #[
    "--extra-experimental-features", "nix-command", "copy", "--derivation",
    "--from", evalClient.store,
    "--to", s!"file://{cacheDir}?secret-key={secretFile}&compression=none",
    "--", drvPath]
  discard <| runCmd nix.toString #[
    "--extra-experimental-features", "nix-command", "copy",
    "--from", evalClient.store,
    "--to", s!"file://{cacheDir}?secret-key={secretFile}&compression=none",
    "--", leafOut]
  -- Populate the worker's local store with the UNSIGNED input-addressed tool only (like dockerTools.buildLayeredImage).
  let workerClient : Nix.Client := ⟨nixStore, s!"local?root={root / "worker-local"}"⟩
  discard <| runCmd nix.toString #[
    "--extra-experimental-features", "nix-command", "copy", "--no-check-sigs",
    "--from", evalClient.store, "--to", workerClient.store, "--", leafOut]
  let job : Iets.Job := ⟨drvPath, #[("out", none)]⟩
  let req ← IO.ofExcept (DerivationEvidence.request "/nix/store" job "out")
  let srcEp : DerivationReplica.Endpoint :=
    ⟨⟨nixStore, s!"file://{cacheDir}"⟩, ⟨"ci/cache", "occ-1", "/nix/store"⟩⟩
  let dstEp : DerivationReplica.Endpoint :=
    ⟨workerClient, ⟨"ci/local", "occ-1", "/nix/store"⟩⟩
  -- By default, staging MUST fail closed on unsigned preloaded paths under require-sigs = true.
  let defaultAttempt ← (DerivationReplica.stageAdvertised nix srcEp dstEp req).toBaseIO
  require (match defaultAttempt with | .error _ => true | .ok _ => false)
    "stageAdvertised unexpectedly accepted unsigned preloaded path without opt-in"
  -- With opt-in signature import enabled, preloaded matching paths get signatures and staging succeeds.
  DerivationReplica.importPreloadedSignatures nix srcEp dstEp req
  let receipt ← DerivationReplica.stageAdvertised nix srcEp dstEp req
  require (receipt.root.path == drvPath) "staged derivation root mismatch"
  IO.println "Live preloaded image signature import check passed"

def main (args : List String) : IO Unit := do
  -- 1. Strict PrivateS3Cache validation
  let validS3 : PrivateS3Cache :=
    ⟨"hydra-cache.prod-1", "us-east-1", some "https://s3.us-east-1.amazonaws.com", some "zstd"⟩
  let readSel ← IO.ofExcept validS3.selector
  require (readSel == "s3://hydra-cache.prod-1?region=us-east-1&endpoint=https://s3.us-east-1.amazonaws.com&scheme=https")
    s!"unexpected read selector: {readSel}"
  require (!readSel.contains "secret-key") "read selector must never carry secret-key"
  let writeSel ← IO.ofExcept (validS3.writeSelector "/run/hydra-cache/signing-key")
  require (writeSel == s!"{readSel}&compression=zstd&secret-key=/run/hydra-cache/signing-key")
    s!"unexpected write selector: {writeSel}"

  -- 2. Strict JSON refusal checks (unknown fields, injection, bad signingKey, ambiguous policies)
  let badTargets : List (String × Json) := [
    ("unknown top-level field", Json.mkObj [
      ("privateS3Cache", Json.mkObj [("bucket", "my-bucket"), ("region", "us-east-1")]),
      ("signingKey", "/run/hydra-cache/signing-key"),
      ("extra", true)]),
    ("unknown s3 field", Json.mkObj [
      ("privateS3Cache", Json.mkObj [("bucket", "my-bucket"), ("region", "us-east-1"), ("profile", "bad")]),
      ("signingKey", "/run/hydra-cache/signing-key")]),
    ("relative signingKey", Json.mkObj [
      ("privateS3Cache", Json.mkObj [("bucket", "my-bucket"), ("region", "us-east-1")]),
      ("signingKey", "relative/key")]),
    ("query-injected signingKey", Json.mkObj [
      ("privateS3Cache", Json.mkObj [("bucket", "my-bucket"), ("region", "us-east-1")]),
      ("signingKey", "/run/key&compression=none")]),
    ("invalid compression", Json.mkObj [
      ("privateS3Cache", Json.mkObj [("bucket", "my-bucket"), ("region", "us-east-1"), ("compression", "lz4")]),
      ("signingKey", "/run/hydra-cache/signing-key")]),
    ("bad bucket label", Json.mkObj [
      ("privateS3Cache", Json.mkObj [("bucket", "bad..bucket"), ("region", "us-east-1")]),
      ("signingKey", "/run/hydra-cache/signing-key")]),
    ("endpoint with path", Json.mkObj [
      ("privateS3Cache", Json.mkObj [("bucket", "my-bucket"), ("region", "us-east-1"), ("endpoint", "https://s3.example.com/prefix")]),
      ("signingKey", "/run/hydra-cache/signing-key")]),
    ("both cache and privateS3Cache", Json.mkObj [
      ("cache", "file:///tmp/cache"),
      ("privateS3Cache", Json.mkObj [("bucket", "my-bucket"), ("region", "us-east-1")]),
      ("signingKey", "/run/hydra-cache/signing-key")]),
    ("inline secret-key in cache URL", Json.mkObj [
      ("cache", "file:///tmp/cache?secret-key=/run/key"),
      ("signingKey", "/run/hydra-cache/signing-key")])
  ]
  for (label, json) in badTargets do
    match Target.fromJsonStrict json with
    | .ok _ => throw (IO.userError s!"expected refusal for {label}")
    | .error _ => pure ()

  -- 3. Valid Target JSON parsing (both privateS3Cache and binaryCache)
  let okS3 ← IO.ofExcept (Target.fromJsonStrict (Json.mkObj [
    ("privateS3Cache", Json.mkObj [
      ("bucket", "hydra-cache"), ("region", "us-west-2"), ("compression", "none")]),
    ("signingKey", "/run/hydra-cache/signing-key")]))
  let (rs, ws) ← IO.ofExcept okS3.selectors
  require (rs == "s3://hydra-cache?region=us-west-2" &&
    ws == "s3://hydra-cache?region=us-west-2&compression=none&secret-key=/run/hydra-cache/signing-key")
    "unexpected parsed privateS3Cache selectors"

  let okFile ← IO.ofExcept (Target.fromJsonStrict (Json.mkObj [
    ("cache", "file:///var/cache/hydra"),
    ("signingKey", "/run/hydra-cache/signing-key")]))
  let (frs, fws) ← IO.ofExcept okFile.selectors
  require (frs == "file:///var/cache/hydra" &&
    fws == "file:///var/cache/hydra?secret-key=/run/hydra-cache/signing-key")
    "unexpected parsed file cache selectors"

  match args with
  | [] => pure ()
  | ["seed", nix, nixStore, root] => testSeed nix nixStore root
  | ["recover", nix, nixStore, root] => testRecover nix nixStore root
  | ["preloaded-sigs", nix, nixStore, root] => testPreloadedSigs nix nixStore root
  | _ => throw (IO.userError "unexpected DurableS3Publication arguments")

  IO.println "DurableS3Publication policy and selector checks passed"
