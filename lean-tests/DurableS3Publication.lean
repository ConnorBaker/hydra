import HydraStore.DurablePublication
import HydraStoreLaws.DurablePublication
import HydraWorkerServer.Grpc

open Lean Hydra.Store.DurablePublication

private def require (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

def main : IO Unit := do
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

  IO.println "DurableS3Publication policy and selector checks passed"
