module

public import HydraStore.PublicationEvidence
import Lean.Data.Json.FromToJson.Basic
import Lean.Data.Json.Parser
import Std.Http.Data.URI

/-!
Durable binary-cache publication and cold recovery for Nix closures.

A worker supervisor publishes a freshly captured closure to a provisioned binary
cache (such as a private S3 bucket authenticated via EKS Pod Identity or IAM
role credentials) and verifies every path's metadata and signature at the
destination before committing terminal realization success. AWS credentials and
signing keys stay strictly outside the sandboxed Nix build process.
-/

namespace Hydra.Store.DurablePublication

open Lean
open Hydra.Store.PublicationEvidence (Artifact Metadata Table Scope Receipt
  checkClosure sameObservation closureSha256 readMetadata resolve capture)

private def freshCacheArgs : Array String :=
  #["--option", "narinfo-cache-positive-ttl", "0",
    "--option", "narinfo-cache-negative-ttl", "0"]

private def lowerAlphaNum (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9')

private def validComponent (decoded : Option String) : Bool :=
  decoded.any fun value => value.all (fun c => c.toNat ≥ 32 && c.toNat != 127)

/-- A provisioned HTTP(S) or absolute file binary cache selector without
inline query parameters or fragments. -/
public def binaryCacheSelector (selector : String) : Bool := Id.run do
  let some uri := Std.Http.URI.parse? selector | return false
  let some authority := uri.authority | return false
  if uri.query.isSome || uri.fragment.isSome ||
      !uri.path.segments.all (fun part => validComponent part.decode) then return false
  if selector.startsWith "file:///" then return true
  unless selector.startsWith "https://" || selector.startsWith "http://" do return false
  if let some info := authority.userInfo then
    unless validComponent info.username.decode &&
        info.password.all (fun part => validComponent part.decode) do return false
  if let .empty := authority.host then return false
  return match authority.port with
    | .omitted => true
    | .value n => n > 0
    | .empty => false

private def validSigningKeyPath (path : System.FilePath) : Bool :=
  let text := path.toString
  path.isAbsolute && !text.isEmpty &&
    text.toList.all fun c =>
      c.isAlphanum || "/._+-".contains c

private def validCompression (value : String) : Bool :=
  ["none", "xz", "bzip2", "zstd"].contains value

private def s3EndpointOption (endpoint : String) : Except String String := do
  unless (endpoint.startsWith "https://" || endpoint.startsWith "http://") &&
      binaryCacheSelector endpoint &&
      endpoint.all (fun c => lowerAlphaNum c || ('A' ≤ c && c ≤ 'Z') || ":/.-[]".contains c) do
    throw "expected a provisioned S3 endpoint origin"
  let some uri := Std.Http.URI.parse? endpoint | throw "invalid S3 endpoint origin"
  let some authority := uri.authority | throw "missing S3 endpoint authority"
  unless authority.userInfo.isNone && uri.path.segments.isEmpty do
    throw "S3 endpoint must be an origin without user info"
  let scheme := if endpoint.startsWith "https://" then "https" else "http"
  return s!"&endpoint={endpoint}&scheme={scheme}"

/-- Provisioned private S3 binary cache policy. Credentials come solely from the
process's ambient AWS identity (EKS Pod Identity, IRSA, or IAM role), never from
the policy document. -/
public structure PrivateS3Cache where
  bucket : String
  region : String
  endpoint : Option String := none
  compression : Option String := none
  deriving BEq, DecidableEq, Repr, FromJson, ToJson

/-- Parse a `PrivateS3Cache` object strictly, rejecting unknown fields. -/
public def PrivateS3Cache.fromJsonStrict (value : Json) : Except String PrivateS3Cache := do
  let options ← value.getObj?
  unless options.toList.all (fun (key, _) =>
      ["bucket", "region", "endpoint", "compression"].contains key) do
    throw "unexpected private S3 cache field"
  fromJson? value

/-- Validate the S3 bucket, region, optional endpoint, and optional compression,
returning the read-only Nix `s3://` store selector (never carrying a secret key). -/
public def PrivateS3Cache.selector (cache : PrivateS3Cache) : Except String String := do
  let name := cache.bucket
  unless 3 ≤ name.length && name.length ≤ 63 &&
      name.all (fun c => lowerAlphaNum c || c == '-' || c == '.') &&
      (name.splitOn ".").all (fun label =>
        label.toList.head?.any lowerAlphaNum && label.toList.getLast?.any lowerAlphaNum) do
    throw "invalid provisioned S3 bucket"
  unless !cache.region.isEmpty && cache.region.all (fun c => lowerAlphaNum c || c == '-') do
    throw "invalid provisioned S3 region"
  if let some comp := cache.compression then
    unless validCompression comp do
      throw "invalid provisioned S3 compression"
  let endpoint ← cache.endpoint.mapM s3EndpointOption
  return s!"s3://{name}?region={cache.region}{endpoint.getD ""}"

/-- Build the signed write selector for this private S3 cache using an absolute
signing key path. -/
public def PrivateS3Cache.writeSelector (cache : PrivateS3Cache) (signingKey : System.FilePath) :
    Except String String := do
  let base ← cache.selector
  unless validSigningKeyPath signingKey do
    throw "invalid binary cache signing key path"
  let comp := match cache.compression with
    | some c => s!"&compression={c}"
    | none => ""
  return s!"{base}{comp}&secret-key={signingKey}"

/-- Provisioned binary cache policy shared by workers (upload) and receivers (recovery). -/
public inductive CachePolicy where
  | binaryCache (url : String)
  | privateS3 (cache : PrivateS3Cache)
  deriving BEq, DecidableEq, Repr

/-- Parse exactly one of `"cache"` or `"privateS3Cache"` from a JSON object. -/
public def CachePolicy.fromJsonFields (json : Json) : Except String CachePolicy := do
  let fields ← json.getObj?
  match fields.get? "cache", fields.get? "privateS3Cache" with
  | some value, none =>
    let url ← (fromJson? value : Except String String)
    unless binaryCacheSelector url do
      throw "expected a provisioned binary cache URL"
    return .binaryCache url
  | none, some value =>
    let s3 ← PrivateS3Cache.fromJsonStrict value
    discard <| s3.selector
    return .privateS3 s3
  | _, _ => throw "expected exactly one binary cache policy"

/-- Read-only Nix store selector for verification or recovery. Never embeds a signing key. -/
public def CachePolicy.readSelector : CachePolicy → Except String String
  | .binaryCache u => do
    unless binaryCacheSelector u do
      throw "expected a provisioned binary cache URL"
    return u
  | .privateS3 s3 => s3.selector

/-- Signed Nix store selector for durable publication. -/
public def CachePolicy.writeSelector (policy : CachePolicy) (signingKey : System.FilePath) :
    Except String String :=
  match policy with
  | .binaryCache _ => do
    let base ← policy.readSelector
    unless validSigningKeyPath signingKey do
      throw "invalid binary cache signing key path"
    let delim := if base.contains '?' then "&" else "?"
    return s!"{base}{delim}secret-key={signingKey}"
  | .privateS3 s3 => s3.writeSelector signingKey

/-- Worker-side durable publication target: a validated cache policy and the
absolute path to the cache's secret signing key. -/
public structure Target where
  policy : CachePolicy
  signingKey : System.FilePath
  deriving BEq, DecidableEq, Repr

/-- Parse a worker `publicationCache` JSON object strictly. -/
public def Target.fromJsonStrict (json : Json) : Except String Target := do
  let fields ← json.getObj?
  for (key, _) in fields.toList do
    unless ["cache", "privateS3Cache", "signingKey"].contains key do
      throw s!"unexpected publication cache field {key}"
  let policy ← CachePolicy.fromJsonFields json
  let keyText ← json.getObjValAs? String "signingKey"
  let keyPath : System.FilePath := ⟨keyText⟩
  unless validSigningKeyPath keyPath do
    throw "publicationCache.signingKey must be an absolute path without special characters"
  discard <| policy.writeSelector keyPath
  return ⟨policy, keyPath⟩

/-- Validate both read and signed write selectors for a target. -/
public def Target.selectors (target : Target) : Except String (String × String) := do
  let read ← target.policy.readSelector
  let write ← target.policy.writeSelector target.signingKey
  return (read, write)

private def validPublicKey (text : String) : Bool :=
  match text.splitOn ":" with
  | [name, key] =>
    !name.isEmpty && !key.isEmpty &&
      name.toList.all (fun c => c.isAlphanum || "-._+@".contains c) &&
      key.toList.all (fun c => c.isAlphanum || "+/=".contains c)
  | _ => false

/-- Derive the Nix public key from the configured secret signing key via stdin
so the secret never appears in command-line arguments. -/
public def Target.publicKey (target : Target) (nix : System.FilePath) : IO String := do
  let _ ← IO.ofExcept target.selectors
  let secret ← IO.FS.readFile target.signingKey
  let result ← IO.Process.output {
    cmd := nix.toString
    args := #["--extra-experimental-features", "nix-command", "key", "convert-secret-to-public"]
  } (some secret)
  unless result.exitCode == 0 do
    throw (IO.userError s!"nix key convert-secret-to-public failed (exit {result.exitCode})\n{result.stderr}")
  let pub := result.stdout.trimAscii.toString
  unless validPublicKey pub do
    throw (IO.userError "derived binary cache public key is invalid")
  return pub

/-- Evidence that a freshly captured local closure was durably copied to and
verified (exact closure metadata + signatures on every member) at the
provisioned destination cache. -/
public structure PublishedReceipt (origin : Receipt) where
  private mk ::
  /-- Read-only selector of the verified destination cache. -/
  destinationSelector : String
  /-- Public key whose signature was verified on every closure member. -/
  publicKey : String
  /-- Remote metadata table observed with fresh narinfo TTLs after upload. -/
  destinationTable : Table
  /-- Remote metadata matches the captured local closure at every store path. -/
  exactMetadata : sameObservation origin.table destinationTable = true
  /-- Every selected root and direct reference resolves within the destination table. -/
  destinationChecked : checkClosure destinationTable origin.roots = true

/-- The destination cache carries the exact same closure digest as the worker's
local capture. -/
public theorem PublishedReceipt.closureSha256_eq {origin : Receipt}
    (receipt : PublishedReceipt origin) :
    closureSha256 origin.table = closureSha256 receipt.destinationTable :=
  PublicationEvidence.closureSha256_eq receipt.exactMetadata

/-- Every store path's normalized metadata agrees between the worker's local
store and the verified durable cache. -/
public theorem PublishedReceipt.metadata_eq {origin : Receipt}
    (receipt : PublishedReceipt origin) (path : String) :
    origin.table[path]?.map Metadata.normalized =
      receipt.destinationTable[path]?.map Metadata.normalized :=
  (PublicationEvidence.sameObservation_iff origin.table receipt.destinationTable).mp
    receipt.exactMetadata path

/-- Under a coherent view of the destination cache, all selected roots are
usable from that cache. -/
public theorem PublishedReceipt.usable {origin : Receipt}
    (receipt : PublishedReceipt origin)
    {declared : Artifact → Set String} {resolution : String → Option Artifact}
    {accepted : Set Artifact}
    (coherent : PublicationEvidence.Coherent receipt.destinationTable declared resolution accepted) :
    AddressedClosure.usable declared resolution accepted {r | r ∈ origin.roots} :=
  PublicationEvidence.checkClosure_sound receipt.destinationChecked coherent

private def runNix (nix : System.FilePath) (args : Array String)
    (input : Option String := none) : IO String := do
  let result ← IO.Process.output {
    cmd := nix.toString
    args := #["--extra-experimental-features", "nix-command"] ++ args
  } input
  unless result.exitCode == 0 do
    throw (IO.userError s!"nix command failed (exit {result.exitCode})\n{result.stderr}")
  return result.stdout

private def readRemoteClosure (nix : System.FilePath) (storeSelector : String)
    (storeDir : System.FilePath) (paths : Array String) : IO (String × Table) := do
  let json ← runNix nix
    (#["--store", storeSelector] ++ freshCacheArgs ++
      #["path-info", "--recursive", "--json", "--json-format", "2", "--"] ++ paths)
  let table ← IO.ofExcept (readMetadata storeDir json)
  return (json, table)

/-- Require every path in the remote `path-info` response to carry a signature
from the named trusted key. This closes Nix's `--no-contents` gap on
content-addressed paths, which Nix otherwise treats as self-verifying without
checking signatures. -/
private def checkSignerPresent (rawJson : String) (trustedPublicKey : String) : Except String Unit := do
  let [keyName, _] := trustedPublicKey.splitOn ":"
    | throw "invalid trusted public key"
  let prefix_ := keyName ++ ":"
  let info ← (← (← Json.parse rawJson).getObjVal? "info").getObj?
  for (basename, row) in info.toArray do
    let sigs ← row.getObjValAs? (Array String) "signatures"
    unless sigs.any (·.startsWith prefix_) do
      throw s!"remote binary cache path {basename} lacks signature from {keyName}"

private def verifyRemoteSignatures (nix : System.FilePath) (storeSelector : String)
    (rawJson : String) (table : Table) (trustedPublicKey : Option String) : IO Unit := do
  let trustArgs ← match trustedPublicKey with
    | some pub => do
      unless validPublicKey pub do
        throw (IO.userError "invalid trusted public key")
      IO.ofExcept (checkSignerPresent rawJson pub)
      pure #["--option", "require-sigs", "true", "--option", "trusted-public-keys", pub,
        "--option", "extra-trusted-public-keys", "", "--sigs-needed", "1"]
    | none => pure #["--option", "require-sigs", "true"]
  let stdinPaths := String.intercalate "\n" (table.toList.map Prod.fst) ++ "\n"
  discard <| runNix nix
    (#["--store", storeSelector] ++ freshCacheArgs ++
      #["store", "verify", "--no-contents"] ++ trustArgs ++ #["--stdin"])
    (some stdinPaths)

/-- Sign and copy the exact captured closure from `originClient` to the
provisioned durable cache, then re-read the remote closure with fresh narinfo
TTLs and verify signatures on every member before returning. -/
public def publish (nix : System.FilePath) (originClient : Nix.Client)
    (origin : Receipt) (target : Target) : IO (PublishedReceipt origin) := do
  let (readSel, writeSel) ← IO.ofExcept target.selectors
  let pub ← target.publicKey nix
  let rootPaths := origin.roots.map Artifact.path
  discard <| runNix nix
    (freshCacheArgs ++ #["copy", "--from", originClient.store, "--to", writeSel, "--"] ++ rootPaths)
  let (rawJson, remoteTable) ← readRemoteClosure nix readSel origin.scope.storeDir rootPaths
  if checked : checkClosure remoteTable origin.roots = true ∧
      sameObservation origin.table remoteTable = true then
    verifyRemoteSignatures nix readSel rawJson remoteTable (some pub)
    return ⟨readSel, pub, remoteTable, checked.2, checked.1⟩
  else
    throw (IO.userError "durable binary cache closure differs from the captured worker closure")

/-- Recover and locally verify a worker-published closure directly from a
read-only binary cache (such as `PrivateS3Cache` authenticated via EKS Pod
Identity or IAM) using the exact artifact identity and optional closure digest
from PostgreSQL. Fails closed on bad credentials, missing dependencies,
unsigned entries, or metadata mismatch. -/
public def recover (nix : System.FilePath) (cache : Nix.Client) (destination : Nix.Client)
    (scope : Scope) (root : Artifact) (expectedClosureSha256 : Option String)
    (trustedPublicKey : Option String := none) : IO Receipt := do
  let (rawJson, remoteTable) ← readRemoteClosure nix cache.store scope.storeDir #[root.path]
  unless checkClosure remoteTable #[root] do
    throw (IO.userError "remote binary cache closure does not match the recorded root artifact")
  unless expectedClosureSha256.all (· == closureSha256 remoteTable) do
    throw (IO.userError "remote binary cache closure digest differs from the recorded worker receipt")
  verifyRemoteSignatures nix cache.store rawJson remoteTable trustedPublicKey
  let copyTrust ← match trustedPublicKey with
    | some pub => do
      unless validPublicKey pub do
        throw (IO.userError "invalid trusted public key")
      pure #["--option", "require-sigs", "true", "--option", "trusted-public-keys", pub,
        "--option", "extra-trusted-public-keys", ""]
    | none => pure #["--option", "require-sigs", "true"]
  discard <| runNix nix
    (freshCacheArgs ++ copyTrust ++
      #["copy", "--from", cache.store, "--to", destination.store, "--", root.path])
  let received ← capture nix destination scope #[root] (some remoteTable)
  unless expectedClosureSha256.all (· == closureSha256 received.table) do
    throw (IO.userError "recovered local closure digest differs from the recorded worker receipt")
  return received

end Hydra.Store.DurablePublication
