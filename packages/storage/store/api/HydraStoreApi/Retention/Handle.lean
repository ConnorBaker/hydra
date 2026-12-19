module

public import Lean.Data.Json.FromToJson.Basic
import Lean.Data.Json.Parser

namespace Hydra.Store.Retention

open Lean

@[expose] public def validKey (key : String) : Bool :=
  !key.isEmpty && key.length ≤ 128 && key.toList.all fun c =>
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_-".contains c

@[expose] public def validIdentity (identity : String) : Bool :=
  identity.length == 64 && identity.toList.all fun c => "0123456789abcdef".contains c

/-- An immutable retention operation within one local registry. -/
public structure Handle where
  /-- Stable operation name chosen by the caller. -/
  key : String
  /-- Logical destination of the retained closure. -/
  destination : String
  /-- Canonical directory of the authority that owns this operation. -/
  directory : String
  /-- An opaque identity assigned when the immutable binding is first prepared. -/
  identity : String
  deriving DecidableEq

@[expose] public def Handle.canonical (handle : Handle) : String :=
  (Json.mkObj [("key", toJson handle.key), ("destination", toJson handle.destination),
    ("directory", toJson handle.directory), ("identity", toJson handle.identity)]).compress

/-- A stable reference for persisted completion evidence. Possession of
these bytes does not confer authority to release the root. -/
@[expose] public def Handle.reference (handle : Handle) : ByteArray := handle.canonical.toUTF8

/-- Decode a historical reference. A registry checks the decoded destination
and directory again before looking up the key. -/
public def Handle.decodeReference (reference : ByteArray) : Except String Handle := do
  let some raw := String.fromUTF8? reference | throw "invalid retention reference encoding"
  let json ← Json.parse raw
  let key ← json.getObjValAs? String "key"
  let destination ← json.getObjValAs? String "destination"
  let directory ← json.getObjValAs? String "directory"
  let identity ← json.getObjValAs? String "identity"
  unless validKey key && !destination.isEmpty && (System.FilePath.mk directory).isAbsolute &&
      validIdentity identity do
    throw "invalid retention reference"
  return ⟨key, destination, directory, identity⟩

end Hydra.Store.Retention
