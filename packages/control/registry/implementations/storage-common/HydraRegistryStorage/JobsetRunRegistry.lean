module

public import HydraRegistryApi.JobsetRunRegistry
import HydraSqlApi.Batch
import HydraSqlApi.Identifier
import HydraSqlApi.Reply

/-! Decode committed jobset registry rows from the SQLite and PostgreSQL clients. -/

namespace Hydra.Controller.JobsetRunRegistrySql

open JobsetRunRegistry

/-- Row ceiling shared by the SQLite and PostgreSQL registry queries. -/
@[expose] public def maxPageSize : Nat := 256

private def parseHex (encoded : String) : IO ByteArray :=
  Hydra.Sql.decodeBlobIO "invalid blob from SQL jobset run registry" encoded

private def invalidRun : IO.Error := IO.userError "invalid reply from SQL jobset run registry"

private def parseRun : List String → IO (Run ByteArray ByteArray)
  | [invocation, submission, binding] => do
    let attempt := ⟨← Hydra.Sql.decodeUInt64 invocation, 0⟩
    return ⟨← parseHex submission, ← parseHex binding, attempt⟩
  | _ => throw invalidRun

/-- Recover the accepted request, original input binding, and assigned attempt. -/
public def parseRegistration (answer : String) : IO (Registration ByteArray ByteArray) := do
  match answer.splitOn ":" with
  | "accepted" :: fields => return .accepted (← parseRun fields)
  | "replayed" :: fields => return .replayed (← parseRun fields)
  | ["conflict"] => return .conflict
  | ["exhausted"] => return .exhausted
  | _ => throw invalidRun

/-- Decode a registry search for a single trigger. -/
public def parseLookup (answer : String) : IO (Option (Run ByteArray ByteArray)) := do
  if answer.isEmpty then return none
  return some (← parseRun (answer.splitOn ":"))

private def parseEntry (row : String) : IO (ByteArray × Run ByteArray ByteArray) := do
  let trigger :: fields := row.splitOn ":" | throw invalidRun
  return (← parseHex trigger, ← parseRun fields)

/-- Decode the last fresh registration seen for one scope. -/
public def parseLatest (answer : String) : IO (Option (ByteArray × Run ByteArray ByteArray)) :=
  Hydra.Sql.parseOptionalLine answer parseEntry "invalid reply from SQL jobset run registry"

/-- Decode all the registered trigger identities in a scoped snapshot. -/
public def parseInventory (answer : String) : IO (Array (ByteArray × Run ByteArray ByteArray)) := do
  if answer.isEmpty then return #[]
  (answer.splitOn "\n").toArray.mapM parseEntry

end Hydra.Controller.JobsetRunRegistrySql
