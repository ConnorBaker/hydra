module

public import HydraRegistryRpc.JobsetRunRegistry.Grpc
public import HydraRegistrySQLite.JobsetRunRegistry
public import Lean.Data.Json

/-! Attach native trigger listeners to the exact SQLite history used by the
gateway's direct ports. This mode assumes the same local filesystem namespace
and a protected database path shared by the listeners and gateway. -/

public section

namespace Hydra.Controller.JobsetRunRegistry.ColocatedSQLite

open Lean
open Hydra.Controller.SQLiteJobsetRunRegistry (Attachment)

/-- The same protected registry can be served by more than one local listener. -/
structure Listener where
  host : Option String := none
  port : Nat
  timeoutMs : Option Nat := none
  deriving FromJson

/-- Select physical listeners for one stable logical registry. -/
structure Route where
  authority : String
  listeners : Array Listener
  deriving FromJson

/-- Attached listeners and the gateway share this local filesystem. -/
def localAddress (host : String) : Bool :=
  host == "127.0.0.1" || host == "localhost"

def Listener.endpoint (listener : Listener) : IO Grpc.Endpoint := do
  let host := listener.host.getD "127.0.0.1"
  let timeout := listener.timeoutMs.getD 1000
  unless localAddress host && 0 < listener.port && listener.port < UInt16.size && timeout > 0 do
    throw (IO.userError "attached trigger listeners require a loopback address, valid port, and positive deadline")
  return ⟨"127.0.0.1", listener.port.toUInt16, timeout⟩

private def wireName (attachment : Attachment) : ByteArray :=
  (toJson (
    "hydra.sqlite.trigger-attachment.v1", attachment.database.toString,
    attachment.authority.data.map UInt8.toNat, attachment.identity.data.map UInt8.toNat
  )).compress.toUTF8

/-- A local registry handle and its exact native listener binding. -/
structure History where
  registry : Grpc.ByteRegistry
  attachment : Attachment

/-- The opaque authority bytes used by the native adapter. -/
def History.authority (history : History) : ByteArray :=
  wireName history.attachment

/-- Bind the same logical name and canonical path on both sides. An opaque
correlation token remains stable when either listener process restarts. -/
def openRegistry (sqlite database : System.FilePath) (authority : String) :
    IO History := do
  unless !authority.trimAscii.isEmpty && authority.utf8ByteSize ≤ 1024 do
    throw (IO.userError "expected a nonempty logical trigger registry authority of at most 1024 UTF-8 bytes")
  let (registry, attachment) ← SQLiteJobsetRunRegistry.openAttachedRegistry sqlite database authority.toUTF8
  return ⟨registry, attachment⟩

private def across (clients : Array Grpc.ByteRegistry) (preferred : IO.Ref Nat)
    (invoke : Grpc.ByteRegistry → IO α) : IO α := do
  let start ← preferred.get
  let mut failure := IO.userError "no attached trigger registry listener is configured"
  for offset in [:clients.size] do
    let index := (start + offset) % clients.size
    let some client := clients[index]? | throw failure
    match ← (invoke client).toBaseIO with
    | .ok result =>
      preferred.set index
      return result
    | .error cause => failure := cause
  throw failure

/-- Use only listeners that can observe the gateway's own registry binding.
A failure supplies no local fallback. Another listener can retry the exact
operation under the same binding and its original durable identity. -/
def Route.open (route : Route) (history : History) : IO Grpc.ByteRegistry := do
  unless !route.listeners.isEmpty do throw (IO.userError "configure at least one attached trigger listener")
  unless route.authority.toUTF8 == history.attachment.authority do
    throw (IO.userError "the trigger listener route names a different local registry authority")
  let endpoints ← route.listeners.mapM Listener.endpoint
  let clients := endpoints.map fun endpoint => Grpc.client history.authority (pure endpoint)
  let preferred ← IO.mkRef 0
  let call := fun {α : Type} (invoke : Grpc.ByteRegistry → IO α) => across clients preferred invoke
  let registry : Grpc.ByteRegistry := {
    ensure := fun scope trigger request binding => call fun client => client.ensure scope trigger request binding
    lookup := fun scope trigger => call fun client => client.lookup scope trigger
    latest := fun scope => call fun client => client.latest scope
    inventory := fun scope => call fun client => client.inventory scope
    pageCeiling := some ⟨Grpc.maxPageSize, by decide⟩
    page := fun scope after limit => call fun client => client.page scope after limit }
  discard (registry.lookup ByteArray.empty ByteArray.empty)
  return registry

end Hydra.Controller.JobsetRunRegistry.ColocatedSQLite
