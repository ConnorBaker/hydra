module

public import HydraAuthority.Fencing.Publication
public import HydraFoundationAlgebras.FencedCell
public import HydraStore.Retention
import all HydraStore.Retention
import Lean.Data.Json

/-! A mutable pointer served from one local retention registry. All installs,
reads, publications and releases use its existing lock. The registry directory
and name histories must be protected from replacement and rollback. Installation
and submission are trusted ports. Authenticate writers and the release rank
before invoking them. The rename establishes visibility. The caller supplies any power-loss
durability guarantee. -/

namespace Hydra.Store.MutablePublication

open Hydra.Store Hydra.Store.Retention Hydra.Fencing Lean
open Hydra.Semantics.FencedCell (Cell)

/-- A visible value binds one release rank to the exact retention operation.
Equal artifact metadata at another operation cannot stand in for it. -/
public structure Release where
  /-- Release order assigned by the publishing policy. -/
  rank : Nat
  /-- Canonical reference to the immutable binding at this registry. -/
  reference : String
  /-- Selected path, NAR hash and size in binding order. -/
  roots : Array (String × String × Nat)
  deriving DecidableEq, FromJson, ToJson

/-- Prepare a release from an observed binding. Publication will verify it
again at the destination. -/
public def releaseOf (rank : Nat) (retained : Retained) : Release :=
  ⟨rank, (String.fromUTF8? retained.handle.reference).getD "",
    retained.observation.roots.map fun a => (a.path, a.narHash, a.narSize)⟩

private structure Record where
  history : String
  name : String
  destination : String
  directory : String
  selector : String
  storeDir : String
  epoch : Nat
  visible : Option Release
  deriving FromJson, ToJson

-- The leading dot separates pointer and staging names from all valid
-- operation keys. Restrict the suffix to one segment without periods.
/-- Serving path for a validated name in this registry. -/
public def file (registry : Registry) (name : String) : System.FilePath :=
  registry.directory / (".publication-" ++ name)

/-- Canonical serving record, including registry, name and history. -/
public def encode (registry : Registry) (id : Destination) (state : Cell (Option Release)) : String :=
  let record : Record := ⟨id.history, id.name, registry.destination, registry.directory.toString,
    registry.client.store, registry.storeDir.toString, state.epoch, state.observation⟩
  (toJson record).compress

private def readLocked (registry : Registry) (id : Destination) : IO (Cell (Option Release)) := do
  unless validKey id.name && validIdentity id.history do throw (IO.userError "invalid publication name")
  let raw ← IO.FS.readFile (file registry id.name)
  let saved : Record ← IO.ofExcept (Json.parse raw >>= fromJson?)
  let state : Cell (Option Release) := ⟨saved.epoch, saved.visible⟩
  unless encode registry id state == raw do throw (IO.userError "publication history changed")
  return state

/-- Provision a fresh name exactly once. Replacement readers and writers
retain the returned identity independently of the name's mutable contents. -/
public def create (registry : Registry) (name : String) (epoch : Nat) : IO Destination := do
  unless validKey name do throw (IO.userError "invalid publication name")
  registry.withLock do
    let path := file registry name
    if (← absentOr path.symlinkMetadata).isSome then throw (IO.userError "publication name in use")
    let id : Destination := ⟨name, ← freshIdentity⟩
    writeRecord path (encode registry id ⟨epoch, none⟩)
    return id

/-- Observe the current pointer. This read supplies no fresh retention. -/
public def read (registry : Registry) (id : Destination) : IO (Cell (Option Release)) :=
  registry.withLock (readLocked registry id)

/-- Trusted installation fences older writers and preserves the incumbent. -/
public def install (registry : Registry) (id : Destination) (epoch : Nat) : IO Unit :=
  registry.withLock do
    let current ← readLocked registry id
    writeRecord (file registry id.name) (encode registry id (current.install epoch))

private def commit (registry : Registry) (id : Destination) (q : Update Release)
    (retained : Retained) : IO Unit := do
  let current ← readLocked registry id
  unless q.accept id Release.rank current do throw (IO.userError "publication comparison refused")
  let scope : PublicationEvidence.Scope := ⟨registry.destination, id.history, registry.storeDir⟩
  discard <| PublicationEvidence.capture registry.nix registry.client scope
    retained.observation.roots (some retained.original)
  writeRecord (file registry id.name) (encode registry id (q.apply id Release.rank current))

/-- Apply one update while this registry excludes release. Recheck the
exact binding, roots, authorization epoch and incumbent. Capture the
closure inside that interval, before replacing the serving file. The store
must preserve trust and availability through the rename. A failed reply
can hide a committed update. Read the head before deciding how to retry. -/
public def publish (registry : Registry) (id : Destination) (q : Update Release)
    (retained : Retained) : IO Unit := do
  unless q.next = releaseOf q.next.rank retained ∧
      q.next.reference.toUTF8 = retained.handle.reference ∧ q.next.roots ≠ #[] do
    throw (IO.userError "publication differs from the selected retained release")
  registry.withRetained retained.handle.key retained (commit registry id q retained)

end Hydra.Store.MutablePublication
