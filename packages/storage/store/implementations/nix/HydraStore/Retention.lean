module

public import HydraStore.PublicationEvidence
public import HydraStoreApi.Retention.Handle
import Lean.Data.Json.FromToJson.Basic
import Lean.Data.Json.Parser
import HydraFoundation.Config

/-!
An opted-in, colocated Nix store retains a verified closure through ordinary
garbage collection by registering an indirect GC root. Hydra keeps the exact
binding and a release tombstone in an operator-owned persistent directory.
All writers for this directory use the same lock. Recovery covers process
loss. Filesystem durability after machine or disk loss belongs to deployment.
Preserve the bindings, tombstones and lock files throughout the directory's
lifetime. Restoring an earlier image requires a new authority directory.

Observations recheck the live closure. The guarantee between successful
observations relies on Nix preserving the identity and references of valid
rooted paths, and on the operator protecting the directory and keeping the
same logical store. A replacement of store contents, loss of root state, or a
change in trust policy needs new evidence.
-/

namespace Hydra.Store.Retention

open Lean PublicationEvidence

private def freshIdentity : IO String := do
  let bytes ← IO.getRandomBytes 32
  return String.ofList (bytes.toList.flatMap fun byte =>
    let value := byte.toNat
    [(value / 16).digitChar, (value % 16).digitChar])

/-- A retained handle with a fresh observation of the exact durable closure
binding while its indirect root is registered. -/
public structure Retained where
  private mk ::
  /-- Stable identity of this retention operation. -/
  handle : Handle
  /-- The closure originally recorded for this handle. -/
  original : Table
  /-- The current verified observation in this registry's store. -/
  observation : PublicationEvidence.Receipt
  /-- The observed closure matches the durable one at every address. -/
  exactMetadata : sameMetadata original observation.table = true

/-- Recovery distinguishes an unpublished preparation and a released handle
from a verified live root. Verification or storage errors are IO failures. -/
public inductive Observation where
  /-- No immutable binding exists for this key. -/
  | missing
  /-- The binding exists and the matching root is not registered. -/
  | pending
  /-- The release tombstone rules out a later pin under this key. -/
  | released
  /-- The exact recorded closure is verified at the current observation. -/
  | retained (receipt : Retained)

private structure Row where
  path : String
  narHash : String
  narSize : Nat
  references : Array String
  deriving FromJson, ToJson, DecidableEq

private def rows (table : Table) : Array Row :=
  table.toArray.map fun (path, metadata) =>
    ⟨path, metadata.narHash, metadata.narSize, metadata.references⟩

private structure Binding where
  key : String
  destination : String
  directory : String
  selector : String
  storeDir : String
  identity : String
  rootPaths : Array String
  entries : Array Row
  /-- Optional opaque evidence, fixed with the closure under the same lock.
  Existing bindings have no such field. -/
  attachment? : Option String
  /-- Only the family operation records an ordered list of source handles. -/
  family? : Option (Array String)
  deriving FromJson, ToJson, DecidableEq

private def Binding.handle (binding : Binding) : Handle :=
  ⟨binding.key, binding.destination, binding.directory, binding.identity⟩

private def Binding.table (binding : Binding) : Table :=
  binding.entries.foldl (fun table row =>
    table.insert row.path ⟨row.narHash, row.narSize, row.references⟩) {}

private def Binding.roots (binding : Binding) : IO (Array Artifact) :=
  binding.rootPaths.mapM fun path =>
    match PublicationEvidence.resolve binding.table path with
    | some root => pure root
    | none => throw (IO.userError "retention binding has an unknown root")

/-- A capability to prepare or observe retention in a configured local store. -/
public structure Registry where
  private mk ::
  /-- Absolute path of the Nix command. -/
  nix : System.FilePath
  /-- The exact colocated store selector and Nix store command. -/
  client : Nix.Client
  /-- A persistent, operator-controlled directory visible to Nix. -/
  directory : System.FilePath
  /-- Logical destination served by this registry. -/
  destination : String
  /-- The namespace used in store path observations. -/
  storeDir : System.FilePath

/-- Separate capability for ending a retention operation. Provision this only
to callers responsible for that operation's lifetime. -/
public structure ReleaseAuthority where
  private mk ::
  private registry : Registry

/-- Provision the preparation and release capabilities for one colocated
local Nix store. The caller protects the directory and provisions stable
names, commands and selector throughout recovery. The directory belongs
outside Nix's recursively scanned roots, since Nix itself registers each
indirect root. -/
public def openLocal (nix : System.FilePath) (client : Nix.Client)
    (directory : System.FilePath) (destination : String) (storeDir : System.FilePath) :
    IO (Registry × ReleaseAuthority) := do
  unless nix.isAbsolute && client.executable.isAbsolute && directory.isAbsolute &&
      storeDir.isAbsolute && !destination.isEmpty &&
      (client.store == "local" || client.store.startsWith "local?") do
    throw (IO.userError "local retention requires an explicit colocated Nix store and absolute paths")
  IO.FS.createDirAll directory
  let directory ← IO.FS.realPath directory
  unless directory.toString.toList.all (fun c => c != '\n' && c != '\r' && c != '\x00') do
    throw (IO.userError "the retention directory cannot be represented in Nix root observations")
  let registry : Registry := ⟨nix, client, directory, destination, storeDir⟩
  return (registry, ⟨registry⟩)

private def Registry.withLock (registry : Registry) (act : IO α) : IO α :=
  IO.FS.withFile (registry.directory / ".lock") .append fun handle => do
    handle.lock
    try act
    finally handle.unlock

public def requireKey (key : String) : IO Unit := do
  unless validKey key do throw (IO.userError "invalid retention key")

private def Registry.checkHandle (registry : Registry) (handle : Handle) : IO Unit := do
  requireKey handle.key
  unless handle.destination == registry.destination && handle.directory == registry.directory.toString do
    throw (IO.userError "retention reference belongs to a different registry")

private def Registry.bindingPath (registry : Registry) (key : String) : System.FilePath :=
  registry.directory / (key ++ ".json")

private def Registry.tombstone (registry : Registry) (key : String) : System.FilePath :=
  registry.directory / (key ++ ".released")

private def Registry.link (registry : Registry) (key : String) (index : Nat) : System.FilePath :=
  registry.directory / (s!"{key}.root-{index}")

public def absentOr (act : IO α) : IO (Option α) := do
  try return some (← act)
  catch error =>
    match error with
    | .noFileOrDirectory .. => return none
    | _ => throw error

private def createReservation (path : System.FilePath) : IO Bool := do
  try
    IO.FS.createDir path
    return true
  catch error =>
    match error with
    | .alreadyExists .. => return false
    | _ => throw error

/-- Nix can replace another GC root symlink at this name. It refuses an
existing directory. Reserve the name even when a child of a crashed caller
may still be installing an indirect root. -/
private partial def retireLink (path : System.FilePath) : IO Unit := do
  if let some metadata ← absentOr path.symlinkMetadata then
    match metadata.type with
    | .dir => return ()
    | .symlink => IO.FS.removeFile path
    | _ => throw (IO.userError "unexpected file at the managed GC root")
  unless ← createReservation path do retireLink path

-- Ordinary records, including legacy bindings, omit the family field.
-- An explicit null must never downgrade a family to an ordinary binding.
private def Binding.validFamily (binding : Binding) (fields : Hydra.Config.JsonObj) : Bool :=
  match fields.contains "family", binding.family? with
  | false, none => true
  | true, some refs => !refs.isEmpty && refs.size == binding.rootPaths.size &&
      refs.all fun ref => (Handle.decodeReference ref.toUTF8).toOption.isSome
  | _, _ => false

private def readBinding (registry : Registry) (key : String) : IO (Option Binding) := do
  let some raw ← absentOr (IO.FS.readFile (registry.bindingPath key)) | return none
  let json ← IO.ofExcept (Json.parse raw)
  let (fields, binding) ← IO.ofExcept <| Hydra.Config.decodeObj json fun obj =>
    (fun _ b => (obj, b)) <$>
      (match obj.get? "attachment" with
        | none => .ok ()
        | some value => (fun _ => ()) <$> Hydra.Config.Validate.ofExcept value.getStr?) <*>
      Hydra.Config.Validate.ofExcept (fromJson? (α := Binding) json)
  unless binding.key == key && binding.destination == registry.destination &&
      binding.selector == registry.client.store && binding.directory == registry.directory.toString &&
      binding.storeDir == registry.storeDir.toString && validIdentity binding.identity &&
      rows binding.table == binding.entries && binding.validFamily fields do
    throw (IO.userError "retention binding conflicts with the configured registry")
  return some binding

private def readForHandle (registry : Registry) (handle : Handle) : IO (Option Binding) := do
  return (← readBinding registry handle.key).filter fun binding => binding.handle == handle

public def writeRecord (path : System.FilePath) (contents : String) : IO Unit := do
  let staging := System.FilePath.mk (path.toString ++ ".new")
  IO.FS.writeFile staging contents
  IO.FS.rename staging path

private def released (registry : Registry) (key : String) : IO Bool := do
  return (← absentOr (registry.tombstone key).symlinkMetadata).isSome

private def invoke (command : IO.Process.SpawnArgs) : IO String := do
  let result ← IO.Process.output command
  unless result.exitCode == 0 do
    throw (IO.userError s!"Nix indirect GC root operation failed: {result.stderr}")
  return result.stdout

/-- The bare store path selects the derivation object itself. Passing a
derivation to nix-store --realise would request its outputs before Start.
The caller supplies a path validated by the receiving capture. -/
public def Registry.rootCommand (registry : Registry) (link : System.FilePath)
    (path : String) : IO.Process.SpawnArgs :=
  let options := #["--store", registry.client.store, "--option", "substitute", "false",
    "--option", "max-jobs", "0", "--option", "builders", ""]
  if path.endsWith ".drv" then
    { cmd := registry.nix.toString
      args := options ++ #["--extra-experimental-features", "nix-command", "build",
        "--out-link", link.toString, "--", path] }
  else
    { cmd := registry.client.executable.toString
      args := options ++ #["--realise", "--add-root", link.toString, "--indirect", "--", path] }

private def registered (registry : Registry) (link : System.FilePath) (root : Artifact) : IO Bool := do
  let some metadata ← absentOr link.symlinkMetadata | return false
  let .symlink := metadata.type | throw (IO.userError "unexpected file at the managed GC root")
  let report ← invoke {
    cmd := registry.client.executable.toString
    args := #["--store", registry.client.store, "--query", "--roots", "--", root.path] }
  return (report.splitOn "\n").contains s!"{link} -> {root.path}"

private def capture (registry : Registry) (binding : Binding) (observation : String) :
    IO PublicationEvidence.Receipt :=
  do
    let scope : Scope := ⟨registry.destination, observation, registry.storeDir⟩
    PublicationEvidence.capture registry.nix registry.client scope (← binding.roots) (some binding.table)

private def receipt (handle : Handle) (binding : Binding) (observed : PublicationEvidence.Receipt) :
    IO Retained :=
  if checked : sameMetadata binding.table observed.table = true then
    pure ⟨handle, binding.table, observed, checked⟩
  else throw (IO.userError "verified closure conflicts with the retention binding")

private def rootsRegistered (registry : Registry) (binding : Binding) : IO Bool := do
  let roots ← binding.roots
  unless !roots.isEmpty do throw (IO.userError "retention binding has no roots")
  for (root, index) in roots.zipIdx do
    unless ← registered registry (registry.link binding.key index) root do return false
  return true

/-- Hand off another source of protection only while this registry still
holds the exact verified binding. Serialize the check and the handoff with
release. The action must not reenter this registry, and must tolerate an
interruption or a retry after a lost reply. -/
public def Registry.withRetained (registry : Registry) (key : String) (retained : Retained)
    (handoff : IO Unit) : IO Unit := do
  registry.checkHandle retained.handle
  unless retained.handle.key == key do throw (IO.userError "retention operation changed")
  registry.withLock do
    let some binding ← readForHandle registry retained.handle
      | throw (IO.userError "missing exact retention binding")
    if ← released registry key then throw (IO.userError "retention key has been released")
    unless (← binding.roots) == retained.observation.roots &&
        sameMetadata binding.table retained.original && (← rootsRegistered registry binding) do
      throw (IO.userError "retention is no longer active for this closure")
    handoff

-- Every admission and retirement test takes the registry lock first.
-- Keep this inode for the lifetime of the protected directory.
private def Registry.usePath (registry : Registry) (key : String) : System.FilePath :=
  registry.directory / (key ++ ".use")

private def beginUse (lock : IO.FS.Handle) : IO Unit := do
  unless ← lock.tryLock false do throw (IO.userError "retention use lock unavailable")

/-- Recheck an exact handle under the registry lock and take shared
protection for just that key before unlocking. Release the shared lock
on both success and failure. The action must finish using the source
before it returns. Detached work and crash recovery need independent
protection. Every releasing process must honor the same use locks. -/
public def Registry.withUse {α : Type} (registry : Registry) (key : String) (retained : Retained)
    (act : IO α) : IO α := do
  requireKey key
  IO.FS.withFile (registry.usePath key) .append fun lock => do
    try
      registry.withRetained key retained (beginUse lock)
      act
    finally lock.unlock

/-- Hold protection across a handoff for this ordered set of roots and
the exact attachment. The extra binding read runs under the existing lock.
It cannot create or repair a root, including on a partial retry. -/
public def Registry.withAttached (registry : Registry) (key : String) (retained : Retained)
    (expected : Array Artifact) (attachment : String) (handoff : IO Unit) : IO Unit := do
  unless retained.observation.roots = expected do throw (IO.userError "retention selection changed")
  registry.withRetained key retained do
    let some binding ← readForHandle registry retained.handle
      | throw (IO.userError "missing retention attachment")
    unless binding.attachment? = some attachment ∧ binding.family? = none do
      throw (IO.userError "retention attachment changed")
    handoff

private def finish (registry : Registry) (handle : Handle) (binding : Binding)
    (before : PublicationEvidence.Receipt) : IO Retained := do
  let roots ← binding.roots
  let mut installed := false
  for (root, index) in roots.zipIdx do
    let link := registry.link handle.key index
    unless ← registered registry link root do
      discard <| invoke (registry.rootCommand link root.path)
      installed := true
  let observed ← if installed then capture registry binding before.scope.observation else pure before
  unless ← rootsRegistered registry binding do
    throw (IO.userError "Nix did not report every required indirect GC root")
  receipt handle binding observed

-- The caller already holds the directory lock.
private def prepareLocked (registry : Registry) (key : String)
    (binding : Binding) (table : Table) (observation : String)
    (keep : Binding → PublicationEvidence.Receipt → IO α) : IO α := do
  let existing ← readBinding registry key
  unless existing.all (fun previous =>
      previous == { binding with identity := previous.identity, entries := previous.entries } &&
        sameObservation previous.table table) do
    throw (IO.userError "retention key conflicts with a different closure")
  if ← released registry key then throw (IO.userError "retention key has been released")
  -- A retry may present the same reference sets in a different order.
  -- Capture against the original record so its receipt stays byte-for-byte stable.
  let before ← capture registry (existing.getD binding) observation
  let durable ← match existing with
    | some previous => pure previous
    | none => do
      let pending := { binding with identity := ← freshIdentity }
      writeRecord (registry.bindingPath key) (toJson pending).compress
      pure pending
  keep durable before

private def prepareBinding (registry : Registry) (key : String)
    (evidence : PublicationEvidence.Receipt) (attachment : Option String)
    (keep : Binding → PublicationEvidence.Receipt → IO α) :
    IO α := do
  requireKey key
  unless evidence.scope.destination == registry.destination &&
      evidence.scope.storeDir == registry.storeDir && evidence.selector == registry.client.store do
    throw (IO.userError "publication evidence is for a different retention destination")
  let binding : Binding := ⟨key, registry.destination, registry.directory.toString,
    registry.client.store, registry.storeDir.toString, "", evidence.roots.map Artifact.path,
    rows evidence.table, attachment, none⟩
  registry.withLock (prepareLocked registry key binding evidence.table evidence.scope.observation keep)

/-- Record the exact immutable binding for a verified closure without
installing roots. A separate authority may register this reference before
allowing any physical pin. -/
public def Registry.reserve (registry : Registry) (key : String)
    (evidence : PublicationEvidence.Receipt) : IO Handle :=
  prepareBinding registry key evidence none fun binding _ => pure binding.handle

/-- Verify the original exact closure before preparing a binding. Then install
its indirect roots and verify it again. After uncertain IO, retry with the
same key, closure and optional evidence. A conflicting binding or tombstone
refuses the pin. -/
public def Registry.ensure (registry : Registry) (key : String) (evidence : PublicationEvidence.Receipt)
    (attachment : Option String := none) : IO Retained :=
  prepareBinding registry key evidence attachment fun binding before =>
    finish registry binding.handle binding before

private abbrev RegistryM := ReaderT Registry IO
private abbrev RegistryOptM := ReaderT Registry (OptionT IO)

private def liftOpt {α : Type} (act : IO (Option α)) : RegistryOptM α :=
  fun _ => OptionT.mk act

private def captureWithVerifyOptionsM (binding : Binding) (observation : String)
    (verifyOptions : Array String) : RegistryM PublicationEvidence.Receipt := do
  let registry ← read
  let scope : Scope := ⟨registry.destination, observation, registry.storeDir⟩
  PublicationEvidence.captureWithVerifyOptions registry.nix registry.client scope
    (← binding.roots) (some binding.table) verifyOptions

private def finishWithVerifyOptionsM (handle : Handle) (binding : Binding)
    (before : PublicationEvidence.Receipt) (verifyOptions : Array String) : RegistryM Retained := do
  let registry ← read
  let roots ← binding.roots
  let mut installed := false
  for (root, index) in roots.zipIdx do
    let link := registry.link handle.key index
    unless ← registered registry link root do
      discard <| invoke (registry.rootCommand link root.path)
      installed := true
  let observed ← if installed then
      captureWithVerifyOptionsM binding before.scope.observation verifyOptions
    else pure before
  unless ← rootsRegistered registry binding do
    throw (IO.userError "Nix did not report every required indirect GC root")
  receipt handle binding observed

private def prepareLockedWithVerifyOptionsM (key : String)
    (binding : Binding) (table : Table) (observation : String) (verifyOptions : Array String)
    (keep : Binding → PublicationEvidence.Receipt → IO α) : RegistryM α := do
  let registry ← read
  let existing ← readBinding registry key
  unless existing.all (fun previous =>
      previous == { binding with identity := previous.identity, entries := previous.entries } &&
        sameObservation previous.table table) do
    throw (IO.userError "retention key conflicts with a different closure")
  if ← released registry key then throw (IO.userError "retention key has been released")
  let before ← captureWithVerifyOptionsM (existing.getD binding) observation verifyOptions
  let durable ← match existing with
    | some previous => pure previous
    | none => do
      let pending := { binding with identity := ← freshIdentity }
      writeRecord (registry.bindingPath key) (toJson pending).compress
      pure pending
  keep durable before

private def prepareBindingWithVerifyOptionsM (key : String)
    (evidence : PublicationEvidence.Receipt) (attachment : Option String) (verifyOptions : Array String)
    (keep : Binding → PublicationEvidence.Receipt → IO α) : RegistryM α := do
  let registry ← read
  requireKey key
  unless evidence.scope.destination == registry.destination &&
      evidence.scope.storeDir == registry.storeDir && evidence.selector == registry.client.store do
    throw (IO.userError "publication evidence is for a different retention destination")
  let binding : Binding := ⟨key, registry.destination, registry.directory.toString,
    registry.client.store, registry.storeDir.toString, "", evidence.roots.map Artifact.path,
    rows evidence.table, attachment, none⟩
  registry.withLock
    ((prepareLockedWithVerifyOptionsM key binding evidence.table evidence.scope.observation verifyOptions keep).run registry)

/-- Like `Registry.ensure`, passing explicit `nix store verify` trust options
to the pre-pin and post-pin local closure captures. -/
public def Registry.ensureWithVerifyOptions (registry : Registry) (key : String)
    (evidence : PublicationEvidence.Receipt) (verifyOptions : Array String)
    (attachment : Option String := none) : IO Retained :=
  (prepareBindingWithVerifyOptionsM key evidence attachment verifyOptions fun binding before =>
    (finishWithVerifyOptionsM binding.handle binding before verifyOptions).run registry).run registry

private def tryReadSingleAttachmentM (key : String) : RegistryOptM (String × Artifact) := do
  let registry ← read
  let binding ← liftOpt (readBinding registry key)
  let some attachment := binding.attachment? | failure
  unless binding.family?.isNone do
    liftM (m := IO) (throw (IO.userError "unexpected retention family"))
  let #[root] ← liftM (m := IO) binding.roots
    | liftM (m := IO) (throw (IO.userError "expected a single retained root"))
  return (attachment, root)

/-- Read one immutable attachment, including after release. This is a
snapshot only. Recheck the attachment under the release lock before use. -/
public def Registry.tryReadSingleAttachment (registry : Registry) (key : String) :
    IO (Option (String × Artifact)) := do
  requireKey key
  IO.FS.withFile (registry.directory / ".lock") .append fun lock => do
    unless ← lock.tryLock true do throw (IO.userError "retention registry busy")
    try ((tryReadSingleAttachmentM key).run registry).run
    finally lock.unlock

/-- Recover a previously prepared reference, including a released one.
Absence means only that no binding is recorded under the key. -/
public def Registry.lookupReference (registry : Registry) (key : String) : IO (Option ByteArray) := do
  requireKey key
  registry.withLock do
    return (← readBinding registry key).map fun binding => binding.handle.reference

/-- Compare a committed reference to the canonical bytes and original
roots in this registry, including the receiving selector and store namespace.
No live root is required or installed. A released binding remains history. -/
public def Registry.matchesReferenceWithClosure (registry : Registry) (key : String) (reference : ByteArray)
    (roots : Array Artifact) (expectedSha256 : Option String) : IO Bool := do
  requireKey key
  registry.withLock do
    let some binding ← readBinding registry key | return false
    return binding.handle.reference == reference && (← binding.roots) == roots &&
      expectedSha256.all (· == closureSha256 binding.table)

/-- Match the reference and roots without a separately attested closure. -/
public def Registry.matchesReference (registry : Registry) (key : String) (reference : ByteArray)
    (roots : Array Artifact) : IO Bool :=
  registry.matchesReferenceWithClosure key reference roots none

/-- Observe an existing root and verify its exact closure. Never creates a
root or infers a live guarantee from a historical binding alone. -/
public def Registry.observe (registry : Registry) (handle : Handle) (observation : String) :
    IO Observation := do
  registry.checkHandle handle
  registry.withLock do
    let some binding ← readForHandle registry handle | return .missing
    if ← released registry handle.key then return .released
    unless ← rootsRegistered registry binding do return .pending
    return .retained (← receipt handle binding (← capture registry binding observation))

private def selectedBindingM (handle : Handle) :
    RegistryOptM (Artifact × Option String × Table) := do
  let registry ← read
  liftM (m := IO) (registry.checkHandle handle)
  let binding ← liftOpt (readForHandle registry handle)
  guard (!(← liftM (m := IO) (released registry handle.key)))
  let #[root] ← liftM (m := IO) binding.roots | failure
  let table := binding.table
  guard (checkClosure table #[root] && (← liftM (m := IO) (rootsRegistered registry binding)))
  return (root, binding.attachment?, table)

-- Called inside the same registry lock as the receiving capture.
private def selectedBindings (handles : Array (Registry × Handle)) :
    IO (Option (Array Artifact × Array (Option String) × Table)) := (do
  let mut roots := #[]
  let mut attachments := #[]
  let mut expected : Table := {}
  for (registry, handle) in handles do
    let (root, attachment?, table) ← OptionT.mk ((selectedBindingM handle).run registry).run
    for (address, metadata) in table do
      match expected[address]? with
      | some previous => guard (previous.normalized == metadata.normalized)
      | none => expected := expected.insert address metadata
    roots := roots.push root
    attachments := attachments.push attachment?
  return (roots, attachments, expected) : OptionT IO _).run

/-- An independently retained output and the exact receiving authority
for that handle. The caller supplies the requested order and membership. -/
public structure FamilyMember where
  /-- The original destination, which may differ for each output. -/
  registry : Registry
  /-- The canonical local receiving handle. -/
  handle : Handle
  /-- The selected artifact including its NAR identity. -/
  root : Artifact

/-- Evidence used by a successful family operation. -/
public inductive FamilySource where
  /-- The selected bindings protected installation or repair. -/
  | members
  /-- The family already had every indirect root registered. -/
  | existing

/-- Require the same lock path, store configuration and executables.
Their physical identity and stability remain deployment obligations. -/
public def FamilyMember.colocated (member : FamilyMember) (registry : Registry) : Bool :=
  member.registry.directory == registry.directory &&
  member.registry.storeDir == registry.storeDir &&
  member.registry.client.store == registry.client.store &&
  member.registry.client.executable == registry.client.executable &&
  member.registry.nix == registry.nix &&
  member.handle.destination == member.registry.destination &&
  member.handle.directory == registry.directory.toString

private def sources (members : Array FamilyMember) :=
  members.map fun m => m.handle.canonical

private def installFamily (registry : Registry) (key : String)
    (members : Array FamilyMember) (tag : String) (attachment : Option String) :
    IO (Option (Retained × FamilySource)) := do
  let some (roots, _, table) ← selectedBindings (members.map fun m => (m.registry, m.handle))
    | return none
  unless roots = members.map (·.root) do return none
  let binding : Binding := ⟨key, registry.destination, registry.directory.toString,
    registry.client.store, registry.storeDir.toString, "", roots.map Artifact.path, rows table,
    attachment, some (sources members)⟩
  let retained ← prepareLocked registry key binding table tag fun durable before =>
    finish registry durable.handle durable before
  return some (retained, .members)

private def familyLocked (registry : Registry) (key : String)
    (members : Array FamilyMember) (tag : String) (attachment : Option String) :
    IO (Option (Retained × FamilySource)) := do
  if ← released registry key then return none
  if let some old ← readBinding registry key then
    unless old.family? == some (sources members) && old.attachment? == attachment do return none
    unless (← old.roots) = members.map (·.root) do return none
    if ← rootsRegistered registry old then
      let current ← capture registry old tag
      return some (← receipt old.handle old current, .existing)
  installFamily registry key members tag attachment

/-- Retain a nonempty selection of colocated singleton bindings under
one independent key. Hold the shared directory lock from inspection
through capture and registration. A lost reply can be retried with
the same ordered handles and optional caller evidence. After a member
retires, only an independently registered and reverified family can
supply a result. -/
public def Registry.retainFamily (registry : Registry) (key : String)
    (members : Array FamilyMember) (tag : String) (attachment : Option String := none) :
    IO (Option (Retained × FamilySource)) := do
  requireKey key
  if members.isEmpty then return none
  unless members.all (·.colocated registry) do return none
  let some (pin, source) ← registry.withLock (familyLocked registry key members tag attachment) | return none
  unless pin.handle.key = key ∧ pin.handle.directory = registry.directory.toString ∧
      pin.handle.destination = registry.destination ∧ pin.observation.roots = members.map (·.root) do
    throw (IO.userError "retained family differs from its requested selection")
  return some (pin, source)

/-- Check ordered singleton bindings and run a synchronous consumer under
the same registry lock as the receiving capture. Equal roots can belong to
different handles. The consumer must finish before returning and must not
reenter the registry or wait for a cooperating releaser. -/
public def Registry.withSelectedObservation (registry : Registry) (handles : Array Handle)
    (observation : String) (act : PublicationEvidence.Receipt → Array (Option String) → IO α) :
    IO (Option α) := do
  if handles.isEmpty then return none
  registry.withLock do
    let some (roots, attachments, expected) ←
        selectedBindings (handles.map fun h => (registry, h)) | return none
    let scope : Scope := ⟨registry.destination, observation, registry.storeDir⟩
    let observed ← PublicationEvidence.capture registry.nix registry.client scope roots (some expected)
    return some (← act observed attachments)

/-- Return one capture of the selected closures and attachments in request
order. Physical protection after returning requires a separate hold. -/
public def Registry.observeSelectedWithAttachments (registry : Registry) (handles : Array Handle)
    (observation : String) : IO (Option (PublicationEvidence.Receipt × Array (Option String))) :=
  registry.withSelectedObservation handles observation fun receipt attachments => pure (receipt, attachments)

/-- Observe the selected closures without interpreting caller evidence. -/
public def Registry.observeSelected (registry : Registry) (handles : Array Handle)
    (observation : String) : IO (Option PublicationEvidence.Receipt) := do
  return (← registry.observeSelectedWithAttachments handles observation).map Prod.fst

/-- Verify a durable reference at a fresh observation. -/
public def Registry.observeReference (registry : Registry) (reference : ByteArray)
    (observation : String) : IO Observation := do
  registry.observe (← IO.ofExcept (Handle.decodeReference reference)) observation

private def observeWithVerifyOptionsM (handle : Handle)
    (observation : String) (verifyOptions : Array String) : RegistryM Observation := do
  let registry ← read
  registry.checkHandle handle
  registry.withLock do
    let some binding ← readForHandle registry handle | return .missing
    if ← released registry handle.key then return .released
    unless ← rootsRegistered registry binding do return .pending
    return .retained (← receipt handle binding
      (← (captureWithVerifyOptionsM binding observation verifyOptions).run registry))

/-- Like `Registry.observe`, passing explicit `nix store verify` trust options. -/
public def Registry.observeWithVerifyOptions (registry : Registry) (handle : Handle)
    (observation : String) (verifyOptions : Array String) : IO Observation :=
  (observeWithVerifyOptionsM handle observation verifyOptions).run registry

/-- Like `Registry.observeReference`, passing explicit `nix store verify` trust options. -/
public def Registry.observeReferenceWithVerifyOptions (registry : Registry) (reference : ByteArray)
    (observation : String) (verifyOptions : Array String) : IO Observation := do
  registry.observeWithVerifyOptions (← IO.ofExcept (Handle.decodeReference reference)) observation verifyOptions

/-- Continue an interrupted preparation from its immutable binding. Only
authorized preparers use this path, since it can install missing roots. -/
public def Registry.resumeReference (registry : Registry) (reference : ByteArray)
    (observation : String) (expectedRoots : Option (Array Artifact) := none) : IO Observation := do
  let handle ← IO.ofExcept (Handle.decodeReference reference)
  registry.checkHandle handle
  registry.withLock do
    let some binding ← readForHandle registry handle | return .missing
    if ← released registry handle.key then return .released
    if binding.family?.isSome then throw (IO.userError "resume a family with its original selection")
    let before ← capture registry binding observation
    unless expectedRoots.all (· == before.roots) do
      throw (IO.userError "the prepared retention roots differ from the expected artifacts")
    return .retained (← finish registry handle binding before)

-- The caller holds the registry lock until retirement finishes. New
-- uses cannot start between this exclusive check and the tombstone.
private def idle (registry : Registry) (key : String) : IO Bool :=
  IO.FS.withFile (registry.usePath key) .append fun lock => do
    unless ← lock.tryLock true do return false
    lock.unlock
    return true

private def retireRoots (registry : Registry) (handle : Handle) (binding : Binding) : IO Bool := do
  unless ← idle registry handle.key do return false
  unless ← released registry handle.key do writeRecord (registry.tombstone handle.key) ""
  for index in [:binding.rootPaths.size] do retireLink (registry.link handle.key index)
  return true

private def retire (registry : Registry) (handle : Handle) (binding : Binding) : IO Bool := do
  unless ← retireRoots registry handle binding do throw (IO.userError "retention key is in use")
  return true

/-- End a known operation and reserve its former root names. The tombstone
prevents API retries from recreating roots. The directory at each retired
name prevents an in-flight Nix subprocess from installing a late symlink.
An active use raises an error without retiring the binding. Return false
only when the reference has no durable binding. -/
public def ReleaseAuthority.release (authority : ReleaseAuthority) (handle : Handle) : IO Bool := do
  let registry := authority.registry
  registry.checkHandle handle
  registry.withLock do
    let some binding ← readForHandle registry handle | return false
    retire registry handle binding

/-- Require the original opaque attachment under the release lock. A
matching handle alone cannot certify which use the caller has finished. -/
public def ReleaseAuthority.releaseAttached (authority : ReleaseAuthority) (handle : Handle)
    (attachment : String) : IO Bool := do
  let registry := authority.registry
  registry.checkHandle handle
  registry.withLock do
    let some binding ← readForHandle registry handle | return false
    unless binding.attachment? == some attachment do return false
    retire registry handle binding

/-- Outcome of opportunistic cleanup in a protected, single-use
namespace. Busy says nothing about the binding. -/
public inductive Cleanup where
  | busy
  | missing
  | mismatch
  | released
  deriving DecidableEq

/-- An authority that owns the lifetime of an immutable key can retry
cleanup by key and attachment. Check both under the same exclusive lock.
Never queue behind a blocked preparation or handoff. -/
public def ReleaseAuthority.tryReleaseAttached (authority : ReleaseAuthority) (key attachment : String) :
    IO Cleanup := do
  requireKey key
  let registry := authority.registry
  IO.FS.withFile (registry.directory / ".lock") .append fun lock => do
    unless ← lock.tryLock true do return .busy
    let retire : IO Cleanup := do
      let some binding ← readBinding registry key | return .missing
      unless binding.attachment? == some attachment do return .mismatch
      unless ← retireRoots registry binding.handle binding do return .busy
      return .released
    try retire finally lock.unlock

end Hydra.Store.Retention
