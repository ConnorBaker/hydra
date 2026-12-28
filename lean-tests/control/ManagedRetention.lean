import HydraCompletionSQLite.ManagedRetention
import HydraDeliveryNix.ManagedPublication
import HydraTestSupport.Assertions

open Hydra.Completion
open Hydra.Completion.ManagedRetention
open Hydra.Controller.ManagedPublication
open Hydra.TestSupport (requireProp)

private abbrev require := @requireProp

private def key : Key := ⟨4, 3⟩
private def old : ByteArray := "old".toUTF8
private def current : ByteArray := "current".toUTF8
private def holder : HoldId := ⟨2, 5⟩

private def race (first competing : Authority UInt64 UInt64 String ByteArray) (index : Nat) : IO Unit := do
  let key : Key := ⟨5, index.toUInt64⟩
  let reference := s!"race-{index}".toUTF8
  first.completion.reserve key
  require ((← first.completion.grant key 1 ⟨8, none, "race"⟩) = .recorded (.granted 0))
    "could not grant racing dispatch"
  let some dispatch ← first.completion.dispatch key | throw (IO.userError "missing racing dispatch")
  require ((← first.stage ⟨key, dispatch⟩ reference) = .staged ∧ (← first.confirm reference) ∧
    (← first.completion.resolve key 8 0 (.succeeded reference)) = .committed)
    "could not commit racing reference"
  let acquired ← IO.asTask (first.acquire reference holder) (prio := .dedicated)
  let retired ← IO.asTask (competing.retire reference) (prio := .dedicated)
  let hold ← IO.ofExcept (← IO.wait acquired)
  let fence ← IO.ofExcept (← IO.wait retired)
  require ((hold = .held ∧ fence = .consumersActive) ∨
    (hold = .unavailable ∧ fence = .ready ⟨key, 1⟩))
    "racing acquire and retirement did not choose a legal order"

-- Two independent uses of one accepted reference. The second caller either
-- has its own name or incorrectly reuses the first caller's exact name.
private def sharedUses (sqlite database : System.FilePath) (reuse : Bool) : IO Unit := do
  let authority ← SQLiteManagedRetention.openStore sqlite database
  let key : Key := ⟨6, if reuse then 1 else 0⟩
  let ref := s!"shared-{key.generation}".toUTF8
  let first : HoldId := ⟨1, 5⟩
  let second : HoldId := if reuse then first else ⟨2, 5⟩
  authority.completion.reserve key
  require ((← authority.completion.grant key 1 ⟨8, none, "shared"⟩) = .recorded (.granted 0))
    "could not grant shared dispatch"
  let some dispatch ← authority.completion.dispatch key | throw (IO.userError "missing shared dispatch")
  require ((← authority.stage ⟨key, dispatch⟩ ref) = .staged ∧ (← authority.confirm ref) ∧
    (← authority.completion.resolve key 8 0 (.succeeded ref)) = .committed)
    "could not commit shared reference"
  require ((← authority.acquire ref first) = .held ∧ (← authority.acquire ref second) = .held)
    "both callers must observe a hold"
  require ((← authority.retire ref) = .consumersActive)
    "retirement did not fence new users before drain"
  require (← authority.endUse ref first) "could not end first use"
  let recovered ← SQLiteManagedRetention.openStore sqlite database
  require (← recovered.endUse ref first) "could not replay the first end after restart"
  if reuse then
    -- Only the first caller stopped. No physical release is attempted.
    require ((← recovered.acquire ref second) = .ended ∧
      (← recovered.retire ref) = .ready ⟨key, 1⟩)
      "a reused hold name failed to exhibit premature readiness"
  else
    require ((← recovered.acquire ref second) = .held ∧
      (← recovered.retire ref) = .consumersActive)
      "ending the first use also drained a distinct consumer"
    require ((← recovered.endUse ref second) ∧
      (← recovered.retire ref) = .ready ⟨key, 1⟩)
      "the final independent use did not drain the reference"

-- The same owner and reference can occur in two independent histories.
-- Retain the identity of each roster member separately from its path.
private def rosterRecovery (sqlite database : System.FilePath) : IO Unit := do
  let left := database.addExtension "left"
  let right := database.addExtension "right"
  let moved := database.addExtension "moved"
  let owner : Owner UInt64 := ⟨key, 1⟩
  let prepare (path : System.FilePath) := do
    let (identity, db) ← SQLiteManagedRetention.openPinned sqlite path
    db.completion.reserve key
    require ((← db.completion.grant key 1 ⟨8, none, "shared"⟩) = .recorded (.granted 0))
      "missing roster grant"
    let some dispatch ← db.completion.dispatch key | throw (IO.userError "missing roster dispatch")
    require ((← db.stage ⟨key, dispatch⟩ current) = .staged ∧ (← db.confirm current))
      "missing roster confirmation"
    return (identity, db, dispatch)
  let (first, active, dispatch) ← prepare left
  let (second, other, _) ← prepare right
  require (first ≠ second) "independent histories shared an identity"
  let reopen := SQLiteManagedRetention.reopenStore sqlite
  let refused (label : String) (action : IO Unit) := do
    let .error _ ← EIO.toBaseIO action | throw (IO.userError s!"unexpected success for {label}")
  refused "unknown path" (discard (reopen moved first))
  require (!(← moved.pathExists)) "reopening provisioned a missing history"
  refused "other history" (discard (reopen right first))
  require ((← active.completion.resolve key 8 0 (.succeeded current)) = .committed ∧
    (← active.acquire current holder) = .held) "missing active use"
  let released ← IO.mkRef false
  let backend : Releaser UInt64 ByteArray := ⟨fun who ref => do
    require (who = owner ∧ ref = current) "release changed the binding"
    unless ← released.get do
      released.set true
      throw (IO.userError "release reply lost")⟩
  let capture := fun ids => SQLiteManagedRetention.ReleasePlan.capture ids owner current
  require ((capture []).isNone ∧ (capture [first, second, first]).isNone ∧
    (capture [⟨"A" ++ String.ofList (List.replicate 63 '0')⟩]).isNone)
    "accepted empty, duplicate or noncanonical membership"
  let some plan := capture [second, first] | throw (IO.userError "missing release plan")
  let attempt := fun a b => plan.reclaim sqlite (fun id =>
    if id = second then some a else if id = first then b else none) backend
  let saved ← reopen left first
  require ((← attempt right (some left)) = .completionPending) "pending completion allowed release"
  require ((← other.completion.resolve key 8 0 (.succeeded current)) = .committed)
    "pending history could not complete"
  -- Move the held history and put the drained history at its old path.
  IO.FS.rename left moved
  IO.FS.rename right left
  let drained ← reopen left second
  refused "reserve" (active.completion.reserve ⟨8, 9⟩)
  refused "grant" (discard (saved.completion.grant key 1 ⟨8, none, "shared"⟩))
  refused "dispatch" (discard (saved.completion.dispatch key))
  refused "resolve" (discard (saved.completion.resolve key 8 0 (.succeeded current)))
  refused "read" (discard (saved.completion.read key))
  refused "stage" (discard (saved.stage ⟨key, dispatch⟩ current))
  refused "confirm" (discard (saved.confirm current))
  refused "acquire" (discard (saved.acquire current holder))
  refused "end use" (discard (saved.endUse current holder))
  refused "retire" (discard (saved.retire current))
  refused "missing final route" (discard (attempt left none))
  refused "wrong final history" (discard (attempt left (some left)))
  require ((← drained.acquire current holder) = .held ∧ (← drained.endUse current holder))
    "failed roster recovery closed the first history"
  let .unknown ← drained.completion.read ⟨8, 9⟩ | throw (IO.userError "wrong history reserved work")
  let held ← reopen moved first
  require ((← attempt left (some moved)) = .consumersActive ∧ !(← released.get))
    "a live hold allowed release"
  require (← held.endUse current holder) "could not end the held use"
  let .error (.userError "release reply lost") ← EIO.toBaseIO (attempt left (some moved))
    | throw (IO.userError "expected lost release reply")
  let recovered ← reopen moved first
  let peer ← reopen left second
  require ((← attempt left (some moved)) = .ready owner ∧ (← recovered.acquire current holder) = .ended)
    "release retry changed the owner or forgot the ended use"
  for db in [peer, recovered] do
    require ((← db.acquire current ⟨9, 1⟩) = .unavailable) "retry reopened a closed reference"
    let .terminal (.succeeded ref) ← db.completion.read key | throw (IO.userError "lost decision")
    require (ref = current) "retry changed the success reference"
  -- Once enrolled, loss of the identity row must stop both recovery and enrollment.
  discard <| IO.Process.run {
    cmd := sqlite.toString
    args := #["-batch", "-bail", "-init", "/dev/null", "--", left.toString,
      "DELETE FROM hydra_retained_lineage;"]
  }
  refused "missing identity" (discard (reopen left second))
  refused "replace lost identity" (discard (SQLiteManagedRetention.openPinned sqlite left))

private def sql (sqlite database : System.FilePath) : IO Unit := do
  let first ← SQLiteManagedRetention.openStore sqlite database
  let competing ← SQLiteManagedRetention.openStore sqlite database
  first.completion.reserve key
  require ((← first.completion.grant key 1 ⟨8, none, "initial"⟩) = .recorded (.granted 0))
    "could not grant initial dispatch"
  let some initial ← first.completion.dispatch key |
    throw (IO.userError "missing initial dispatch")
  require ((← first.completion.resolve key 8 0 (.succeeded old)) = .conflict)
    "an unstaged reference committed"
  let exact : Hydra.Agent.Control.DispatchHandle := ⟨key, initial⟩
  for wrong in [{exact with request := 5}, {exact with generation := 4}, {exact with operation := 2},
      {exact with claimant := 9}, {exact with assignment := 1}, {exact with descriptor := "different"}] do
    require ((← first.stage wrong old) = .conflict) "a mismatched dispatch staged a reference"
  require ((← first.stage exact old) = .staged) "the exact dispatch could not stage"
  require ((← first.completion.resolve key 8 0 (.succeeded old)) = .conflict)
    "a staged manifest committed without confirmed retention"
  let untouched : Releaser UInt64 ByteArray := ⟨fun _ _ => throw (IO.userError "early physical release")⟩
  require ((← reclaim competing untouched old) = .completionPending)
    "retirement fenced a reference still eligible for completion"
  require ((← competing.completion.grant key 2 ⟨9, some 0, "replacement"⟩) = .recorded (.granted 1))
    "could not supersede the dispatch"
  require ((← competing.retire old) = .ready ⟨key, 1⟩)
    "a superseded reference did not become reclaimable"
  require (!(← first.confirm old)) "a delayed confirmation resurrected a retired reference"
  require ((← first.completion.resolve key 8 0 (.succeeded old)) = .stale)
    "the delayed old completion committed after fencing"
  require ((← competing.completion.resolve key 9 1 (.succeeded old)) = .conflict)
    "the replacement inherited the closed old reference"
  let some replacement ← competing.completion.dispatch key |
    throw (IO.userError "missing replacement dispatch")
  require ((← first.stage ⟨key, replacement⟩ old) = .conflict)
    "the old reference rebound to the replacement dispatch"
  require ((← first.stage ⟨key, replacement⟩ current) = .staged)
    "the replacement could not stage its reference"
  require ((← first.confirm current)) "the open reference could not record confirmed retention"
  require ((← competing.acquire current holder) = .unavailable) "an unsettled reference admitted a user"
  -- A missing prerequisite is a conflict. Suppressing an eligible write is an error.
  let admin := fun (statement : String) => discard <| IO.Process.run {
    cmd := sqlite.toString, args := #["-batch", "-bail", "-init", "/dev/null", "--", database.toString, statement] }
  admin "CREATE TRIGGER suppress_eligible BEFORE UPDATE OF state ON hydra_retained_requests
         BEGIN SELECT RAISE(IGNORE); END;"
  let .error _ ← (competing.completion.resolve key 9 1 (.succeeded current)).toBaseIO
    | throw (IO.userError "a suppressed eligible success returned a receipt")
  admin "DROP TRIGGER suppress_eligible;"
  require ((← first.completion.read key) = .pending) "suppression changed the request"
  require ((← competing.completion.resolve key 9 1 (.succeeded current)) = .committed)
    "the fresh reference did not commit"
  require ((← first.endUse current ⟨2, 4⟩)) "ending an uncertain use lost its known reference"
  require ((← competing.acquire current ⟨2, 4⟩) = .ended)
    "the ended use could reappear via delayed acquisition"
  require ((← first.acquire current holder) = .held) "accepted reference did not admit an exact use"
  require ((← reclaim competing untouched current) = .consumersActive)
    "reclamation ran with an active use"
  let recovered ← SQLiteManagedRetention.openStore sqlite database
  require ((← recovered.acquire current holder) = .held) "the durable hold did not survive reopen"
  require ((← recovered.acquire current ⟨2, 6⟩) = .unavailable)
    "a new hold could enter after retirement"
  require ((← first.endUse current holder)) "could not end the active use"
  let released ← IO.mkRef 0
  let backend : Releaser UInt64 ByteArray := ⟨fun owner reference => do
    require (owner = ⟨key, 2⟩ ∧ reference = current) "physical adaptor received an inexact permit"
    released.modify (· + 1)⟩
  require ((← reclaim recovered backend current) = .ready ⟨key, 2⟩ ∧ (← released.get) = 1)
    "retirement did not authorize the exact drained effect"
  require ((← recovered.completion.resolve key 9 1 (.succeeded current)) = .alreadyCommitted ∧
    (← recovered.completion.read key) = .terminal (.succeeded current))
    "reclamation erased historical completion or its exact replay"
  for index in [:8] do race first competing index
  sharedUses sqlite database false
  sharedUses sqlite database true
  rosterRecovery sqlite database

private def live (sqlite nix nixStore directory : System.FilePath) : IO Unit := do
  let directory ← IO.FS.realPath directory
  require (directory.toString.toList.all fun c => c.isAlphanum || "/_.-".contains c)
    "expected a simple absolute private store directory"
  let selector := s!"local?root={directory / "store"}"
  let client : Hydra.Store.Nix.Client := ⟨nixStore, selector⟩
  let scope : Hydra.Store.PublicationEvidence.Scope := ⟨"managed-publication", "fixture", "/nix/store"⟩
  let invoke := fun args => IO.Process.run {
    cmd := nix.toString
    args := #["--extra-experimental-features", "nix-command", "--store", selector] ++ args
  }
  let gc := IO.Process.run { cmd := nixStore.toString, args := #["--store", selector, "--gc"] }
  let expression := "builtins.toFile \"managed-fixture\" \"guarded output\""
  let path ← invoke #["eval", "--raw", "--expr", expression]
  let metadata ← invoke #["path-info", "--json", "--json-format", "2", "--", path]
  let table ← IO.ofExcept (Hydra.Store.PublicationEvidence.readMetadata scope.storeDir metadata)
  let some root := Hydra.Store.PublicationEvidence.resolve table path |
    throw (IO.userError "private store omitted the selected path")
  let publication ← Hydra.Store.PublicationEvidence.capture nix client scope #[root] (some table)
  let (registry, release) ← Hydra.Store.Retention.openLocal nix client (directory / "pins")
    scope.destination scope.storeDir
  let authority ← SQLiteManagedRetention.openStore sqlite (directory / "state.sqlite")
  authority.completion.reserve key
  require ((← authority.completion.grant key 1 ⟨8, none, "fixture"⟩) = .recorded (.granted 0))
    "private store fixture grant failed"
  let preparation := nixPreparation registry 10 (pure "verify")
  let backend := nixReleaser release 10
  let some dispatch ← authority.completion.dispatch key | throw (IO.userError "missing dispatch")
  let foreign ← registry.reserve (Hydra.Controller.RetainedPublication.nixKey 11 key 1) publication
  let .error _ ← (preparation.retain ⟨key, dispatch⟩ foreign.reference).toBaseIO |
    throw (IO.userError "retained another namespace's preparation")
  let .pending ← registry.observe foreign "unstaged" |
    throw (IO.userError "foreign preparation changed before staging")
  let lost := { authority with stage := fun handle reference => do
    require ((← authority.stage handle reference) = .staged) "private store preparation did not stage"
    throw (IO.userError "stage reply lost") }
  let attempted ← run lost preparation key (fun _ => pure (some publication))
  let .workFailed _ (.userError "stage reply lost") := attempted.result |
    throw (IO.userError "unexpected result after uncertain staging")
  let some reference ← registry.lookupReference (Hydra.Controller.RetainedPublication.nixKey 10 key 1) |
    throw (IO.userError "uncertain staging lost the exact reference")
  let .pending ← registry.observeReference reference "before-stage-replay" |
    throw (IO.userError "uncertain stage installed a root before confirmation")
  require ((← reclaim authority backend reference) = .completionPending)
    "retirement abandoned the outstanding completion"
  let completed ← run authority preparation key (fun _ => throw (IO.userError "publication repeated"))
  let .resolutionAttempted _ exact (.ok .committed) := completed.result |
    throw (IO.userError "exact staged reference did not resolve")
  require (exact = reference) "recovery switched the staged reference"
  require ((← authority.acquire reference holder) = .held) "consumer could not hold its publication"
  require ((← reclaim authority backend reference) = .consumersActive)
    "physical release ran during a durable consumer hold"
  -- Even an active binding cannot be borrowed by another owner.
  let other := nixPreparation (Claimant := UInt64) (Descriptor := String) registry 11 (pure "other")
  let .error _ ← (other.observe ⟨key, dispatch⟩ reference).toBaseIO |
    throw (IO.userError "observed another namespace's reference")
  let .error _ ← (preparation.observe ⟨key, {dispatch with operation := 2}⟩ reference).toBaseIO |
    throw (IO.userError "observed another operation's reference")
  let .error _ ← (preparation.retain ⟨{key with generation := 4}, dispatch⟩ reference).toBaseIO |
    throw (IO.userError "retained another generation's reference")
  -- Both encodings decode to the same handle. The hold covers only the original bytes.
  let variant := reference ++ " ".toUTF8
  let original ← IO.ofExcept (Hydra.Store.Retention.Handle.decodeReference reference)
  let decoded ← IO.ofExcept (Hydra.Store.Retention.Handle.decodeReference variant)
  require (variant ≠ reference ∧ decoded = original) "expected a noncanonical reference"
  let .error _ ← (backend.release ⟨key, 1⟩ variant).toBaseIO |
    throw (IO.userError "released a noncanonical reference")
  let badOwner ← (backend.release ⟨key, 2⟩ reference).toBaseIO
  let .error _ := badOwner | throw (IO.userError "physical release accepted a mismatched owner")
  let _ ← gc
  let .retained _ ← registry.observeReference reference "after-held-gc" |
    throw (IO.userError "private GC collected the held publication")
  let independent ← registry.ensure "independent-fixture-root" publication
  require ((← authority.endUse reference holder)) "could not end the consumer's exact hold"
  -- After retirement permits release, another dispatch acquires a hold
  -- on a different output whose indirect dependency is the first output.
  let later : Key := ⟨5, 0⟩
  let consumer : HoldId := ⟨3, 1⟩
  let chain := "let leaf = " ++ expression ++
    "; middle = builtins.toFile \"middle\" leaf; in builtins.toFile \"later\" middle"
  let lostRelease : Releaser UInt64 ByteArray := ⟨fun owner selected => do
    require (selected = reference ∧ owner = ⟨key, 1⟩) "unexpected release owner"
    let top ← invoke #["eval", "--raw", "--expr", chain]
    let (_, dependent) ← Hydra.Store.PublicationEvidence.captureAt nix client scope top
    authority.completion.reserve later
    require ((← authority.completion.grant later 1 ⟨8, none, "later"⟩) = .recorded (.granted 0))
      "could not grant the dependent dispatch"
    let second ← run authority preparation later (fun _ => pure (some dependent))
    let .resolutionAttempted _ otherRef (.ok .committed) := second.result |
      throw (IO.userError "dependent dispatch did not commit")
    -- An exceptional callback does not end its durable hold. Retirement
    -- below must still find the hold before we replay that admission.
    let .error (.userError "consumer interrupted") ←
        (withNixUse authority registry 10 ⟨later, 1⟩ otherRef consumer "first-use" fun current => do
          require (current.handle.reference = otherRef) "consumer saw another reference"
          throw (IO.userError "consumer interrupted")).toBaseIO |
      throw (IO.userError "consumer failure did not propagate")
    require (otherRef ≠ selected) "dependent dispatch reused the released reference"
    backend.release owner selected
    throw (IO.userError "release reply lost")⟩
  let .error (.userError "release reply lost") ← (reclaim authority lostRelease reference).toBaseIO |
    throw (IO.userError "expected uncertain physical release")
  require ((← reclaim authority backend reference) = .ready ⟨key, 1⟩)
    "exact physical release did not recover its uncertain reply"
  let _ ← gc
  let .retained _ ← registry.observe independent.handle "independent-root" |
    throw (IO.userError "managed release removed another reference's independent root")
  require ((← release.release independent.handle)) "the independent test root did not release"
  let _ ← gc
  let .released ← registry.observeReference reference "direct-release" |
    throw (IO.userError "the original root was not retired")
  let .released ← registry.observe independent.handle "duplicate-release" |
    throw (IO.userError "the duplicate direct pin was not retired")
  require ((← authority.acquire reference ⟨4, 1⟩) = .unavailable)
    "the retired dispatch admitted a new hold"
  let .terminal (.succeeded otherRef) ← authority.completion.read later |
    throw (IO.userError "lost the independent completion")
  require ((← reclaim authority backend otherRef) = .consumersActive ∧
    (← authority.acquire otherRef consumer) = .held) "independent hold lost across collection"
  let .retained retained ← registry.observeReference otherRef "indirect-root" |
    throw (IO.userError "held dependency chain did not survive collection")
  let #[top] := retained.observation.roots | throw (IO.userError "expected one dependent output")
  let rows := retained.observation.table
  let some #[middle] := rows[top.path]?.map (·.references) |
    throw (IO.userError "dependent output lost its intermediate reference")
  require (rows.size = 3 ∧ rows[middle]?.map (·.references) = some #[path] ∧
    rows[path]? = table[path]?) "expected the exact two-hop dependency on the original output"
  let paths := #[top.path, middle, path]
  let live ← IO.Process.run {
    cmd := nixStore.toString
    args := #["--store", selector, "--gc", "--print-live"] }
  require (paths.all (live.splitOn "\n").contains) "GC did not report the entire held chain as live"
  let invalid := IO.Process.run {
    cmd := nixStore.toString
    args := #["--store", selector, "--check-validity", "--print-invalid"] ++ paths }
  require ((← invalid).isEmpty) "a held dependency is invalid"
  let entered ← IO.mkRef false
  let .error (.userError "Nix use is not held") ←
      (withNixUse authority registry 10 ⟨later, 1⟩ otherRef ⟨3, 2⟩ "new-use"
        (fun _ => entered.set true)).toBaseIO |
    throw (IO.userError "closed reference admitted a new consumer")
  require (!(← entered.get)) "refused consumer ran"
  withNixUse authority registry 10 ⟨later, 1⟩ otherRef consumer "retry-use" fun current => do
    require (current.handle = retained.handle) "retry switched physical bindings"
    -- Fault injection: a second caller reuses this ID and ends it too
    -- early. The completion fence alone now reports ready.
    require (← authority.endUse otherRef consumer) "could not end the independent hold"
    require ((← authority.retire otherRef) = .ready ⟨later, 1⟩) "hold did not drain"
    let .error (.userError "retention key is in use") ←
        (reclaim authority backend otherRef).toBaseIO |
      throw (IO.userError "physical release bypassed the consumer")
    let _ ← gc
    require ((← invalid).isEmpty) "collection during use lost a transitive dependency"
    entered.set true
  require (← entered.get) "consumer did not run"
  require ((← reclaim authority backend otherRef) = .ready ⟨later, 1⟩)
    "the independent binding did not release"
  let _ ← gc
  let gone := (← invalid).splitOn "\n"
  require (paths.all gone.contains) "private GC did not collect the entire released chain"
  require ((← authority.completion.read key) = .terminal (.succeeded reference) ∧
    (← authority.completion.read later) = .terminal (.succeeded otherRef))
    "physical garbage collection changed historical completion"

  -- Replace the drained registry and ledger between calls. Reuse even the
  -- same owner and output. Only the immutable binding identity changes.
  IO.FS.rename (directory / "pins") (directory / "retired-pins")
  let (replacement, replacementRelease) ← Hydra.Store.Retention.openLocal nix client
    (directory / "pins") scope.destination scope.storeDir
  require ((← invoke #["eval", "--raw", "--expr", expression]) = path) "replacement path changed"
  let same ← Hydra.Store.PublicationEvidence.capture nix client scope #[root] (some table)
  let install := fun (file : String) (ns : UInt64) => do
    let (id, db) ← SQLiteManagedRetention.openPinned sqlite (directory / file)
    db.completion.reserve key
    require ((← db.completion.grant key 1 ⟨8, none, "fixture"⟩) = .recorded (.granted 0))
      "replacement grant failed"
    let installed ← run db (nixPreparation replacement ns (pure "replacement")) key
      (fun _ => pure (some same))
    let .resolutionAttempted _ ref (.ok .committed) := installed.result |
      throw (IO.userError "replacement did not commit")
    require ((← db.acquire ref holder) = .held) "replacement hold failed"
    return (id, db, ref, nixReleaser replacementRelease ns)
  let (_, fresh, next, currentBackend) ← install "replacement.sqlite" 10
  let handle ← IO.ofExcept (Hydra.Store.Retention.Handle.decodeReference next)
  require (handle.key = original.key ∧ handle.directory = original.directory ∧
    handle.destination = original.destination ∧ handle ≠ original) "expected a replacement binding"
  let .error (.userError "Nix use differs from the accepted reference") ←
      (withNixUse fresh replacement 10 ⟨key, 1⟩ reference holder "crossed"
        (fun _ => throw (IO.userError "used another completion"))).toBaseIO |
    throw (IO.userError "consumer accepted the previous binding for the same key")
  require ((← authority.retire reference) = .ready ⟨key, 1⟩) "original retirement lost its owner"
  let .error (.userError "Nix release reference is missing from its authority") ←
      (reclaim authority backend reference).toBaseIO |
    throw (IO.userError "stale release did not reject the replacement identity")
  let _ ← gc
  let .retained _ ← replacement.observeReference next "after-replay" |
    throw (IO.userError "stale release damaged the replacement")

  -- One registry and artifact, two live histories with the same dispatch.
  let (peerId, peer, pin, peerBackend) ← install "peer.sqlite" 11
  require (next ≠ pin) "distinct namespaces shared a binding"
  require ((← reclaim fresh currentBackend next) = .consumersActive) "replacement lost its hold"
  require (← fresh.endUse next holder) "replacement hold did not end"
  let .error (.userError "Nix publication reference does not match its completion owner") ←
      (reclaim fresh peerBackend next).toBaseIO |
    throw (IO.userError "release accepted the wrong namespace")
  let .retained firstPin ← replacement.observeReference next "after-wrong-namespace" |
    throw (IO.userError "wrong namespace retired a live binding")
  let .retained sibling ← replacement.observeReference pin "before-peer-release" |
    throw (IO.userError "missing peer before release")
  let .ok checked := checkOwner 11 ⟨key, 1⟩ pin | throw (IO.userError "wrong peer owner")
  require (sibling.handle = checked.val ∧ firstPin.observation.roots = #[root] ∧
    sibling.observation.roots = #[root]) "expected two bindings of the same output"
  let collected ← IO.mkRef false
  require ((← reclaim fresh currentBackend next) = .ready ⟨key, 1⟩) "replacement release failed"
  replacement.withRetained sibling.handle.key sibling do
    let _ ← gc
    require (!((← invalid).splitOn "\n").contains path) "GC collected the guarded peer output"
    collected.set true
  require (← collected.get) "the peer guard skipped collection"
  let ran ← IO.mkRef false
  let .error (.userError "retention key has been released") ←
      (replacement.withRetained firstPin.handle.key firstPin (ran.set true)).toBaseIO |
    throw (IO.userError "a live peer path masked a released binding")
  require (!(← ran.get)) "released guard ran its callback"
  let .released ← replacement.observeReference next "first-released" |
    throw (IO.userError "first namespace still active")
  let .retained _ ← replacement.observeReference pin "peer-held" |
    throw (IO.userError "peer lost its pin across collection")
  require ((← reclaim peer peerBackend pin) = .consumersActive) "peer lost its hold"
  let preparePending := fun (file : String) (pin : ByteArray) => do
    let (id, pending) ← SQLiteManagedRetention.openPinned sqlite (directory / file)
    pending.completion.reserve key
    require ((← pending.completion.grant key 1 ⟨8, none, "fixture"⟩) = .recorded (.granted 0))
      "pending grant failed"
    let some work ← pending.completion.dispatch key | throw (IO.userError "missing pending dispatch")
    require ((← pending.stage ⟨key, work⟩ pin) = .staged) "pending stage failed"
    let .retained _ ← replacement.observeReference pin "before-confirmation" |
      throw (IO.userError "missing pin before confirmation")
    require (← pending.confirm pin) "pending confirmation failed"
    return (id, pending)
  -- Three histories share one binding. The pin in namespace 11 is
  -- independent and must survive even an uncertain release of 12.
  let (leaderId, leader, ref, coordinated) ← install "leader.sqlite" 12
  let (followerId, follower, copy, _) ← install "follower.sqlite" 12
  require (copy = ref ∧ ref ≠ pin) "unexpected shared binding identity"
  require (← leader.endUse ref holder) "leader hold did not end"
  let (stagedId, staged) ← preparePending "staged.sqlite" ref
  let owner : Owner UInt64 := ⟨key, 1⟩
  let some plan := SQLiteManagedRetention.ReleasePlan.capture [leaderId, stagedId, followerId] owner ref
    | throw (IO.userError "missing shared release plan")
  let locate := fun id =>
    if id = leaderId then some (directory / "leader.sqlite")
    else if id = stagedId then some (directory / "staged.sqlite")
    else if id = followerId then some (directory / "follower.sqlite")
    else none
  let forbidden : Releaser UInt64 ByteArray := ⟨fun _ _ =>
    throw (IO.userError "release before agreement")⟩
  require ((← reclaimTogether leader [peer] forbidden owner ref) = .unknown)
    "an unrelated authority authorized the shared binding"
  require ((← plan.reclaim sqlite locate forbidden) = .completionPending)
    "a pending commitment did not block shared release"
  let late : HoldId := ⟨7, 3⟩
  require ((← leader.acquire ref late) = .unavailable ∧ (← follower.acquire ref late) = .held)
    "pending retirement did not stop between leader and follower"
  require ((← staged.completion.resolve key 8 0 (.succeeded ref)) = .committed)
    "a refused retirement closed the pending binding"
  require ((← plan.reclaim sqlite locate forbidden) = .consumersActive)
    "shared release ignored a surviving hold"
  require ((← follower.acquire ref holder) = .held ∧
    (← follower.acquire ref ⟨7, 1⟩) = .unavailable) "follower admission fence failed"
  let _ ← gc
  let .retained _ ← replacement.observeReference ref "blocked-release" |
    throw (IO.userError "blocked release lost its binding")
  require (← follower.endUse ref holder) "follower hold did not end"
  require ((← plan.reclaim sqlite locate forbidden) = .consumersActive)
    "the later use disappeared when the original hold ended"
  let reopened ← SQLiteManagedRetention.reopenStore sqlite (directory / "follower.sqlite") followerId
  require (← reopened.endUse ref late) "the later use did not end"
  let uncertain := { follower with retire := fun r => do
    require ((← follower.retire r) = .ready owner) "missing follower retirement"
    throw (IO.userError "retirement reply lost") }
  let .error (.userError "retirement reply lost") ←
      (reclaimTogether leader [staged, uncertain] forbidden owner ref).toBaseIO |
    throw (IO.userError "uncertain retirement permitted release")
  let crossed := { follower with retire := fun r => do
    require ((← follower.retire r) = .ready owner) "follower did not drain"
    return .ready {owner with operation := 2} }
  let .error (.userError "retention histories disagree on the release owner") ←
      (reclaimTogether leader [staged, crossed] forbidden owner ref).toBaseIO |
    throw (IO.userError "release accepted a crossed operation")
  let lostReply : Releaser UInt64 ByteArray := ⟨fun selected binding => do
    require (selected = owner ∧ binding = ref) "wrong coordinated release"
    coordinated.release selected binding
    throw (IO.userError "shared release reply lost")⟩
  let .error (.userError "shared release reply lost") ←
      (plan.reclaim sqlite locate lostReply).toBaseIO |
    throw (IO.userError "expected an uncertain shared release")
  let .released ← replacement.observeReference ref "before-retry" |
    throw (IO.userError "lost reply did not follow physical release")
  require ((← plan.reclaim sqlite locate coordinated) = .ready owner)
    "shared release did not recover after reopening every history"
  for db in [leader, staged, reopened] do
    require ((← db.completion.read key) = .terminal (.succeeded ref) ∧
      (← db.acquire ref ⟨7, 2⟩) = .unavailable) "retry changed history or reopened admission"
  collected.set false
  replacement.withRetained sibling.handle.key sibling do
    let _ ← gc
    require (!((← invalid).splitOn "\n").contains path) "shared release damaged the sibling pin"
    collected.set true
  require (← collected.get) "sibling guard skipped collection after shared release"
  require ((← peer.acquire pin holder) = .held) "shared release ended a sibling hold"

  require (← peer.endUse pin holder) "peer hold did not end"
  -- Negative control. A second history shares the very same binding and
  -- owner. A third prepares a guarded commit while the root is still live.
  let (_, rival, shared, rivalBackend) ← install "rival.sqlite" 11
  require (shared = pin) "expected the same physical reference"
  let (_, pending) ← preparePending "pending.sqlite" pin
  require ((← reclaim pending peerBackend pin) = .completionPending) "lost pending commitment"
  require ((← reclaim rival rivalBackend shared) = .consumersActive) "lost rival hold"
  let warm ← replacement.ensure "independent-warm-root" same
  let some incomplete := SQLiteManagedRetention.ReleasePlan.capture [peerId] owner pin
    | throw (IO.userError "expected a well-formed single-member plan")
  require ((← incomplete.reclaim sqlite (fun _ => some (directory / "peer.sqlite")) peerBackend)
    = .ready owner) "peer release failed"
  let _ ← gc
  require (!((← invalid).splitOn "\n").contains path) "independent pin did not keep the path warm"
  require ((← rival.acquire shared holder) = .held) "expected a surviving durable hold"
  let .error (.userError "Nix use requires active retention") ←
      (withNixUse rival replacement 11 owner shared holder "omitted-history"
        (fun _ => ran.set true)).toBaseIO |
    throw (IO.userError "held but released binding admitted a consumer")
  require (!(← ran.get)) "a warm peer masked a released binding"
  require (← replacementRelease.release warm.handle) "could not release the independent pin"
  let _ ← gc
  require ((← invalid).splitOn "\n" |>.contains path) "GC kept the released replacement"
  let .released ← replacement.observeReference shared "after-uncoordinated-release" |
    throw (IO.userError "expected the shared binding to have been released")
  require ((← rival.acquire shared holder) = .held) "rival lost its durable hold"
  require ((← pending.completion.resolve key 8 0 (.succeeded pin)) = .committed)
    "expected independent history to accept stale confirmation"
  let .terminal (.succeeded accepted) ← pending.completion.read key |
    throw (IO.userError "stale commitment was not terminal")
  require (accepted = pin) "stale commitment changed the reference"

def main (args : List String) : IO Unit := do
  match args with
  | ["sql", sqlite, db] => sql sqlite db
  | ["nix", sqlite, nix, nixStore, directory] => live sqlite nix nixStore directory
  | _ => throw (IO.userError "expected sql SQLITE DATABASE or nix SQLITE NIX NIX-STORE PRIVATE-DIRECTORY")
