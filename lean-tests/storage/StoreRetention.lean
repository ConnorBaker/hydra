import HydraNixApi.Nix.Path
import HydraStore.DestinationReader
import HydraStore.MutablePublication
import HydraStore.Retention
import HydraTestSupport.Assertions

open Hydra.Store
open Hydra.Store.PublicationEvidence
open Hydra.Store.Retention
open Hydra.TestSupport (require)

private def operation := "tested-retention"

private def scope (tag : String) : Scope :=
  ⟨"private-local", tag, "/nix/store"⟩

private def pins (directory : System.FilePath) : System.FilePath :=
  directory / "pins"

private def store (directory : System.FilePath) : String :=
  "local?root=" ++ (directory / "store").toString

private def run (executable : System.FilePath) (directory : System.FilePath) (args : Array String) :
    IO IO.Process.Output :=
  IO.Process.output {
    cmd := executable.toString
    args := #["--store", store directory, "--option", "plugin-files", "", "--option", "substitute", "false"] ++ args
  }

private def checked (executable : System.FilePath) (directory : System.FilePath)
    (args : Array String) : IO String := do
  let result ← run executable directory args
  require (result.exitCode == 0) result.stderr
  return result.stdout

private def artifact (nix : System.FilePath) (directory : System.FilePath) (expression : String) :
    IO String :=
  checked nix directory #["--extra-experimental-features", "nix-command", "eval", "--raw", "--expr",
    expression]

private def info (nix : System.FilePath) (directory : System.FilePath) (path : String) :
    IO IO.Process.Output :=
  run nix directory #["--extra-experimental-features", "nix-command", "path-info",
    "--recursive", "--json", "--json-format", "2", "--", path]

private def evidence (nix : System.FilePath) (directory : System.FilePath) (path tag : String)
    (reverseReferences := false) : IO Receipt := do
  let observed ← info nix directory path
  require (observed.exitCode == 0) observed.stderr
  let table ← IO.ofExcept (readMetadata (scope tag).storeDir observed.stdout)
  let some root := resolve table path | throw (IO.userError "the fixture did not create the root")
  let table := if reverseReferences then
      table.map fun _ row => { row with references := row.references.reverse }
    else table
  capture nix ⟨directory / "unused", store directory⟩ (scope tag) #[root] (some table)

private abbrev rejects := @Hydra.TestSupport.reject

private def rootExpression :=
  "let a = builtins.toFile \"a\" \"a\"; b = builtins.toFile \"b\" \"b\"; in builtins.toFile \"root\" \"${a} ${b}\""

private def prepare (nix : System.FilePath) (directory : System.FilePath) : IO Unit := do
  let path ← artifact nix directory rootExpression
  -- Prepare a historical binding with a different enumeration of the same references.
  let original ← evidence nix directory path "prepare" (reverseReferences := true)
  require (original.table.size == 3) "the test requires two direct dependencies"
  let (registry, _) ← openLocal nix ⟨directory / "missing-nix-store", store directory⟩
    (pins directory) (scope "prepare").destination (scope "prepare").storeDir
  rejects (registry.ensure operation original) "a missing root command unexpectedly installed a pin"
  let some reference ← registry.lookupReference operation |
    throw (IO.userError "the failed install should leave an immutable preparation")
  let .pending ← registry.observeReference reference "prepare-after-error" |
    throw (IO.userError "an installed manifest alone should not count as live retention")
  IO.FS.writeBinFile (directory / "reference") reference
  IO.FS.writeFile (directory / "root") path

private def paths (xs : Array String) : Array String :=
  (Std.TreeSet.ofList xs.toList).toArray

-- Hold the same indirect root and registry lock through collection and
-- a loss of bytes. All registrations survive the gap, including the leaf.
private def auditRetained (directory : System.FilePath) (registry : Registry)
    (retained : Retained) (leaf : String) : IO Unit := do
  let receipt := retained.observation
  let #[root] := receipt.roots | throw (IO.userError "expected one retained dev root")
  let audit := receipt.auditQueries registry.client root
  let expected ← audit
  require (expected.size == 4 && expected.contains leaf) "missing dependency in audited closure"
  require (!checkRequisites receipt.table root.path (expected.filter (· != leaf)))
    "accepted a recursive answer with a missing leaf"
  let some row := receipt.table[leaf]? | throw (IO.userError "expected a registered leaf")
  let repeated := expected.reverse ++ #[root.path, leaf]
  require (checkRequisites receipt.table root.path repeated &&
      !checkRequisites (receipt.table.erase leaf) root.path repeated &&
      !checkRequisites (receipt.table.erase leaf) root.path (expected.filter (· != leaf)))
    "duplicate answers changed coverage or hid missing metadata"
  let cycle := receipt.table.insert leaf { row with references := #[root.path, root.path] }
  require (checkRequisites cycle root.path repeated) "a reachable cycle lost its evidence"
  let extra := root.path ++ "-disconnected"
  let disconnected := receipt.table.insert extra { row with references := #[extra] }
  require (checkRequisites disconnected root.path expected &&
    !checkRequisites disconnected root.path (expected.push extra))
    "a disconnected cycle changed the selected closure"
  let wrong := { registry.client with store := registry.client.store ++ "-other" }
  let .error (.userError "expected the captured store selector and root") ←
    (receipt.auditQueries wrong root).toBaseIO
    | throw (IO.userError "audit did not refuse a different selector before querying")
  let some name := (System.FilePath.mk leaf).fileName | throw (IO.userError "missing leaf basename")
  let file := directory / "store/nix/store" / name
  let saved := directory / "detached-leaf"
  registry.withRetained "second" retained do
    discard <| checked registry.client.executable directory #["--gc"]
    require (paths (← audit) == paths expected) "collection changed the retained graph"
    IO.FS.rename file saved
    try
      require (!(← file.pathExists) && paths (← audit) == paths expected)
        "removing leaf bytes should leave the registered graph intact"
      let .error (.userError failure) ←
        (capture registry.nix registry.client receipt.scope receipt.roots (some receipt.table)).toBaseIO
        | throw (IO.userError "verified capture accepted a missing leaf")
      require (failure.startsWith "nix store verify --stdin exited with code " && failure.contains name)
        s!"expected Nix verification failure for the missing leaf: {failure}"
    finally
      IO.FS.rename saved file
  let .retained restored ← registry.observe retained.handle "restored-leaf"
    | throw (IO.userError "restoring the leaf did not restore the retained observation")
  require (sameMetadata receipt.table restored.observation.table && paths (← audit) == paths expected)
    "restoration changed the retained graph"

-- Change only the observed JSON. The direct query below still sees the
-- actual registration. A complete decoder cannot restore an omitted edge.
private def decodedRows (directory : System.FilePath) (registry : Registry)
    (dev middle leaf : String) (receipt : Receipt) : IO Table := do
  let observed ← info registry.nix directory dev
  require (observed.exitCode == 0) observed.stderr
  let doc ← IO.ofExcept (Lean.Json.parse observed.stdout)
  let rows ← IO.ofExcept (doc.getObjVal? "info")
  let name (path : String) := (System.FilePath.mk path).fileName.getD ""
  let top ← IO.ofExcept (rows.getObjVal? (name dev))
  let decode (row : Lean.Json) := readMetadata registry.storeDir
    (doc.setObjVal! "info" (rows.setObjVal! (name dev) row)).compress
  let withRefs (refs : Array String) := decode (top.setObjVal! "references" (Lean.toJson refs))
  let repeated ← IO.ofExcept (withRefs #[name middle, name leaf, name middle])
  require (sameMetadata repeated receipt.table) "reference normalization changed the table"
  require (decode (top.setObjVal! "storeDir" (.str "/another/store")) matches .error _)
    "accepted a row from a different store directory"
  require (decode (top.setObjVal! "version" (.num 1)) matches .error _) "accepted an older row format"
  require (decode (top.setObjVal! "references" .null) matches .error _) "accepted a missing reference array"
  let shortened ← IO.ofExcept (withRefs #[name middle])
  let some expected := receipt.table[dev]? | throw (IO.userError "missing dev registration")
  require (sameMetadata shortened (receipt.table.insert dev { expected with references := #[middle] }))
    "decoder lost NAR identity or invented references"
  return shortened

-- The dev root names both the first output and one of its leaves.
-- The second edge is invisible to recursive queries, even at every root.
private def compareQueries (directory : System.FilePath) (registry : Registry)
    (dev middle : String) (receipt : Receipt) : IO Unit := do
  let some top := receipt.table[dev]? | throw (IO.userError "no dev row")
  let some nested := receipt.table[middle]? | throw (IO.userError "no intermediate row")
  let some leaf := nested.references.find? (·.endsWith "-a") | throw (IO.userError "no shared leaf")
  require (top.references == paths #[middle, leaf]) "expected a redundant direct reference"
  let shortened ← decodedRows directory registry dev middle leaf receipt
  require (checkClosure shortened receipt.roots && !sameObservation shortened receipt.table)
    "omitting a redundant edge must preserve internal closure but change direct references"
  for (address, row) in receipt.table do
    require (Nix.pathName? registry.storeDir address).isSome "unexpected registered path"
    let direct ← registry.client.references address
    let recursive ← registry.client.requisites address
    require (paths direct == row.references) "direct references differ from path-info"
    require (checkRequisites receipt.table address recursive &&
      checkRequisites shortened address recursive) "recursive query disagrees with assembled closure"
  let .error (.userError mismatch) ← (checkReferences registry.client shortened [dev]).toBaseIO
    | throw (IO.userError "a redundant direct edge went unchecked")
  require (mismatch == s!"Nix direct references differ for {dev}") "wrong direct-query rejection"
  let subpath := dev ++ "/nonexistent"
  require (Nix.pathName? registry.storeDir subpath).isNone "a subpath passed as a store root"
  let nestedQuery ← registry.client.requisites subpath
  require (!nestedQuery.contains subpath && checkRequisites receipt.table dev nestedQuery)
    "expected stock Nix to query the enclosing store object"
  let .error (.userError "Nix publication metadata differs from the expected exact closure") ←
    (capture registry.nix registry.client receipt.scope receipt.roots (some shortened)).toBaseIO
    | throw (IO.userError "expected capture to reject a missing redundant edge")

-- Reopen with the same selector and a replacement holding just the
-- nested input. An audit of that one root cannot stand in for the set.
private def auditJoint (directory : System.FilePath) (registry : Registry)
    (receipt : Receipt) (dependency : Artifact) (dev : String)
    (read : IO Unit) : IO Unit := do
  let client := registry.client
  let audit := receipt.auditSelection client
  audit
  let selected ← requisitesFor client receipt.table [dependency]
  require (!exactCoverage receipt.table selected) "omitting dev still covered the selection"
  let some row := receipt.table[dependency.path]? | throw (IO.userError "missing input row")
  let extra := dependency.path ++ "-disconnected"
  let larger := receipt.table.insert extra {row with references := #[extra]}
  require (checkClosure larger receipt.roots && !exactCoverage larger receipt.table.keys)
    "a closed disconnected component passed the exact coverage check"
  let partialStore := directory / "input-only"
  let saved := directory / "original-store"
  require ((← artifact registry.nix partialStore rootExpression) == dependency.path)
    "replacement input identity changed"
  IO.FS.rename (directory / "store") saved
  try
    IO.FS.rename (partialStore / "store") (directory / "store")
    try
      rejects read "a substituted store without dev supplied a certificate"
      let single ← receipt.auditQueries client dependency
      require (paths single == paths selected.toArray) "replacement input closure changed"
      let .error (.userError failure) ← audit.toBaseIO
        | throw (IO.userError "a replacement without dev passed the joint audit")
      require (failure.startsWith s!"nix-store --requisites for {dev} exited with code ")
        s!"expected the dev query to fail: {failure}"
    finally
      IO.FS.rename (directory / "store") (partialStore / "store")
  finally
    IO.FS.rename saved (directory / "store")
  audit

-- Pause a stock direct-reference query after capture. The alias can retire
-- without collecting its bytes, since another handle retains the same root.
private def auditDuringRelease (bash directory : System.FilePath)
    (context : ReadContext) (authority : ReleaseAuthority) (aliasPin : Retained)
    (requested : Finset Artifact) : IO Unit := do
  let #[target] := aliasPin.observation.roots
    | throw (IO.userError "expected one retained alias root")
  let registry := context.registry
  let gate := directory / "pause-direct-audit"
  IO.FS.createDir gate
  let entered := gate / "entered"
  let resumed := gate / "resume"
  let failed := gate / "fail"
  let tool := gate / "nix-store-wrapper"
  IO.FS.writeFile (gate / "nix-store") registry.client.executable.toString
  IO.FS.writeFile tool <| s!"#!{bash}\n" ++ r#"
set -eu
gate=${0%/*}
if [[ "$3" == --query && "$4" == --references && ! -e "$gate/entered" ]]; then
  : > "$gate/entered"
  for ((i=0; i<1000; i++)); do
    [[ ! -e "$gate/resume" ]] || break
    sleep 0.02
  done
  [[ -e "$gate/resume" ]] || exit 43
  [[ ! -e "$gate/fail" ]] || exit 42
fi
exec "$(<"$gate/nix-store")" "$@"
"#
  IO.setAccessRights tool { user := { read := true, write := true, execution := true } }
  let (pausedRegistry, _) ← openLocal registry.nix { registry.client with executable := tool }
    registry.directory registry.destination registry.storeDir
  let call := destinationReader.read { context with registry := pausedRegistry }
    registry.destination requested
  for failing in [true, false] do
    if failing then IO.FS.writeFile failed "" else IO.FS.removeFile failed
    let task ← IO.asTask (prio := .dedicated) call
    try
      for _ in [:1000] do
        if ← entered.pathExists then break
        IO.sleep 10
      require (← entered.pathExists) "direct query did not pause"
      let .busy ← authority.tryReleaseAttached aliasPin.handle.key "alias"
        | throw (IO.userError "the selected alias retired during its direct audit")
      discard <| checked registry.client.executable directory #["--gc"]
      require ((← info registry.nix directory target.path).exitCode == 0)
        "collection lost the selected root during audit"
    finally
      IO.FS.writeFile resumed ""
    match failing, ← IO.wait task with
    | true, .error (.userError message) =>
      require (message.contains "exited with code 42") "audit failed outside the paused query"
    | false, .ok (.ok _) => pure ()
    | _, _ => throw (IO.userError "unexpected paused audit result")
    IO.FS.removeFile entered
    IO.FS.removeFile resumed

-- A second retained output depends on the first. Its recursive query sees
-- the first root as a dependency, including both of its outgoing edges.
private def joint (nix bash : System.FilePath) (directory : System.FilePath)
    (registry : Registry) (authority : ReleaseAuthority) (first : Retained) : IO Unit := do
  let path ← artifact nix directory
    ("let root = (" ++ rootExpression ++ r#"); a = builtins.toFile "a" "a";
      in builtins.toFile "dev" "${root} ${a}""#)
  let second ← evidence nix directory path "second"
  let #[dependency] := first.observation.roots | throw (IO.userError "expected one retained root")
  let some row := second.table[dependency.path]? | throw (IO.userError "missing shared dependency")
  require (row.references.size == 2 && second.table.size == 4) "expected the nested reference graph"
  compareQueries directory registry path dependency.path second
  let changed := second.table.insert dependency.path { row with references := row.references.pop }
  require (checkClosure changed second.roots) "the shortened graph should still be internally closed"
  let mismatch ← try
    let _ ← capture nix registry.client second.scope second.roots (some changed)
    pure false
  catch e => pure (e.toString == "Nix publication metadata differs from the expected exact closure")
  require mismatch "the first recursive query did not reject a changed dependency edge"
  let other ← registry.ensure "second" second (some "dev")
  let some leaf := row.references.find? (·.endsWith "-b") | throw (IO.userError "missing nested leaf")
  auditRetained directory registry other leaf
  let aliasPin ← registry.ensure "alias" first.observation (some "alias")
  let handles := #[first.handle, other.handle, aliasPin.handle]
  let some (receipt, attachments) ← registry.observeSelectedWithAttachments handles "joint" |
    throw (IO.userError "expected a joint capture from three live bindings")
  require (receipt.roots == first.observation.roots ++ second.roots ++ #[dependency] &&
    attachments == #[none, some "dev", some "alias"] && sameObservation receipt.table second.table &&
    receipt.table[dependency.path]? == first.original[dependency.path]? &&
    !sameMetadata receipt.table second.table) "joint capture lost selection order or historical rows"
  let context : ReadContext := ⟨registry, handles, "provider"⟩
  let requested := (second.roots.toList ++ [dependency]).toFinset
  let read := destinationReader.read context registry.destination requested
  let .error (.refused .wrongDestination) ← destinationReader.read context "other" requested |
    throw (IO.userError "certified a different destination")
  let .error (.uncertain .differentRoots) ←
      destinationReader.read context registry.destination second.roots.toList.toFinset |
    throw (IO.userError "certified a strict subset of the retained selection")
  let changedIdentity := { dependency with narSize := dependency.narSize + 1 }
  let .error (.uncertain .differentRoots) ← destinationReader.read context registry.destination
      (second.roots.toList ++ [changedIdentity]).toFinset |
    throw (IO.userError "certified an artifact with a different NAR size")
  let check := do
    let .ok answer ← read | throw (IO.userError "missing joint destination certificate")
    let observed := answer.view.revision
    require (observed.scope.observation == "provider" && observed.roots == receipt.roots &&
      observed.selector == registry.client.store && sameObservation observed.table second.table)
      "certified another receiving observation"
  check
  auditJoint directory registry receipt dependency path do
    let .ok _ ← read | throw (IO.userError "joint read refused")
  check
  auditDuringRelease bash directory context authority aliasPin requested
  require (← authority.release aliasPin.handle) "could not release the alias"
  require ((← info registry.nix directory dependency.path).exitCode == 0)
    "retiring the alias should leave the independently retained bytes"
  let .error (.uncertain .noJointBinding) ← read |
    throw (IO.userError "a retired alias supplied a joint destination certificate")
  require (← registry.observeSelected handles "lost-alias").isNone
    "one live address supplied a retired alias"
  let handles := #[first.handle, other.handle]
  require (← authority.release other.handle) "could not release the second binding"
  require (← registry.observeSelected handles "retired").isNone "a retired selection still passed"

-- A failed capture or unrelated IO failure is not a rejected comparison.
private def refuses (reason : String) (action : IO Unit) (message : String) : IO Unit :=
  Hydra.TestSupport.rejectWith action (fun
    | .userError s => s == reason
    | _ => false) message

open Hydra.Store.MutablePublication Hydra.Fencing in
private def publication (directory : System.FilePath) (registry : Registry)
    (authority : ReleaseAuthority) (live : Retained) : IO Unit := do
  let id ← create registry "stable" 3
  IO.FS.writeFile (directory / "stable-history") id.history
  rejects (create registry id.name 4) "provisioning replaced the destination"
  rejects (create registry "../stable" 4) "invalid head escaped the registry"
  let first := releaseOf 1 live
  let initial : Update Release := ⟨id, 3, none, first⟩
  let write := publish registry id
  write initial live
  let refused := refuses "publication comparison refused"
  refused (write initial live) "old incumbent acknowledged another write"
  let delayed : Update Release := ⟨id, 3, some first, releaseOf 4 live⟩
  let second := releaseOf 2 live
  write {delayed with next := second} live
  refused (write delayed live) "higher rank hid a stale incumbent"
  let replace := {delayed with incumbent := some second}
  refused (write {replace with next := first} live) "publication rolled back the rank"
  let duplicate ← registry.ensure "same-bytes" live.observation
  let other := releaseOf 2 duplicate
  require (other.roots == second.roots && other.reference != second.reference)
    "expected equal output metadata at distinct bindings"
  refused (write {replace with next := other} duplicate) "equal rank replaced another release"
  refused (write {replace with incumbent := some other} live) "equal bytes replaced a different incumbent"
  refuses "publication differs from the selected retained release" (write replace duplicate)
    "another retention handle substituted for the requested one"
  let before ← read registry id
  require (before.epoch == 3 && before.observation == some second) "unexpected incumbent before install"
  install registry id 5
  let installed ← read registry id
  require (installed.epoch == 5 && installed.observation == before.observation)
    "an epoch increase changed the incumbent"
  install registry id 4
  let repeated ← read registry id
  require (repeated.epoch == installed.epoch && repeated.observation == installed.observation)
    "a delayed installation changed the head"
  refused (write replace live) "delayed old writer published at a new epoch"
  let fresh := {replace with epoch := 5}
  let rival ← create registry "other" 5
  refused (write {fresh with destination := rival} live) "different destination affected the pointer"
  let stale := {id with history := rival.history}
  refused (write {fresh with destination.name := rival.name} live) "another name passed"
  refused (write {fresh with destination := stale} live) "another history passed"
  refuses "publication history changed" (publish registry stale {fresh with destination := stale} live)
    "changed name history accepted the old serving record"
  let lost := {fresh with next := releaseOf 4 duplicate}
  require (← authority.release duplicate.handle) "could not drop the alternate binding"
  refuses "retention key has been released" (write lost duplicate)
    "retired protection published with equal live metadata"
  let head ← read registry id
  require (head.epoch == 5 && head.observation == some second) "failed comparison changed the head"
  write fresh live

  -- Negative control on a separate name. Replacing the serving file
  -- with its exact old bytes breaks both fences despite valid encoding.
  let unsafeName ← create registry "rollback-control" 3
  let old := { initial with destination := unsafeName }
  let prior ← IO.FS.readFile (file registry unsafeName.name)
  install registry unsafeName 5
  publish registry unsafeName ⟨unsafeName, 5, none, second⟩ live
  refused (publish registry unsafeName old live) "stale writer succeeded before rollback"
  let higher ← read registry unsafeName
  require (higher.epoch == 5 && higher.observation == some second) "expected the newer head"
  IO.FS.writeFile (file registry unsafeName.name) prior
  publish registry unsafeName old live
  let lower ← read registry unsafeName
  require (lower.epoch == 3 && lower.observation == some first)
    "expected the unprotected control to accept its stale writer after rollback"

-- The mock serves real metadata from a private snapshot. On the final
-- query, remove a dependency after selecting the reply and record the
-- still-visible head. Only the mock loses the registration.
open Hydra.Store.MutablePublication Hydra.Fencing in
private def missingAtRename (bash directory : System.FilePath) (registry : Registry)
    (live : Retained) : IO Unit := do
  let some root := live.observation.roots[0]? | throw (IO.userError "missing root")
  let some top := live.original[root.path]? | throw (IO.userError "missing root metadata")
  let some leaf := top.references[0]? | throw (IO.userError "expected a direct dependency")
  let some name := (System.FilePath.mk leaf).fileName | throw (IO.userError "missing leaf name")
  let reply ← info registry.nix directory root.path
  require (reply.exitCode == 0) reply.stderr
  let doc ← IO.ofExcept (Lean.Json.parse reply.stdout)
  let rows ← IO.ofExcept ((doc.getObjVal? "info").bind Lean.Json.getObj?)
  let partialDoc := doc.setObjVal! "info" (.obj (rows.erase name))
  let tool := directory / "mock-nix"
  IO.FS.writeFile (directory / "current") doc.compress
  IO.FS.writeFile (directory / "missing") partialDoc.compress
  IO.FS.writeFile tool <| s!"#!{bash}\n" ++ r#"set -eu
cd "${0%/*}"
printf '%s\n' "$5" >> calls
case "$5" in
  path-info)
    answer=$(<current)
    if [[ -e armed && -e verified ]]; then
      printf '%s' "$(<missing)" > current
      printf '%s' "$(<pins/.publication-drop-control)" > previous
      mv armed dropped
    fi
    printf '%s' "$answer"
    ;;
  store)
    [[ $6 == verify && $7 == --stdin ]]
    cat > verified
    ;;
  *) exit 2 ;;
esac
"#
  IO.setAccessRights tool { user := { read := true, write := true, execution := true } }
  let (mock, _) ← openLocal tool registry.client registry.directory registry.destination registry.storeDir
  let check := capture tool registry.client (scope "mock") #[root] (some live.original)
  discard check
  IO.FS.removeFile (directory / "verified")
  IO.FS.writeFile (directory / "calls") ""
  let id ← create mock "drop-control" 3
  let previous ← IO.FS.readFile (file mock id.name)
  let next := releaseOf 1 live
  IO.FS.writeFile (directory / "armed") ""
  publish mock id ⟨id, 3, none, next⟩ live
  require ((← IO.FS.readFile (directory / "calls")) == "path-info\nstore\npath-info\n" &&
    (← IO.FS.readFile (directory / "previous")) == previous)
    "mock loss must precede replacement at the last metadata query"
  let head ← read mock id
  require (head.epoch == 3 && head.observation == some next)
    "the admitted update did not install its exact release"
  let now ← IO.ofExcept (readMetadata registry.storeDir (← IO.FS.readFile (directory / "current")))
  require (resolve now root.path == some root && sameObservation now (live.original.erase leaf) &&
      (resolve now leaf).isNone && !(checkClosure now #[root]))
    "the root should still refer to a missing dependency"
  rejects check "fresh capture accepted a missing direct dependency"
  IO.FS.writeFile (directory / "current") doc.compress
  discard check

-- The two receiving labels identify different sources on one physical store.
-- Neither output reaches its sibling. Both reach the same dependency.
private def family (nix nixStore directory : System.FilePath) (registry : Registry)
    (release : ReleaseAuthority) : IO Unit := do
  let member := fun (name : String) => do
    let (owner, retire) ← openLocal nix registry.client (pins directory)
      ("received:" ++ name) registry.storeDir
    let expression := "let leaf = builtins.toFile \"shared-leaf\" \"shared\"; in builtins.toFile \"" ++
      name ++ "\" leaf"
    let path ← artifact nix directory expression
    let (root, receipt) ← captureAt nix owner.client ⟨owner.destination, name, owner.storeDir⟩ path
    let pin ← owner.ensure name receipt
    return (FamilyMember.mk owner pin.handle root, retire, receipt)
  let (a, endA, left) ← member "family-left"
  let (b, endB, right) ← member "family-right"
  let some #[leaf] := left.table[a.root.path]?.map (·.references) |
    throw (IO.userError "missing shared leaf")
  require (right.table[b.root.path]?.map (·.references) == some #[leaf] &&
    left.table[b.root.path]?.isNone && right.table[a.root.path]?.isNone)
    "the two outputs should protect independent roots"
  -- Legacy ordinary bindings omit the discriminator. No explicit family
  -- marker, even null, may silently decode as an ordinary registration.
  let path := pins directory / "family-left.json"
  let raw ← IO.FS.readFile path
  let binding ← IO.ofExcept (Lean.Json.parse raw)
  require (binding.getObjVal? "family").toOption.isNone "unexpected ordinary family marker"
  for invalid in [Lean.Json.null, .str "invalid", .arr #[], .arr #[.null], .arr #[.str "invalid"]] do
    IO.FS.writeFile path (binding.setObjVal! "family" invalid).compress
    rejects (a.registry.lookupReference a.handle.key) "malformed family marker was accepted"
  IO.FS.writeFile path raw
  let members := #[a, b]
  let key := "both"
  require (← registry.retainFamily key #[] "empty").isNone "an empty family was retained"
  let some (group, .members) ← registry.retainFamily key members "join" |
    throw (IO.userError "missing family handoff")
  require (group.observation.roots == #[a.root, b.root] && group.original.size == 3 &&
    group.original[leaf]? == left.table[leaf]?) "joint capture changed root order or closure"
  require ((← registry.retainFamily key members.reverse "reordered").isNone &&
    (← registry.retainFamily key #[a] "omitted").isNone) "retry rebound the family"
  let (crossed, _) ← openLocal nix registry.client (directory / "elsewhere")
    b.registry.destination registry.storeDir
  require (← registry.retainFamily key #[a, {b with registry := crossed}] "crossed").isNone
    "a different directory reused the family"
  let duplicate ← b.registry.ensure "duplicate-right" right
  require (← registry.retainFamily key #[a, {b with handle := duplicate.handle}] "substituted").isNone
    "a different source handle reused the family"
  require (← endB.release duplicate.handle) "duplicate did not retire"
  require (← endB.release b.handle) "right member did not retire"
  let _ ← checked nixStore directory #["--gc"]
  require ((← registry.retainFamily "late" members "late").isNone &&
    (← registry.lookupReference "late").isNone)
    "a missing sibling created a family despite the absent registration"
  let .retained _ ← a.registry.observe a.handle "unaffected" |
    throw (IO.userError "failed family installation disturbed its live sibling")
  require (← endA.release a.handle) "left member did not retire"
  let _ ← checked nixStore directory #["--gc"]
  let (reopened, _) ← openLocal nix registry.client (pins directory) registry.destination registry.storeDir
  let some (current, .existing) ← reopened.retainFamily key members "after-collection" |
    throw (IO.userError "independent family did not survive collection")
  require (current.handle.reference == group.handle.reference &&
    current.observation.scope.observation == "after-collection" &&
    sameMetadata current.observation.table group.original) "lost the family identity or fresh read"
  -- Preserve the bytes while removing exactly one registration from the family.
  let backup ← b.registry.ensure "backup-right" right
  IO.FS.removeFile (pins directory / "both.root-1")
  require (← reopened.retainFamily key members "gap").isNone
    "a live path replaced missing family protection"
  rejects (reopened.resumeReference current.handle.reference "gap") "ordinary retry repaired a family"
  rejects (reopened.ensure key current.observation) "ordinary ensure repaired a family"
  let .pending ← reopened.observe current.handle "still-missing" |
    throw (IO.userError "a refused retry changed the family")
  require ((← endB.release backup.handle) && (← release.release group.handle)) "family did not retire"
  let _ ← checked nixStore directory #["--gc"]
  let gone ← checked nixStore directory #["--check-validity", "--print-invalid", "--",
    a.root.path, b.root.path, leaf]
  require (#[a.root.path, b.root.path, leaf].all (gone.splitOn "\n").contains)
    "private collection did not remove the released family"

-- An unusable builder and no substitution ensure that keeping the
-- derivation does not depend on a successful realization.
private def derivation (nix nixStore : System.FilePath) (directory : System.FilePath)
    (registry : Registry) (authority : ReleaseAuthority) : IO Unit := do
  let drv ← artifact nix directory r#"(derivation {
    name = "retained-input"; system = "unbuildable"; builder = "/never";
    input = builtins.toFile "retained-leaf" "test";
  }).drvPath"#
  let snapshot ← evidence nix directory drv "input"
  let some row := snapshot.table[drv]? | throw (IO.userError "missing derivation")
  let #[leaf] := row.references | throw (IO.userError "expected one leaf")
  let output := (← checked nixStore directory #["--query", "--outputs", "--", drv]).trimAscii.toString
  let cold := do
    let missing ← checked nixStore directory #["--check-validity", "--print-invalid", "--", output]
    require (!output.isEmpty && missing.trimAscii == output.toSlice) "derivation output became valid"
  cold
  let key := "input-1"
  let pin ← registry.ensure key snapshot (some "dispatch")
  let retry ← registry.ensure key snapshot (some "dispatch")
  require (pin.handle == retry.handle && !(← authority.releaseAttached pin.handle "other"))
    "retry or crossed release changed the binding"
  rejects (registry.ensure key snapshot (some "other")) "a different dispatch acquired the same root"
  discard <| checked nixStore directory #["--gc"]
  let .retained live ← registry.observe pin.handle "after-gc" |
    throw (IO.userError "collection lost the derivation or its leaf")
  require (sameMetadata live.observation.table snapshot.table && snapshot.table.size == 2)
    "collection changed the input closure"
  cold
  require ((← authority.releaseAttached pin.handle "dispatch") &&
    (← authority.releaseAttached pin.handle "dispatch")) "exact release or replay failed"
  rejects (registry.ensure key snapshot (some "dispatch")) "late retry resurrected a released pin"
  let late ← IO.Process.output (registry.rootCommand (pins directory / "input-1.root-0") drv)
  require (late.exitCode != 0) "late command overwrote the released root reservation"
  discard <| checked nixStore directory #["--gc"]
  let invalid ← checked nixStore directory #["--check-validity", "--print-invalid", "--", drv, leaf]
  require (#[drv, leaf].all (invalid.splitOn "\n").contains) "released inputs remained registered"
  cold

private def recover (nix nixStore bash : System.FilePath) (directory : System.FilePath) : IO Unit := do
  let path ← IO.FS.readFile (directory / "root")
  let reference ← IO.FS.readBinFile (directory / "reference")
  let (registry, authority) ← openLocal nix ⟨nixStore, store directory⟩ (pins directory)
    (scope "recover").destination (scope "recover").storeDir
  let .retained got ← registry.resumeReference reference "recover" |
    throw (IO.userError "expected to resume an exact durable preparation in a fresh process")
  require (got.handle.reference == reference && got.observation.roots.size == 1 &&
    got.observation.table.size == 3) "resuming changed the identity or the verified closure"
  let original ← evidence nix directory path "retry"
  require (!sameMetadata original.table got.original && sameObservation original.table got.original)
    "recovery must preserve the historical reference order"
  let again ← registry.ensure operation original
  require (sameMetadata got.original again.observation.table) "retry rewrote the original representation"
  rejects (registry.ensure operation original (some "changed")) "retry changed the attachment"
  require (again.handle.reference == reference) "retry changed the durable reference"
  missingAtRename bash directory registry got
  publication directory registry authority got
  joint nix bash directory registry authority got
  family nix nixStore directory registry authority
  let unrelated ← artifact nix directory "builtins.toFile \"unrelated-retention-fixture\" \"no root\""
  rejects (registry.ensure operation (← evidence nix directory unrelated "conflict"))
    "a retry rebound the operation to a different closure"
  let _ ← checked nixStore directory #["--gc"]
  let missing ← info nix directory unrelated
  require (missing.exitCode != 0) "the private GC fixture did not remove an unpinned object"
  let .retained live ← registry.observeReference reference "after-gc" |
    throw (IO.userError "the registered root should protect the transitive closure during GC")
  require (sameMetadata got.observation.table live.observation.table)
    "the transitive closure changed across private GC"

open Hydra.Store.MutablePublication Hydra.Fencing in
private def release (nix nixStore : System.FilePath) (directory : System.FilePath) : IO Unit := do
  let path ← IO.FS.readFile (directory / "root")
  let reference ← IO.FS.readBinFile (directory / "reference")
  let original ← evidence nix directory path "before-release"
  let (registry, authority) ← openLocal nix ⟨nixStore, store directory⟩ (pins directory)
    (scope "release").destination (scope "release").storeDir
  let handle ← IO.ofExcept (Handle.decodeReference reference)
  let id : Destination := ⟨"stable", ← IO.FS.readFile (directory / "stable-history")⟩
  let .retained live ← registry.observe handle "before-final-release"
    | throw (IO.userError "expected the current pin")
  let head ← read registry id
  require (head.epoch == 5 && head.observation == some (releaseOf 4 live)) "replacement lost current head"
  require (← authority.release handle) "release lost the durable binding"
  require (← authority.release handle) "release should accept an exact retry"
  refuses "retention key has been released" (publish registry id ⟨id, 5, head.observation, releaseOf 5 live⟩ live)
    "historical acknowledgment allowed publication after release"
  require ((← read registry id).observation == head.observation) "release rewrote historical pointer"
  let late ← run nixStore directory #["--realise", "--add-root",
    (pins directory / (operation ++ ".root-0")).toString, "--indirect", "--", path]
  require (late.exitCode != 0) "a delayed Nix effect revived a physically released root"
  let .released ← registry.observeReference reference "after-release" |
    throw (IO.userError "observe must report the permanent release")
  let .released ← registry.resumeReference reference "after-release" |
    throw (IO.userError "resume must respect the permanent release")
  rejects (registry.ensure operation original) "exact retries must respect the permanent release"
  let _ ← checked nixStore directory #["--gc"]
  let missing ← info nix directory path
  require (missing.exitCode != 0) "the release failed to make its artifact collectable"
  let invalid ← checked nixStore directory #["--check-validity", "--print-invalid", "--", path]
  require (invalid.trimAscii == path.toSlice) "expected the published root to be absent after GC"
  let (replacement, _) ← openLocal nix ⟨nixStore, store directory⟩ (pins directory)
    registry.destination registry.storeDir
  let historical ← read replacement id
  require (historical.epoch == head.epoch && historical.observation == head.observation)
    "a fresh reader lost the historical head after GC"
  let .released ← replacement.observeReference reference "after-collection" |
    throw (IO.userError "a historical head supplied fresh retention")
  install replacement id 6
  let fenced ← read replacement id
  require (fenced.epoch == 6 && fenced.observation == historical.observation)
    "fencing a collected release changed its identity"
  refuses "retention key has been released" (publish replacement id ⟨id, 6, fenced.observation, releaseOf 5 live⟩ live)
    "a fresh writer republished the collected incumbent"

-- A cooperating release uses the same lock file. Replacing its directory
-- mid-handoff deliberately breaks that assumption, even at the same path.
private def handoffs (nix nixStore : System.FilePath) (directory : System.FilePath)
    (registry : Registry) (current : Retained) : IO Unit := do
  let client := registry.client
  let (source, dropSource) ← openLocal nix client (directory / "source")
    registry.destination registry.storeDir
  let held ← source.ensure "borrow" current.observation (some "dispatch")
  let busy := do
    let .busy ← dropSource.tryReleaseAttached held.handle.key "dispatch"
      | throw (IO.userError "cleanup ignored a live use")
    rejects (dropSource.release held.handle) "release ignored a live use"
    rejects (dropSource.releaseAttached held.handle "dispatch") "attached release ignored a live use"
  source.withUse held.handle.key held do
    let lock ← IO.FS.Handle.mk (directory / "source" / ".lock") .append
    require (← lock.tryLock true) "use retained the registry lock"
    lock.unlock
    let other ← source.ensure "independent" current.observation
    require (← dropSource.release other.handle) "another source could not retire"
    source.withUse held.handle.key held busy
    busy
  let entered ← IO.mkRef false
  rejects (source.withUse (α := Unit) held.handle.key held do
    entered.set true
    throw (IO.userError "failed publisher")) "publisher failure was swallowed"
  require (← entered.get) "failed to enter publisher"
  let .released ← dropSource.tryReleaseAttached held.handle.key "dispatch"
    | throw (IO.userError "failed publisher left the source locked")
  rejects (source.withUse held.handle.key held (entered.set false)) "retired use succeeded"
  require (← entered.get) "publisher saw a retired source"
  let first ← source.ensure "first" current.observation
  registry.withRetained operation current do
    let other ← IO.FS.Handle.mk (pins directory / ".lock") .append
    require (!(← other.tryLock)) "a second exclusive lock succeeded during handoff"
    require (← dropSource.release first.handle) "source handoff failed"
  let _ ← checked nixStore directory #["--gc"]
  let .retained live ← registry.observe current.handle "after-handoff" |
    throw (IO.userError "destination lost the handed-off closure")
  require (sameMetadata live.original current.original) "handoff changed the destination"

  let second ← source.ensure "second" current.observation
  registry.withRetained operation current do
    let replacement ← IO.asTask (prio := .dedicated) do
      IO.FS.rename (pins directory) (directory / "displaced-pins")
      let (next, dropNext) ← openLocal nix client (pins directory)
        registry.destination registry.storeDir
      let fresh ← next.ensure operation current.observation
      require (fresh.handle != current.handle && sameMetadata fresh.original current.original &&
        fresh.observation.roots == current.observation.roots) "expected a new binding for identical content"
      require (!(← dropNext.release current.handle)) "a stale release retired the replacement"
      let refused ← try
        next.withRetained operation current (pure ())
        pure false
      catch e => pure (e.toString == "missing exact retention binding")
      require refused "handoff did not reject the displaced binding"
      let .retained _ ← next.observe fresh.handle "after-stale" |
        throw (IO.userError "stale calls damaged the new binding")
      require (← dropNext.release fresh.handle) "could not retire the replacement"
      let .released ← next.observe fresh.handle "retired" |
        throw (IO.userError "the replacement remained live")
    IO.ofExcept (← IO.wait replacement)
    let .retained _ ← source.observe second.handle "before-drop" |
      throw (IO.userError "the second source lost its pin before handoff")
    require (← dropSource.release second.handle) "second source handoff failed"
  let .missing ← registry.observe current.handle "displaced" |
    throw (IO.userError "the displaced binding survived by name")
  let _ ← checked nixStore directory #["--gc"]
  let #[root] := current.observation.roots | throw (IO.userError "expected one root")
  let invalid ← checked nixStore directory #["--check-validity", "--print-invalid", "--", root.path]
  require (invalid.trimAscii == root.path.toSlice)
    "the displaced registry still protected the handed-off path"

private def replace (nix nixStore : System.FilePath) (directory : System.FilePath) : IO Unit := do
  let oldReference ← IO.FS.readBinFile (directory / "reference")
  IO.FS.rename (pins directory) (directory / "archived-pins")
  let (registry, authority) ← openLocal nix ⟨nixStore, store directory⟩ (pins directory)
    (scope "replace").destination (scope "replace").storeDir
  let path ← artifact nix directory "builtins.toFile \"replacement-retention-fixture\" \"different closure\""
  let current ← registry.ensure operation (← evidence nix directory path "replace")
  require (current.handle.reference != oldReference)
    "a replacement registry reused the identity of an old preparation"
  let .missing ← registry.observeReference oldReference "old-reference" |
    throw (IO.userError "an old handle observed a different binding under the reused key")
  let .missing ← registry.resumeReference oldReference "old-reference" |
    throw (IO.userError "an old handle resumed a different binding under the reused key")
  let stale ← IO.ofExcept (Handle.decodeReference oldReference)
  require (!(← authority.release stale)) "an old handle released another operation's binding"
  handoffs nix nixStore directory registry current

def main (args : List String) : IO Unit := do
  let [mode, nix, nixStore, directory, bash] := args |
    throw (IO.userError "expected PHASE NIX NIX-STORE PRIVATE-DIRECTORY BASH")
  let directory := System.FilePath.mk directory
  require (directory.isAbsolute && directory.toString.toList.all fun c =>
    c.isAlphanum || "/_.-".contains c) "expected a simple absolute private store directory"
  let nix := System.FilePath.mk nix
  let nixStore := System.FilePath.mk nixStore
  match mode with
  | "prepare" =>
    let (registry, authority) ← openLocal nix ⟨nixStore, store directory⟩ (pins directory)
      (scope "input").destination (scope "input").storeDir
    derivation nix nixStore directory registry authority
    prepare nix directory
  | "recover" => recover nix nixStore bash directory
  | "release" => release nix nixStore directory
  | "replace" => replace nix nixStore directory
  | _ => throw (IO.userError "expected prepare, recover, release, or replace")
