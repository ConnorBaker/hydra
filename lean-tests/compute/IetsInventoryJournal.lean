import HydraEvaluationNixCache.IetsInventoryJournal
import HydraEvaluation.IetsInventoryJournal.Partition
import HydraEvaluationSQLite.Journal
import HydraTestSupport.Assertions

open Hydra.Evaluator
open Hydra.Evaluator.IetsInventoryJournal
open ShardPlanner (Geometry geometry)
open Hydra.TestSupport (check)

private def positive (name : String) : String :=
  "{\"attrPath\":" ++ name ++ ",\"drvPath\":\"observed.drv\",\"outputs\":{\"out\":null}}\n"

private def rootFrame := r#"{"attrPath":[],"attrs":["broken","good","nested"],"chunk":0,"chunkDepth":2,"chunks":1,"kind":"branchInventory","version":1}"# ++ "\n"
private def nestedFrame := r#"{"attrPath":["nested"],"attrs":["a","b","inaccessible","literal.dot"],"chunk":0,"chunkDepth":2,"chunks":1,"kind":"branchInventory","version":1}"# ++ "\n"
private def namedError (name : String) : String :=
  "{\"attrPath\":" ++ name ++ ",\"error\":\"unexamined subtree\",\"fatal\":false}\n"

private def sample : Array ByteArray := #[rootFrame, namedError "[\"broken\"]", positive "[\"good\"]", nestedFrame,
  positive "[\"nested\",\"a\"]", positive "[\"nested\",\"b\"]", namedError "[\"nested\",\"inaccessible\"]"] |>.map String.toUTF8

private def observe (path : System.FilePath) : IO (Array ByteArray) :=
  IO.FS.withFile path .read fun handle => do
    let mut rows := #[]
    repeat
      let line ← handle.getLine
      if line.isEmpty then break
      rows := rows.push line.toUTF8
    return rows

private def invocation (partition : Geometry) (chunk : Fin partition.count) (number : UInt64) : Invocation partition :=
  ⟨⟨s!"pinned collector {partition.count}/{chunk.val}", ⟨99, number⟩, s!"exact immutable launch {number}".toUTF8⟩, chunk⟩

private def route {partition : Geometry} (request : Invocation partition) (reader : Journal.Reader ByteArray ByteArray ByteArray) :
    Resolve := fun requested => pure (if requested == request.producer then some reader else none)

private def record {partition : Geometry} (store : Journal.Store ByteArray ByteArray ByteArray)
    (request : Invocation partition) (source : Array ByteArray) (outcome : Except Iets.RunError Unit := .ok ()) : IO Unit := do
  let .ok (.sealed count _) ← capture store request (fun push => do
    for row in source do push row
    return outcome)
    | throw (IO.userError "could not seal the exact mixed stream")
  check (count == source.size) "capture counted something other than the physical rows"
  let .ok .existing ← capture store request (fun _ => throw (IO.userError "historical replay restarted the producer"))
    | throw (IO.userError "could not reconcile the exact prior capture")

private def read {partition : Geometry} (store : Journal.Store ByteArray ByteArray ByteArray)
    (request : Invocation partition) (source : Array ByteArray) : IO (Sealed partition) := do
  let observed ← replay request (route request store.reader) 1 source.size
  let sealed ← IO.ofExcept (observed.mapError reprStr)
  check (sealed.terminal.reportCount == source.size && sealed.rows.size == source.size)
    "replay omitted a committed ordinal"
  for i in [:source.size] do
    let some row := sealed.rows[i]? | throw (IO.userError "missing physical row")
    check (row.ordinal == i && row.producer == request.producer && some row.raw == source[i]?)
      "replay changed the original bytes, producer, or ordinal"
  return sealed

private def checkProjection {partition : Geometry} (sealed : Sealed partition) : IO Unit := do
  let projected ← IO.ofExcept (sealed.project.mapError reprStr)
  check sealed.reportTree.isNone "a skipped scalar or a partial slice closed the tree"
  let query := ["nested", "missing", "job"]
  let split := ["nested", "literal", "dot"]
  check ((sealed.cover [split]).isSome == (partition.owner split == sealed.invocation.chunk))
    "split segments did not follow their missing edge and owning slice"
  check ((sealed.cover [["nested", "literal.dot"]]).isNone)
    "a listed but unreported scalar was treated as a missing edge"
  check ((sealed.cover [["broken"]]).isNone) "a diagnostic decided job membership"
  if partition.count == 1 then
    let request := [["good"], ["nested", "a"], query]
    let some covered := sealed.cover request
      | throw (IO.userError "two jobs and a witnessed omission did not cover a finite request")
    let some (.ok job) := covered.answer ["nested", "a"]
      | throw (IO.userError "the covered job lost its answer")
    check (!job.drvPath.isEmpty && (covered.omission query).isSome) "coverage lost its job or cited branch"
    check ((sealed.cover (request ++ [["nested", "inaccessible", "unexamined"]])).isNone)
      "a diagnostic ancestor decided a larger request"
  if partition.owner query == sealed.invocation.chunk then
    let some omitted := projected.omission query | throw (IO.userError "missing in-slice child remained unaccounted")
    check (omitted.row.producer == sealed.invocation.producer && omitted.frame.request.path == ["nested"])
      "the missing name lost its exact branch citation"
  else
    check ((projected.omission query).isNone) "the other partition supplied negative evidence"
  check ((projected.omission ["nested", "a"]).isNone) "a positive owned by one slice became absent in another"
  check ((projected.omission ["broken", "unexamined"]).isNone) "a root diagnostic certified a missing descendant"
  check ((projected.omission ["nested", "inaccessible", "unexamined"]).isNone)
    "an ancestor diagnostic certified a missing descendant"
  check ((projected.omission ["nested", "literal.dot", "uninspected"]).isNone)
    "an unenumerated child acquired structural coverage"
  if partition.owner ["good"] == sealed.invocation.chunk then
    let some row := projected.reportAt ["good"] | throw (IO.userError "the original positive was hidden")
    let .report report := row.event | throw (IO.userError "a branch was interpreted as a positive")
    check report.result.isOk "the retained positive changed kind"

private def writeManaged {partition : Geometry} (store : Journal.Store ByteArray ByteArray ByteArray)
    (request : Invocation partition) (row : ByteArray) (attempt : Journal.Attempt) (source : ByteArray) : IO Unit := do
  let unit := "hydra-iets-0123456789abcdef0123456789abcdef.service"
  let some bytes := IetsJournal.encodeJoined attempt source unit (IetsJournal.encodeTerminal .completed)
    | throw (IO.userError "could not encode the joined managed terminal")
  let .created ← store.begin request.producer.attempt request.producer.binding
    | throw (IO.userError "could not prepare the managed receipt fixture")
  let .appended ← store.append request.producer.attempt 0 row
    | throw (IO.userError "could not retain the managed receipt fixture row")
  let .sealed ← store.seal request.producer.attempt ⟨1, bytes⟩
    | throw (IO.userError "could not retain the managed receipt fixture terminal")

private def checkManaged {partition : Geometry} (store : Journal.Store ByteArray ByteArray ByteArray)
    (chunk : Fin partition.count) : IO Unit := do
  let original := invocation partition chunk 16
  let mixed := rootFrame.toUTF8
  writeManaged store original mixed original.producer.attempt original.producer.binding
  let .ok sealed ← replay original (route original store.reader) 1 1
    | throw (IO.userError "the original joined terminal was not accepted")
  let projected ← IO.ofExcept (sealed.project.mapError reprStr)
  check sealed.reportTree.isNone "the root frame alone closed a tree with unexamined children"
  check (projected.omission ["absent"]).isSome "the original terminal lost a checked omission"
  let otherAttempt := invocation partition chunk 17
  writeManaged store otherAttempt mixed original.producer.attempt otherAttempt.producer.binding
  let .error (.invalidTerminal _) ← replay otherAttempt (route otherAttempt store.reader) 1 1
    | throw (IO.userError "a foreign embedded attempt justified an inventory omission")
  let otherBinding := invocation partition chunk 18
  writeManaged store otherBinding mixed otherBinding.producer.attempt original.producer.binding
  let .error (.invalidTerminal _) ← replay otherBinding (route otherBinding store.reader) 1 1
    | throw (IO.userError "a foreign embedded source justified an inventory omission")
  let ordinary := invocation partition chunk 30
  let positiveRow := (positive "[\"good\"]").toUTF8
  writeManaged store ordinary positiveRow ordinary.producer.attempt ordinary.producer.binding
  let reader := IetsJournal.reader store.reader
  let .page page ← reader.readPage ordinary.producer.attempt 0 1
    | throw (IO.userError "the byte-bound reader lost the original report")
  check (page.reports.size == 1 && (page.terminal.map Journal.Terminal.outcome) == some .completed)
    "the byte-bound reader lost the original joined outcome"
  let misbound := invocation partition chunk 31
  writeManaged store misbound positiveRow misbound.producer.attempt ordinary.producer.binding
  let .error _ ← (reader.readPage misbound.producer.attempt 0 1).toBaseIO
    | throw (IO.userError "the byte-bound reader erased a foreign embedded source")
  let unmanaged := IetsJournal.unmanagedReader store.reader
  let .error _ ← (unmanaged.readPage ordinary.producer.attempt 0 1).toBaseIO
    | throw (IO.userError "the unmanaged reader discarded a joined terminal's binding")
  let plain := invocation partition chunk 32
  record store plain #[positiveRow]
  let .page page ← reader.readPage plain.producer.attempt 0 1
    | throw (IO.userError "the byte-bound reader lost an unmanaged report")
  check ((page.terminal.map Journal.Terminal.outcome) == some .completed)
    "the byte-bound reader lost an unmanaged terminal"

private def ablate {partition : Geometry} (store : Journal.Store ByteArray ByteArray ByteArray)
    (request : Invocation partition) : IO Unit := do
  record store request sample
  let reader := route request store.reader
  let .error (.exceedsBound _) ← replay request reader 1 (sample.size - 1)
    | throw (IO.userError "an exceeded cap produced a terminal projection")
  let wrongSource := { store.reader with readPage := fun attempt start limit => do
    match ← store.reader.readPage attempt start limit with
    | .page page => return .page { page with source := "unrelated source".toUTF8 }
    | other => return other }
  let .error (.journal .wrongSource) ← replay request (route request wrongSource) 1 sample.size
    | throw (IO.userError "a different binding supplied mixed rows")
  let missing := { store.reader with readPage := fun attempt start limit => do
    match ← store.reader.readPage attempt start limit with
    | .page page => return .page { page with reports := #[] }
    | other => return other }
  let .error (.journal (.missingReport 0)) ← replay request (route request missing) 1 sample.size
    | throw (IO.userError "an unread ordinal did not block a seal")
  let changed := sample.map fun row => if row == nestedFrame.toUTF8 then
    (nestedFrame.replace "\"a\"," "").toUTF8 else row
  let inconsistent := invocation partition request.chunk 11
  record store inconsistent changed
  let inconsistent ← read store inconsistent changed
  let .error (.disagreesWithAncestor ..) := inconsistent.project
    | throw (IO.userError "a branch contradicted its own retained positive")
  let duplicate := invocation partition request.chunk 12
  let repeated := sample.push nestedFrame.toUTF8
  record store duplicate repeated
  let duplicate ← read store duplicate repeated
  let .error (.duplicatePath ..) := duplicate.project
    | throw (IO.userError "the same branch appeared at two physical ordinals")
  let missingBranch := invocation partition request.chunk 13
  let trimmed := sample.filter (· != nestedFrame.toUTF8)
  record store missingBranch trimmed
  let missingBranch ← read store missingBranch trimmed
  let projected ← IO.ofExcept (missingBranch.project.mapError reprStr)
  check ((projected.omission ["nested", "missing", "job"]).isNone && (projected.reportAt ["nested", "a"]).isSome)
    "missing branch inventory inferred absence or hid a positive"
  let jobs := [["good"], ["nested", "a"]]
  check ((missingBranch.cover jobs).isSome &&
      (missingBranch.cover (jobs ++ [["nested", "missing", "job"]])).isNone)
    "removing a branch must preserve positives but block a dependent omission"
  let required : List JobRequirement := [⟨["good"], []⟩, ⟨["nested", "a"], []⟩]
  check (missingBranch.requireJobs required).isSome "unrelated missing inventory hid two required jobs"
  let late := invocation partition request.chunk 19
  let fatal := ((namedError "[\"nested\",\"literal.dot\"]").replace "false" "true").toUTF8
  let rows := sample.push fatal
  record store late rows
  let late ← read store late rows
  let .error (.fatalDiagnostic ordinal) := late.project
    | throw (IO.userError "a late fatal diagnostic passed structural checks")
  check (ordinal == sample.size && (late.cover jobs).isNone && late.reportTree.isNone &&
      (late.requireJobs required).isNone)
    "a late fatal diagnostic left the early request certified"
  let failed := invocation partition request.chunk 14
  record store failed sample (.error (.commandFailed 1 "failed producer"))
  let failed ← read store failed sample
  let .error (.unsuccessful _) := failed.project | throw (IO.userError "an unsuccessful run authorized omissions")
  check ((failed.cover jobs).isNone && failed.reportTree.isNone && (failed.requireJobs required).isNone)
    "a failed command still supplied finite coverage"
  let corrupted := invocation partition request.chunk 15
  let .error (.appendFailed 0 _) ← capture store corrupted (fun push => do
    try push "{\"kind\":\"foreign\",\"attrs\":[]}".toUTF8 catch _ => pure ()
    return .ok ())
    | throw (IO.userError "malformed output became a durable success")
  let .error .incomplete ← replay corrupted (route corrupted store.reader) 1 sample.size
    | throw (IO.userError "a partial attempt supplied a terminal projection")

-- These checks exercise structural refusal order independently of page and
-- store setup. The descendant is read before either of its ancestors.
private def structureChecks {g : Geometry} (request : Invocation g) : IO Unit := do
  let project := fun (rows : Array ByteArray) => do
    let sealed ← IO.ofExcept ((decodeRows request ⟨rows.size, .completed⟩ rows).mapError reprStr)
    pure sealed.project
  let leaf := (positive "[\"nested\",\"a\"]").toUTF8
  let skipped := (nestedFrame.replace "\"a\"," "").toUTF8
  let root := (rootFrame.replace ",\"nested\"" "").toUTF8
  let bad := (nestedFrame.replace "\"a\",\"b\"" "\"a\",\"a\",\"b\",\"b\"").toUTF8
  let fatal := ((namedError "[\"nested\"]").replace "false" "true").toUTF8
  let .error (.disagreesWithAncestor 2 0) ← project #[leaf, skipped, root]
    | throw (IO.userError "did not select the first row's shallowest conflict")
  let .error (.invalidChild 1 "a") ← project #[leaf, bad, root]
    | throw (IO.userError "did not report the first duplicate child before checking ancestry")
  let .error (.duplicatePath 1 3) ← project #[leaf, skipped, root, fatal]
    | throw (IO.userError "a fatal duplicate displaced the earlier conflicting path")
  let some (frames, false) := inspectCompleted request sample .completed [⟨["broken"], []⟩]
    | throw (IO.userError "a nonfatal diagnostic was confused with a required job or a malformed stream")
  check (frames.map (·.request.path) == #[[], ["nested"]]) "missing selection changed the inventory order"
  check ((inspectCompleted request #[leaf, skipped] .completed []).isNone)
    "malformed ancestry survived completed inspection"
  let .ok sealed := decodeRows request ⟨sample.size, .completed⟩ sample
    | throw (IO.userError "could not decode the mixed sample")
  let table : List JobRequirement := [⟨["good"], [["nested", "a"]]⟩, ⟨["nested", "a"], []⟩]
  let closed := sealed.requireClosure request ["good"]
  check ((closed table).isSome && (closed (table ++ table)).isNone && (closed (table.take 1)).isNone)
    "closure accepted duplicate targets or silently dropped a referenced member"

private def treeChecks {partition : Geometry} (store : Journal.Store ByteArray ByteArray ByteArray)
    (chunk : Fin partition.count) (location : System.FilePath) : IO Unit := do
  let replayRows := fun number rows => do
    let request := invocation partition chunk number
    record store request rows
    read store request rows
  let name := ["nested", "literal.dot"]
  -- Request the constituent independently of the named rows, which are
  -- identical for the two aggregate expressions in IetsInventoryProbe.py.
  let realMember : List JobRequirement := [⟨name, [["member"]]⟩]
  let absentMember : List JobRequirement := [⟨name, [["missing"]]⟩]
  let member ← observe (location / "tree-member.jsonl")
  let missing ← observe (location / "tree-missing.jsonl")
  let original ← replayRows 40 member
  let some p := original.reportTree | throw (IO.userError "closed collector tree rejected")
  let unresolved ← replayRows 41 missing
  let some q := unresolved.reportTree
    | throw (IO.userError "the named tree depends on unresolved constituents")
  let some (.ok job) := p.answer name | throw (IO.userError "lost the nested aggregate")
  let some (.ok other) := q.answer name | throw (IO.userError "lost the second aggregate")
  check (job == other && (p.answer ["nested", "literal", "dot"]).isNone &&
    (q.answer ["missing"]).isNone) "aggregate metadata changed a named result"
  check ((original.requireJobs realMember).isSome &&
      (unresolved.cover (requiredPaths absentMember)).isSome &&
      (unresolved.requireJobs absentMember).isNone)
    "a witnessed absence satisfied a required aggregate member"
  check ((unresolved.requireJobs [⟨name, []⟩]).isSome && (unresolved.requireJobs realMember).isSome)
    "the collector unexpectedly recovered the source's aggregate relation"
  check ((original.requireJobs [⟨name, [["member"], ["broken"]]⟩]).isNone &&
      (original.requireJobs [⟨["nested", "literal", "dot"], [["member"]]⟩]).isNone)
    "a diagnostic member or different segmented target satisfied the request"
  let remove := fun path => original.rows.filterMap fun row =>
    if row.event.path == path then none else some row.raw
  let unobserved ← replayRows 46 (remove ["member"])
  check (unobserved.project.isOk && (unobserved.requireJobs [⟨name, []⟩]).isSome &&
      (unobserved.requireJobs realMember).isNone) "the aggregate alone supplied an unobserved member"
  for (path, id) in [([], 42), (["nested"], 43), (name, 44)] do
    let incomplete ← replayRows id (remove path)
    check (incomplete.reportTree.isNone && (incomplete.cover [["member"]]).isSome)
      "an incomplete tree lost a finite positive or passed the whole check"
  let some (.error _) := p.answer ["broken"] | throw (IO.userError "lost the diagnostic")
  let pair ← IO.ofExcept (geometry 2 2 1)
  let some first := pair.chunks[0]? | throw (IO.userError "missing first slice")
  let slice := invocation pair first 45
  let rows ← observe (location / "tree-slice.jsonl")
  record store slice rows
  let partialTree ← read store slice rows
  check (partialTree.project.isOk && partialTree.reportTree.isNone)
    "a closed slice supplied the whole report tree"

private def partitionChecks (store : Journal.Store ByteArray ByteArray ByteArray)
    (location : System.FilePath) : IO Unit := do
  let pair ← IO.ofExcept (geometry 2 2 2)
  let #[left, right] := pair.chunks | throw (IO.userError "expected two shards")
  let a := invocation pair left 50
  let b := invocation pair right 51
  let rowsA ← observe (location / "partition-2-0.jsonl")
  let rowsB ← observe (location / "partition-2-1.jsonl")
  record store a rowsA
  record store b rowsB
  let x ← read store a rowsA
  let y ← read store b rowsB
  let expected := [a.producer, b.producer]
  let some [p, q] := partitionTree expected [x, y]
    | throw (IO.userError "the two collector slices did not close")
  let some (.error _) := p.answer ["broken"] | throw (IO.userError "lost the ancestor diagnostic")
  check ((p.omission ["broken", "a"]).isNone && (q.omission ["broken", "a"]).isNone &&
    (p.answer ["nested", "b"]).isSome && (q.answer ["nested", "a"]).isSome &&
    (q.answer ["literal.dot", "leaf"]).isSome && (q.answer ["literal", "dot", "leaf"]).isSome)
    "lost an owned leaf, merged segmented paths or turned a diagnostic into absence"
  check ((partitionTree expected [y, x]).isNone && (partitionTree expected [x, x]).isNone &&
    (partitionTree [a.producer] [x]).isNone) "a shuffled, repeated or incomplete roster closed"
  for changed in [{ b.producer with authority := "another journal" },
      { b.producer with binding := "another launch".toUTF8 }] do
    check (partitionTree [a.producer, changed] [x, y]).isNone
      "the expected producer did not bind both authority and launch bytes"
  -- Another attempt can have the very same launch bytes and paths.
  let other := { b with producer := { b.producer with attempt := ⟨99, 52⟩ } }
  record store other rowsB
  let replacement ← read store other rowsB
  check ((partitionTree expected [x, replacement]).isNone &&
      (partitionTree [a.producer, other.producer] [x, replacement]).isSome)
    "the checker did not distinguish active assignments"
  -- An empty inventory for solo covers its slice. Removing that row must
  -- fail even though every report still exists in the two journals.
  let empty := invocation pair left 53
  let trimmed := x.rows.filterMap fun row =>
    if row.event.path == ["solo"] then none else some row.raw
  record store empty trimmed
  let missing ← read store empty trimmed
  check ((partitionTree [empty.producer, b.producer] [missing, y]).isNone &&
      (missing.cover [["nested", "b"]]).isSome) "a missing inventory closed or hid an early job"
  let failed := invocation pair left 54
  record store failed rowsA (.error (.commandFailed 1 "failed shard"))
  let failedView ← read store failed rowsA
  check (partitionTree [failed.producer, b.producer] [failedView, y]).isNone
    "a failed shard closed the tree"
  -- There is no local report at broken in B. The descendant is on B's
  -- slice, but A already stopped with a diagnostic at its parent.
  let extra := invocation pair right 55
  let forged := rowsB.push (positive "[\"broken\",\"a\"]").toUTF8
  record store extra forged
  let orphan ← read store extra forged
  check ((orphan.cover [["broken", "a"]]).isSome &&
      (partitionTree [a.producer, extra.producer] [x, orphan]).isNone)
    "an individually accepted descendant bypassed a peer's diagnostic"

  -- Removing a local ancestor cannot hide a contradiction with a peer's
  -- inventory. A's root omitted b and B has no root left to check locally.
  let skipped := invocation pair right 57
  let noRoot := y.rows.filterMap fun row => if row.event.path.isEmpty then none else some row.raw
  let inserted := noRoot.push (positive "[\"b\",\"x\"]").toUTF8
  record store skipped inserted
  let unexpected ← read store skipped inserted
  check ((unexpected.cover [["b", "x"]]).isSome &&
      (partitionTree [a.producer, skipped.producer] [x, unexpected]).isNone)
    "an absent local ancestor hid a peer's omission"
  -- A nonfatal root diagnostic decodes under either chunk. Reusing the
  -- same journal twice cannot supply two independent observations.
  let root := invocation pair left 56
  let rows := #[(namedError "[]").toUTF8]
  record store root rows
  let original ← read store root rows
  let aliasView ← read store { root with chunk := right } rows
  check (original.project.isOk && aliasView.project.isOk &&
      (partitionTree [root.producer, root.producer] [original, aliasView]).isNone)
    "one root diagnostic journal masqueraded as two producers"

def main (args : List String) : IO Unit := do
  let sqlite :: database :: rest := args | throw (IO.userError "expected SQLite and a fixture database")
  let store ← SQLiteJournal.openJournal ⟨sqlite⟩ ⟨database⟩
  let singleton ← IO.ofExcept (geometry 1 1 2)
  let some only := singleton.chunks[0]? | throw (IO.userError "missing singleton worker")
  let original := invocation singleton only 10
  structureChecks original
  ablate store original
  checkProjection (← read store original sample)
  checkManaged store only
  match rest with
  | [] => pure ()
  | [location] =>
    treeChecks store only ⟨location⟩
    partitionChecks store ⟨location⟩
    for (count, part) in [(1, 0), (2, 0), (2, 1)] do
      let partition ← IO.ofExcept (geometry count count 2)
      let some chunk := partition.chunks[part]? | throw (IO.userError "missing native producer")
      let request := invocation partition chunk (20 + (count * 2 + part).toUInt64)
      let rows ← observe (System.FilePath.mk location / s!"collector-{count}-{part}.jsonl")
      record store request rows
      checkProjection (← read store request rows)
  | _ => throw (IO.userError "expected at most one native output directory")
