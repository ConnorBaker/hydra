import HydraQueuePostgres.HeldRound
import HydraCompletionPostgres.ResourceReserved
import HydraCompletionSQLite.ResourceReserved
import HydraQueueSQLite.DurableQueue.HeldRound
import HydraQueuePostgresLaws.JointRealizationConsumer
import HydraQueueSQLiteLaws.NamedRealizationConsumer
import HydraTestSupport.Assertions

open Hydra.Controller.DurableQueue
open Hydra.Completion
open Hydra.Completion.ResourceReservation (Binding Limit)

private abbrev Call := Hydra.GrantProposal.Call UInt64 UInt64 String
private def top : UInt64 := 18446744073709551615
private def limits : Array Limit := #[⟨"optional", 0⟩, ⟨"cpu", 10⟩]

private def submit (store : ReservedStore) (call : Call) (assignment : Nat) : IO Unit := do
  store.reserve call.key
  let .grant (.recorded (.granted got)) ← store.grant call.key call.operation call.request
    | throw (IO.userError "comparison did not grant")
  unless got == assignment do throw (IO.userError "unexpected assignment")

private def reject (action : IO α) : IO Unit :=
  Hydra.TestSupport.reject action "expected a refused page"

-- Refuse the first row only after its peer has had a chance to run. A
-- failed postcheck keeps the page. A one-shot refusal can still save it.
private def joinedPage (sqlite db : System.FilePath) (pin : LedgerLineage)
    (role : HeldRound.Role) (first second : Call) : IO Unit := do
  let openPage := HeldRound.SQLite.openSource sqlite db role pin
  let source ← openPage 2
  let prior ← source.observe
  let entered ← IO.Promise.new (α := Unit)
  let gate ← IO.Promise.new (α := Unit)
  let peer ← IO.Promise.new (α := Unit)
  let visit : HeldRound.Grant role pin → IO Unit := fun row => do
    if row.call = first then
      entered.resolve ()
      IO.wait gate.result!
      throw (IO.userError "unavailable first visit")
    unless row.call = second do throw (IO.userError "wrong page")
    peer.resolve ()
  let checked ← IO.mkRef false
  let result ← IO.asTask (prio := .dedicated) <| HeldRound.run source visit (do
    checked.set true
    throw (IO.userError "changed binding")) false
  -- A serial visitor must fail this test without hanging the fixture.
  for _ in [:500] do
    if (← entered.isResolved) && (← peer.isResolved) then break
    IO.sleep 10
  let concurrent := (← entered.isResolved) && (← peer.isResolved) && !(← checked.get)
  gate.resolve ()
  let .error _ ← IO.wait result | throw (IO.userError "ignored a failed postcheck")
  unless concurrent && (← checked.get) && (← source.observe).after.isNone do
    throw (IO.userError "blocked the peer or advanced without joining and verifying")
  let single ← openPage 1
  reject (HeldRound.run single visit pin.verify true)
  let reopened ← openPage 1
  let some saved := (← reopened.observe).after | throw (IO.userError "lost advance on refusal")
  if ← prior.advance saved then throw (IO.userError "stale comparison won")
  let found ← IO.mkRef false
  HeldRound.run reopened (fun row => found.set (decide (row.call = second))) pin.verify true
  unless ← found.get do throw (IO.userError "refusal blocked next held page")

-- A projection cannot silently change the role or ledger of a callback.
example (a _b : LedgerLineage) (_g : HeldRound.Grant (.evaluation 2 #[]) a) : True := by
  fail_if_success have _ : HeldRound.Grant (.realization 0 2 #[]) a := _g
  fail_if_success have _ : HeldRound.Grant (.evaluation 2 #[]) _b := _g
  trivial

-- Resuming must not refresh the cut on a hit or a failed read. After a
-- successful empty suffix the same last key may recur with a *new* cut.
open Hydra.Semantics.KeysetScan in
private def simulated (saved : UInt64 × Nat) (suffix : Except String (Array Nat)) :=
  readRound (some saved) Except.ok (.ok (some 12)) (fun cut after =>
    match cut, after with
    | 8, some 2 => suffix
    | 12, none => .ok #[1, 2]
    | _, _ => .error "crossed cut or anchor") Prod.mk 1
example : simulated (8, 2) (.ok #[3, 7]) = .ok (#[3, 7], some (8, 7)) := by rfl
example : simulated (8, 2) (.ok #[]) = .ok (#[1, 2], some (12, 2)) := by rfl
example : simulated (8, 2) (.error "lost") = .error "lost" := by rfl
example : simulated (8, 3) (.ok #[]) = .error "crossed cut or anchor" := by rfl

open HeldRound.Postgres

private def heldScope (pin : LedgerLineage) : Cursor.Scope :=
  {role := .realization 2 20 #[9, 11], pin, pool := "test", limits, mode := .ordinary}

private def rounds (tx : Hydra.Sql.Postgres.Transaction) (pin : LedgerLineage) (phase db : String)
    (firstCall secondCall : Call) : IO Unit := do
  let s := heldScope pin
  let other := {s with role := .realization 2 20 #[17]}
  let empty := {s with role := .evaluation 1 #[("eval", "9")]}
  let file := db ++ ".held"
  if phase == "seed" then
    reject (Cursor.openSource tx s 1)
    reject (Cursor.provision tx pin "wrong" limits #[s.role])
    Cursor.provision tx pin "test" limits #[s.role, other.role, empty.role]
    IO.FS.writeFile (file ++ ".pin") pin.identity
  else
    unless (← IO.FS.readFile (file ++ ".pin")) == pin.identity do
      throw (IO.userError "changed held ledger after restart")
  reject (Cursor.provision tx pin "test" limits #[s.role])
  reject (Cursor.openSource tx {s with pool := "different"} 1)
  reject (Cursor.openSource tx {s with role := .realization 2 19 #[9, 11]} 1)
  reject (Cursor.openSource tx {s with role := .realization 2 20 #[9]} 1)
  let idle ← Cursor.openSource tx empty 1
  HeldRound.run idle (fun _ => throw (IO.userError "invented held work")) (pure ()) true
  unless (← idle.observe).after.isNone do throw (IO.userError "invented empty cursor")
  let source ← Cursor.openSource tx s 1
  let before ← source.observe
  let (#[first], some a) ← source.read none | throw (IO.userError "missing held anchor")
  for mode in [ResourceReservedPostgres.Mode.managed, .managedWarm] do
    let crossed := {s with mode}
    reject (Cursor.openSource tx crossed 1)
    reject (IO.ofExcept (Cursor.decode crossed a))
  unless decide (first.call = firstCall) && first.assignment == 0 do throw (IO.userError "wrong first grant")
  let alternate ← Cursor.openSource tx other 1
  reject (alternate.read (some a))
  reject ((← alternate.observe).advance a)
  reject (before.advance (a ++ "0"))
  let lost : Hydra.Sql.Postgres.Transaction := fun sql ro => do
    let result ← tx sql ro
    if !ro then throw (IO.userError "lost comparison reply")
    return result
  if phase == "seed" then
    unless before.after.isNone do throw (IO.userError "unexpected initial marker")
    let writer ← Cursor.openSource lost s 1
    reject ((← writer.observe).advance a)
    if ← before.advance a then throw (IO.userError "did not fence lost reply")
    IO.FS.writeFile file a
  else
    unless before.after == some (← IO.FS.readFile file) do throw (IO.userError "lost held cursor")
  let reopened ← Cursor.openSource tx {s with role := .realization 2 20 #[11, 9], limits := limits.reverse} 1
  let atA ← reopened.observe
  unless atA.after == some a do throw (IO.userError "roster order changed cursor")
  let (#[second], some b) ← reopened.read atA.after | throw (IO.userError "missing held suffix")
  unless decide (second.call = secondCall) && second.assignment == 0 do throw (IO.userError "wrong held suffix")
  if phase == "seed" then
    -- A suppressed write at the original revision is no evidence of a competitor.
    discard <| tx s!"CREATE FUNCTION {pin.domain}.suppress_cursor() RETURNS trigger LANGUAGE plpgsql
        AS $fn$ BEGIN RETURN NULL; END $fn$;
      CREATE TRIGGER suppress_cursor BEFORE UPDATE ON {pin.domain}.held_cursor
        FOR EACH ROW EXECUTE FUNCTION {pin.domain}.suppress_cursor()" false
    reject (atA.advance b)
    discard <| tx s!"DROP TRIGGER suppress_cursor ON {pin.domain}.held_cursor;
      DROP FUNCTION {pin.domain}.suppress_cursor()" false
    let left ← IO.asTask (prio := .dedicated) (atA.advance b)
    let right ← IO.asTask (prio := .dedicated) (atA.advance b)
    let l ← IO.wait left
    let r ← IO.wait right
    unless (l.toOption, r.toOption) == (some true, some false) ||
        (l.toOption, r.toOption) == (some false, some true) do
      throw (IO.userError "expected one revision winner")
    -- Advance through the remaining rows and wrap to the original marker.
    for _ in [:2] do HeldRound.run source (fun _ => pure ()) (pure ()) true
    let last ← Cursor.openSource lost s 1
    reject (HeldRound.run last (fun _ => pure ()) (pure ()) true)
    unless (← source.observe).after == some a do throw (IO.userError "did not wrap")
    if ← atA.advance b then throw (IO.userError "stale comparison won after wrap")
  let saved ← IO.ofExcept (PostgresCursor.snapshot s.cursor (← tx (← IO.ofExcept (PostgresCursor.statement s.cursor)) true))
  unless saved == (5, some a) do throw (IO.userError "wrong saved revision or marker")

def main (args : List String) : IO Unit := do
  let [phase, psql, sqlite, db] := args | throw (IO.userError "expected phase, psql, sqlite and database")
  let tx := Hydra.Sql.Postgres.transactionOn {cmd := psql}
  let pg ← ResourceReservedPostgres.openWith tx "test" limits
  let localPool ← ResourceReservedSQLite.openStore sqlite db "test" limits
  let some pin := pg.authority.lineage | throw (IO.userError "missing PostgreSQL lineage")
  let page := ResourceReservedPostgres.HeldPage.read tx pin "test" limits.reverse
  let work ← IO.ofExcept (Binding.encode ⟨"work", #[⟨"cpu", 1⟩]⟩)
  let zero ← IO.ofExcept (Binding.encode ⟨"other", #[⟨"optional", 0⟩, ⟨"cpu", 1⟩]⟩)
  let old : Call := ⟨⟨2, 10⟩, 2, ⟨9, none, work⟩⟩
  let newer : Call := ⟨old.key, 10, ⟨11, some 0, zero⟩⟩
  let other : Call := ⟨⟨2, 2⟩, 2, ⟨8, none, work⟩⟩
  let next : Call := ⟨⟨10, 0⟩, 7, ⟨3, none, work⟩⟩
  let high : Call := ⟨⟨top, top⟩, top, ⟨top, none, work⟩⟩
  if phase == "seed" then
    for authority in [pg.authority, localPool.authority] do
      for call in [high, next, other, old] do submit authority call 0
      submit authority newer 1
      let .committed ← authority.resolve newer.key newer.request.claimant 1 .succeeded
        | throw (IO.userError "missing terminal result")
  else unless phase == "recover" do throw (IO.userError "invalid phase")
  rounds tx pin phase db other old
  let compare := fun expected => do
    let (rows, _) ← page 0 top none 16
    let localRows ← ResourceReservedSQLite.heldPage sqlite db top none 16 0 localPool.authority.lineage
    for r in rows do
      let receipt ← pg.authority.lookupGrantReceipt r.call.key r.call.operation r.call.request
      unless receipt == some (.recorded (.granted r.assignment)) do
        throw (IO.userError "page disagrees with exact receipt lookup")
    let actual := rows.map fun r => (r.call, r.assignment)
    unless decide (actual = expected) &&
        decide (actual = localRows.toList.map fun r => (r.call, r.assignment)) do
      throw (IO.userError "wrong order, comparison or assignment")
  compare [(other, 0), (old, 0), (newer, 1), (next, 0), (high, 0)]
  let role := HeldRound.Role.realization 2 10 #[9, 11]
  let projected := HeldRound.Postgres.read tx role pin "test" limits
  let (grants, some resume) ← projected none 1 | throw (IO.userError "missing projected cursor")
  let (suffix, _) ← projected (some resume) 3
  unless decide (((grants ++ suffix).toList.map fun g => (g.call, g.assignment)) =
      [(other, 0), (old, 0), (newer, 1), (next, 0)]) do
    throw (IO.userError "changed ordinary grant projection")
  reject (HeldRound.Postgres.read tx (.realization 2 top #[9, 11]) pin "test" limits (some resume) 3)
  let some localPin := localPool.authority.lineage | throw (IO.userError "missing SQLite lineage")
  if phase == "seed" then
    -- Supply the cursor's registration foreign key for this isolated ledger.
    discard <| IO.Process.run { cmd := sqlite, args := #[db,
      "CREATE TABLE hydra_queue_registration_binding(singleton INTEGER PRIMARY KEY);
       INSERT INTO hydra_queue_registration_binding VALUES(1);"] }
    joinedPage sqlite db localPin (.realization 2 10 #[9, 11, 17]) other old
    joinedPage sqlite db localPin (.evaluation 10 #[("gated", "9")]) other old
  let source ← HeldRound.SQLite.openSource sqlite db role localPin 1
  let observed ← source.observe
  if phase == "seed" then
    unless observed.after.isNone do throw (IO.userError "unexpected previous round")
    reject (HeldRound.run source (fun _ => pure ()) (throw (IO.userError "changed binding")) true)
    unless (← source.observe).after.isNone do throw (IO.userError "advanced despite failed check")
    reject (HeldRound.run source (fun _ => throw (IO.userError "unavailable")) (pure ()) true)
    unless (← source.observe).after.isSome do throw (IO.userError "failed visit blocked progress")
    if ← observed.advance "stale" then throw (IO.userError "stale revision changed cursor")
  else
    unless observed.after.isSome do throw (IO.userError "lost cursor on restart")
    let (#[resumed], some _) ← source.read observed.after
      | throw (IO.userError "missing resumed held page")
    unless decide (resumed.call = old) && resumed.assignment == 0 do
      throw (IO.userError "ignored saved cursor while first grant was still held")
    reject (source.read (some "2:2:2"))
  let evaluation ← HeldRound.SQLite.openSource sqlite db (.evaluation 10 #[("test", "9")]) localPin 1
  unless (← evaluation.observe).after.isNone do throw (IO.userError "crossed role cursors")
  let ([a], some cursor) ← page 2 10 none 1 | throw (IO.userError "missing first page")
  let ([b, c], some last) ← page 2 10 (some cursor) 2 | throw (IO.userError "missing resumed page")
  let ([d], _) ← page 2 10 (some last) 2 | throw (IO.userError "wrong end of range")
  unless decide ([a.call, b.call, c.call, d.call] = [other, old, newer, next]) &&
      b.charges == #[some 1, none] && c.charges == #[some 1, some 0] do
    throw (IO.userError "changed page or lost explicit zero")
  let ([], none) ← page 3 9 none 2 | throw (IO.userError "expected empty interval")
  reject (page 2 top (some cursor) 2)
  reject (page 0 top none 0)
  reject (page 0 top none 1025)
  reject (page 10 2 none 1)
  reject (ResourceReservedPostgres.HeldPage.read tx pin "other" limits 3 9 none 1)
  let crossed := {pin with identity := (if pin.identity.startsWith "0" then "1" else "0") ++
    (pin.identity.drop 1).toString}
  reject (ResourceReservedPostgres.HeldPage.read tx crossed "test" limits 3 9 none 1)
  reject (Cursor.openSource tx (heldScope crossed) 1)
  if phase == "recover" then
    -- PostgreSQL compares the expected assignment as exact text on replay.
    let setExpected := fun (text : String) => discard <| tx
      s!"UPDATE {pin.domain}.recoverable_grants SET expected = '{text}'
         WHERE request_id = 2 AND generation = 10 AND operation = 10" false
    setExpected "00"
    reject (page 2 10 none 3)
    setExpected "0"
    for authority in [pg.authority, localPool.authority] do
      unless ← authority.release newer.key 1 do throw (IO.userError "release failed")
    compare [(other, 0), (old, 0), (next, 0), (high, 0)]
    -- A saved position still determines the suffix after the row itself settles.
    let ([row], _) ← page 2 10 (some cursor) 1 | throw (IO.userError "lost continuation")
    unless decide (row.call = old) do throw (IO.userError "skipped superseded grant")
    let visited ← IO.mkRef false
    HeldRound.run source (fun g => do
      unless decide (g.call = old) && g.assignment == 0 do
        throw (IO.userError "wrong held grant after restart")
      visited.set true) localPin.verify true
    unless ← visited.get do throw (IO.userError "lost held successor page")
    -- A later higher request waits for wrap, even after the saved row settles.
    let late : Call := {next with key := ⟨11, 0⟩}
    submit pg.authority late 0
    let resumed ← Cursor.openSource tx (heldScope pin) 16
    let atMarker ← resumed.observe
    let (rows, some endMarker) ← resumed.read atMarker.after | throw (IO.userError "lost upper bound")
    unless decide (rows.toList.map (·.call) = [old, next]) do
      throw (IO.userError "early wrap or crossed upper bound")
    let (fresh, _) ← resumed.read (some endMarker)
    unless decide (fresh.toList.map (·.call) = [other, old, next, late]) do
      throw (IO.userError "missing fresh upper bound")
    -- JSON alone would discard the array lower bound.
    for changed in ["'{1,0}'", "'[0:1]={1,NULL}'"] do
      discard <| tx s!"UPDATE {pin.domain}.slot_grants SET charges = {changed}::bigint[]
        WHERE request_id = 2 AND generation = 10 AND operation = 2" false
      reject (page 2 10 none 2)
      reject (projected none 2)
      reject (resumed.read atMarker.after)
    discard <| tx s!"DELETE FROM {pin.domain}.held_cursor" false
    reject (atMarker.advance endMarker)
    reject (Cursor.openSource tx (heldScope pin) 1)
    reject (Cursor.provision tx pin "test" limits #[(heldScope pin).role])
