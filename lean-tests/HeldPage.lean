import HydraCompletionPostgres.ResourceReserved.HeldPage
import HydraCompletionSQLite.ResourceReserved
import HydraQueuePostgres.HeldRound
import HydraQueueSQLite.DurableQueue.HeldRound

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

private def reject (action : IO α) : IO Unit := do
  let .error _ ← action.toBaseIO | throw (IO.userError "expected a refused page")

-- A projection cannot silently change the role or ledger of a callback.
example (a _b : LedgerLineage) (_g : HeldRound.Grant (.evaluation 2 #[]) a) : True := by
  fail_if_success have _ : HeldRound.Grant (.realization 0 2 #[]) a := _g
  fail_if_success have _ : HeldRound.Grant (.evaluation 2 #[]) _b := _g
  trivial

def main (args : List String) : IO Unit := do
  let [phase, psql, sqlite, db] := args | throw (IO.userError "expected phase, psql, sqlite and database")
  let tx := Postgres.transactionOn {cmd := psql}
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
  compare [(newer, 1), (old, 0), (other, 0), (next, 0), (high, 0)]
  let role := HeldRound.Role.realization 2 10 #[9, 11]
  let projected := HeldRound.Postgres.read tx role pin "test" limits
  let (grants, some resume) ← projected none 1 | throw (IO.userError "missing projected cursor")
  let (suffix, _) ← projected (some resume) 3
  unless decide (((grants ++ suffix).toList.map fun g => (g.call, g.assignment)) =
      [(newer, 1), (old, 0), (other, 0), (next, 0)]) do
    throw (IO.userError "changed ordinary grant projection")
  reject (HeldRound.Postgres.read tx (.realization 2 top #[9, 11]) pin "test" limits (some resume) 3)
  let some localPin := localPool.authority.lineage | throw (IO.userError "missing SQLite lineage")
  if phase == "seed" then
    -- Supply the cursor's registration foreign key for this isolated ledger.
    discard <| IO.Process.run { cmd := sqlite, args := #[db,
      "CREATE TABLE hydra_queue_registration_binding(singleton INTEGER PRIMARY KEY);
       INSERT INTO hydra_queue_registration_binding VALUES(1);"] }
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
    reject (source.read (some "2:10:10"))
  let evaluation ← HeldRound.SQLite.openSource sqlite db (.evaluation 10 #[("test", "9")]) localPin 1
  unless (← evaluation.observe).after.isNone do throw (IO.userError "crossed role cursors")
  let ([a], some cursor) ← page 2 10 none 1 | throw (IO.userError "missing first page")
  let ([b, c], some last) ← page 2 10 (some cursor) 2 | throw (IO.userError "missing resumed page")
  let ([d], _) ← page 2 10 (some last) 2 | throw (IO.userError "wrong end of range")
  unless decide ([a.call, b.call, c.call, d.call] = [newer, old, other, next]) &&
      a.charges == #[some 1, some 0] && b.charges == #[some 1, none] do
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
  if phase == "recover" then
    -- PostgreSQL compares the expected assignment as exact text on replay.
    let setExpected := fun (text : String) => discard <| tx
      s!"UPDATE {pin.domain}.recoverable_grants SET expected = '{text}'
         WHERE request_id = 2 AND generation = 10 AND operation = 10" false
    setExpected "00"
    reject (page 2 10 none 1)
    setExpected "0"
    for authority in [pg.authority, localPool.authority] do
      unless ← authority.release newer.key 1 do throw (IO.userError "release failed")
    compare [(old, 0), (other, 0), (next, 0), (high, 0)]
    -- A saved position still determines the suffix after the row itself settles.
    let ([row], _) ← page 2 10 (some cursor) 1 | throw (IO.userError "lost continuation")
    unless decide (row.call = old) do throw (IO.userError "skipped superseded grant")
    let visited ← IO.mkRef false
    HeldRound.run source (fun g => do
      unless decide (g.call = old) && g.assignment == 0 do
        throw (IO.userError "wrong held grant after restart")
      visited.set true) localPin.verify true
    unless ← visited.get do throw (IO.userError "lost held successor page")
    -- JSON alone would discard the array lower bound.
    for changed in ["'{1,0}'", "'[0:1]={1,NULL}'"] do
      discard <| tx s!"UPDATE {pin.domain}.slot_grants SET charges = {changed}::bigint[]
        WHERE request_id = 2 AND generation = 10 AND operation = 2" false
      reject (page 2 10 none 1)
      reject (projected none 1)
