import HydraSystemLaws.Execution.DatabaseFailover.Restart

open Hydra.Completion Hydra.Persistence Hydra.Persistence.Failover

private def expect (ok : Bool) (reason : String) : IO Unit :=
  unless ok do throw (IO.userError reason)

private def readAt (pin : Writer) (k : Key) (start finish : Nat) (row : Observation) : Transaction :=
  ⟨pin, ⟨start, .read k, some (finish, .observed row)⟩, row, .observed row, row⟩

def main : IO Unit := do
  let old : Writer := ⟨"completion", ⟨"service", 4⟩, "original"⟩
  let fresh : Writer := ⟨"completion", ⟨"service", 5⟩, "selected"⟩
  let sibling := { fresh with incarnation := "sibling" }
  let request : Promotion.Request := ⟨"switch", old.scope, old.route, fresh.route, ⟨"journal", 1⟩⟩
  let closed : Promotion.Position := ⟨"journal", 2⟩
  let applied : Promotion.Position := ⟨"journal", 3⟩
  let current : Promotion.Position := ⟨"journal", 4⟩
  let some p := Promotion.verify ⟨request, ⟨request, closed⟩, ⟨request, .standby, closed⟩,
      ⟨request, .writer, applied⟩⟩ | throw (IO.userError "invalid promotion")
  let k : Key := ⟨19, 1⟩
  let next : Key := ⟨19, 2⟩
  let won := Observation.terminal .succeeded
  -- The resolver loses its answer. One answer arrives before closing,
  -- another reaches the caller only after the replacement's first read.
  let earlier : List Transaction := [
    ⟨old, ⟨0, .reserve k, some (1, .reserved)⟩, .unknown, .reserved, .pending⟩,
    ⟨old, ⟨2, .resolve k .succeeded, none⟩, .pending, .resolved .committed, won⟩,
    readAt old k 3 4 won, readAt old k 5 12 won]
  let seen := readAt fresh k 7 8 won
  let later : List Transaction := [seen,
    ⟨fresh, ⟨9, .resolve k .succeeded, some (10, .resolved .alreadyCommitted)⟩,
      won, .resolved .alreadyCommitted, won⟩,
    ⟨fresh, ⟨11, .resolve k .failed, some (13, .resolved .conflict)⟩,
      won, .resolved .conflict, won⟩,
    ⟨fresh, ⟨14, .reserve next, some (15, .reserved)⟩, .unknown, .reserved, .pending⟩]
  let x : Transfer := ⟨earlier, ⟨old, closed, [(k, won)]⟩, ⟨fresh, applied, [(k, won)]⟩,
    later, ⟨fresh, current, [(next, .pending), (k, won)]⟩⟩
  let check := fun (data : Transfer) => data.check p old fresh current
  expect (check x) "lost answer or delayed answer broke the handoff"
  let initial := (earlier.map Transaction.invocation)
  let more := later.map Transaction.invocation
  let serial : Serial := ⟨initial, more, id, 6⟩
  expect (serial.check x) "failed to account for the lost resolution and delayed read"
  -- Identical read results keep every row and replay check intact.
  let exchanged := { x with earlier := earlier.take 2 ++ [readAt old k 5 12 won, readAt old k 3 4 won] }
  let replies := { x with earlier := earlier.take 2 ++ [readAt old k 3 12 won, readAt old k 5 4 won] }
  for changed in [exchanged, replies] do
    expect (check changed && !serial.check changed) "accepted reordered calls or replies"
    let matching := { serial with earlier := changed.earlier.map Transaction.invocation }
    expect (!matching.check changed) "accepted an impossible transaction time"
  expect (!{ serial with point := fun n => if n = 5 then 7 else n }.check x &&
    !{ serial with boundary := 7 }.check x &&
    !{ serial with earlier := initial.take 1 ++ initial.drop 2 }.check x)
    "accepted a late transaction, premature start or omitted lost commit"
  let resume := audit fresh x.reopened.decode
  expect (resume [readAt fresh k 16 17 won,
    ⟨fresh, ⟨18, .resolve next .failed, some (19, .resolved .committed)⟩,
      .pending, .resolved .committed, .terminal .failed⟩]) "lost a pending generation"
  for wrong in [old, sibling, { fresh with scope := "other" }] do
    expect (!check { x with activated.writer := wrong } &&
      !check { x with later := { seen with writer := wrong } :: later.tail } &&
      !check { x with reopened.writer := wrong } &&
      !resume [readAt wrong k 16 17 won]) "accepted a substituted serving writer"
  expect (!check { x with earlier := earlier.map fun tx => { tx with writer := fresh } } &&
    !check { x with closed.writer := fresh }) "wrong original writer"
  for stale in [Observation.unknown, .pending, .terminal .failed] do
    let changed := readAt fresh k 7 8 stale
    expect (!check { x with later := changed :: later.tail } &&
      !check { x with later := { seen with invocation := changed.invocation } :: later.tail } &&
      !check { x with reopened.rows := [(k, stale), (next, .pending)] } &&
      !resume [readAt fresh k 16 17 stale]) "accepted a stale row or answer"
  expect (!check { x with reopened.position := applied } &&
    !check { x with reopened.position.lineage := "fork" } &&
    !check { x with reopened.rows := [(k, won)] } &&
    !check { x with activated.rows := [(k, won), (next, .pending)] } &&
    !check { x with closed.rows := [(k, won), (k, .pending)] })
    "accepted rollback, an injected generation or duplicate rows"
  let samePosition := { x with reopened.position := applied }
  let onlyRead := { samePosition with later := [seen], reopened := x.activated }
  expect (onlyRead.check p old fresh applied && !samePosition.check p old fresh applied &&
    !check { x with activated.rows := [(k, won), (next, .unknown)] })
    "unchanged replay position admitted a write or an explicit absent row"
