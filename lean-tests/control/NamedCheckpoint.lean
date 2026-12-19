import HydraQueuePostgres.NamedEvaluationMaterialization
import HydraQueuePostgresLaws.NamedEvaluationMaterialization

open Hydra.Controller.NamedEvaluationMaterialization Hydra.Controller.RemoteEvaluationWork
open Hydra.Evaluator Hydra.Completion.ResourceReservation
open Checkpoint

private def expect (ok : Bool) (reason : String) : IO Unit :=
  unless ok do throw (IO.userError reason)

private def reject (action : IO α) : IO Unit := do
  let .error _ ← action.toBaseIO | throw (IO.userError "expected checkpoint rejection")

private def grant (n : UInt64) (token : UInt8 := 7) : IO Grant := do
  let profile : Profiles.Profile := { key := "ci", source := "jobs.nix" }
  let work ← IO.ofExcept (Descriptor.create ⟨n, 1⟩ "journal" "ci" (profile.binding "eval")
    ⟨Array.replicate 32 token⟩)
  let desc ← IO.ofExcept (Binding.encode ⟨work.encode, #[⟨"cpu", 1⟩]⟩)
  return ⟨⟨⟨n, 0⟩, 17, ⟨9, none, desc⟩⟩, 0, "journal"⟩

private def raw := r#"{"attrPath":["a"],"drvPath":"a.drv","outputs":{"out":null}}"#

private def batch (g : Grant) (before : Position) (lines : List String)
    (marker : Option (Journal.Terminal IetsJournal.TerminalOutcome)) : IO Range := do
  let work ← IO.ofExcept g.work
  let rows ← lines.zipIdx before.next |>.mapM fun (line, n) => do
    return ⟨n, ← IO.ofExcept (IetsJournal.decodeReport line.toUTF8)⟩
  return ⟨before, ⟨work.attempt, work.source, before.next, rows.toArray, marker⟩⟩

def main (args : List String) : IO Unit := do
  let [phase, psql, fork, saved] := args | throw (IO.userError "expected seed|recover PSQL FORK SAVED_IDENTITY")
  let tx := Hydra.Sql.Postgres.transactionOn {cmd := psql}
  let limits : Array Limit := #[⟨"cpu", 2⟩, ⟨"memory", 10⟩]
  let store ← Hydra.Completion.ResourceReservedPostgres.openWith tx "reports" limits
  let some pin := store.authority.lineage | throw (IO.userError "missing pool identity")
  if phase == "seed" then IO.FS.writeFile saved pin.identity
  let expected ← IO.FS.readFile saved
  expect (pin.identity == expected) "reopened a different named pool"
  let scope : Postgres.Scope := ⟨pin, "reports", limits.reverse, .ordinary, "chosen".toUTF8⟩
  let g ← grant 1
  let empty ← grant 2
  let early ← grant 3
  let prior ← grant 4
  let selected ← batch prior ⟨0, none⟩ [raw] none
  let citation := "original citation".toUTF8
  let start : Position := ⟨0, none⟩
  let mark : Option (Journal.Terminal IetsJournal.TerminalOutcome) := some ⟨2, .completed⟩
  let first ← batch g start [raw] none
  let next ← batch g first.after [raw ++ " "] mark
  let zero ← batch empty start [] (some ⟨0, .completed⟩)
  let prefixPage ← batch early start [raw] mark
  let suffixPage ← batch early prefixPage.after [raw ++ " "] mark
  if phase == "seed" then
    reject (Postgres.position tx scope g)
    reject (Postgres.provision tx {scope with pool := "other"})
    Postgres.provision tx scope
    reject (Postgres.position tx scope g)
    for record in [g, empty] do
      let call := record.call
      store.authority.reserve call.key
      let .grant (.recorded (.granted 0)) ← store.authority.grant call.key call.operation call.request
        | throw (IO.userError "missing grant")
    expect (decide ((← Postgres.position tx scope g) = start)) "unexpected initial cursor"
    expect (← Postgres.readback tx scope empty zero).isNone "a marker was invented for an empty grant"
    let called ← IO.mkRef false
    let tracked := fun sql readOnly => do
      called.set true
      tx sql readOnly
    let missing ← batch empty start [] mark
    reject (Postgres.append tracked scope empty missing)
    reject (Postgres.readback tracked scope empty missing)
    let changed := first.page.reports.map fun row => {row with report := (row.report.1, "{}")}
    reject (Postgres.append tracked scope g {first with page.reports := changed})
    reject (Postgres.append tracked scope g (← batch g start (List.replicate 257 raw) none))
    expect (!(← called.get)) "invalid report page reached storage"
    Postgres.append tx scope empty zero
    -- Failure inside the transaction rolls the cursor and rows back together.
    let broken := fun sql readOnly => tx (sql ++ "; SELECT 1/0") readOnly
    reject (Postgres.append broken scope g first)
    expect (decide ((← Postgres.position tx scope g) = start)) "aborted update changed the frontier"
    -- The same returned error can conceal an acknowledged commit.
    let lost := fun sql readOnly => do
      discard (tx sql readOnly)
      throw (IO.userError "lost checkpoint reply")
    let .error (.userError "lost checkpoint reply") ← (Postgres.append lost scope g first).toBaseIO
      | throw (IO.userError "expected the interruption after commit")
    for record in [g, empty] do
      expect (← store.authority.release record.call.key record.assignment) "missing physical hold"
    let call := prior.call
    store.authority.reserve call.key
    let .grant (.recorded (.granted 0)) ← store.authority.grant call.key call.operation call.request
      | throw (IO.userError "missing predecessor")
    Postgres.accept tx scope prior (some start) selected.page citation
    reject (Postgres.append tx scope prior selected)
    let .grant (.recorded (.granted 1)) ← store.authority.grant call.key 18 {call.request with expected := some 0}
      | throw (IO.userError "missing successor")
    expect (← store.authority.release call.key 1) "missing successor hold"
    store.authority.reserve early.call.key
    let .grant (.recorded (.granted 0)) ← store.authority.grant early.call.key early.call.operation early.call.request
      | throw (IO.userError "missing early seal grant")
    Postgres.append tx scope early prefixPage
    reject (Postgres.append tx scope early {suffixPage with page.terminal := none})
  else if phase == "recover" then
    -- The old operation still holds a slot. Its sole surviving permission
    -- is the exact open selection accepted before the new assignment.
    let closed := {selected.page with terminal := some ⟨1, .completed⟩}
    let attempt := Postgres.accept tx scope prior (some start)
    reject (attempt closed citation)
    reject (attempt selected.page "changed".toUTF8)
    reject (attempt (← batch prior start [raw ++ " "] none).page citation)
    let replay ← Postgres.originalPage tx scope prior closed citation
    expect replay.terminal.isNone "retry accepted a stale seal"
    attempt replay citation
    reject (Postgres.finish tx scope prior (some start) closed citation)
    Postgres.finish tx scope prior (some start) replay citation
    let suffix ← batch prior selected.after [raw] none
    reject (Postgres.accept tx scope prior (some selected.after) suffix.page citation)
    reject (Postgres.append tx scope prior suffix)
    reject (Postgres.append tx scope prior (← batch prior selected.after [] closed.terminal))
    expect (decide ((← Postgres.readback tx scope prior selected) = some selected.after))
      "rejected predecessor changed the accepted row or seal"
    expect (decide ((← Postgres.position tx scope early) = prefixPage.after)) "lost an early marker"
    Postgres.append tx scope early suffixPage
    expect (decide ((← Postgres.readback tx scope early prefixPage) = some suffixPage.after))
      "later reports changed the early seal"
    expect (decide ((← Postgres.readback tx scope g first) = some first.after)) "lost first range"
    expect (decide ((← Postgres.readback tx scope empty zero) = some zero.after)) "lost empty marker"
    -- The copy has the same pool identity and first report. Give the two
    -- histories different raw lines with the same name at the same ordinal.
    let copy := Hydra.Sql.Postgres.transactionOn {cmd := psql, args := #["--dbname", fork]}
    let crossed ← batch g first.after [raw] mark
    Postgres.append copy scope g crossed
    let a ← IO.asTask (prio := .dedicated) (Postgres.append tx scope g next)
    let b ← IO.asTask (prio := .dedicated) (Postgres.append tx scope g next)
    expect ((← IO.wait a).isOk != (← IO.wait b).isOk) "writers did not serialize the predecessor"
    reject (Postgres.append tx scope g first)
    expect (decide ((← Postgres.readback copy scope g first) = some next.after)) "fork lost the common prefix"
    expect (decide ((← Postgres.position copy scope g) = next.after)) "fork changed its frontier"
    expect (← Postgres.readback copy scope g next).isNone "equal frontier hid divergent bytes"
    expect (← Postgres.readback tx scope g crossed).isNone "an earlier duplicate supplied a later ordinal"
    expect (decide ((← Postgres.readback tx scope g first) = some next.after)) "lost prefix after extension"
    expect (decide ((← Postgres.readback tx scope g next) = some next.after)) "lost winning range"
    let changed ← batch g first.after [raw ++ " "] (some ⟨2, .commandFailed 1 "failed"⟩)
    expect (← Postgres.readback tx scope g changed).isNone "matched a different terminal at the same bound"
    reject (Postgres.append tx scope g changed)
    reject (Postgres.readback tx scope g {next with page := {next.page with source := ByteArray.empty}})
    reject (Postgres.readback tx scope g {next with page := {next.page with attempt := ⟨1, 0⟩}})
  else throw (IO.userError "unknown phase")
  reject (Postgres.provision tx scope)
  reject (Postgres.position tx {scope with mode := .managed} g)
  reject (Postgres.position tx {scope with policy := "different".toUTF8} g)
  reject (Postgres.position tx {scope with limits := #[]} g)
  reject (Postgres.position tx {scope with lineage := {pin with identity := String.ofList (List.replicate 32 '0')}} g)
  reject (Postgres.position tx scope {g with assignment := 1})
  reject (Postgres.position tx scope {g with call.request.claimant := 10})
  reject (Postgres.position tx scope {g with call.operation := 18})
  reject (Postgres.position tx scope {g with call.key.generation := 1})
  reject (Postgres.position tx scope {g with authority := "other"})
  reject (Postgres.position tx scope (← grant 1 8))
  IO.println s!"{phase} checked named report ranges, markers and original grant identity"
