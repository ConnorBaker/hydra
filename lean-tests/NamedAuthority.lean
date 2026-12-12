import Hydra.Agent.NamedAuthority.Worker
import Hydra.Agent.Recovery
import Hydra.Agent.ReservationScope
import Hydra.Completion.ResourceReservedSQLite

/-! Test both orders of direct retirement and a conflicting managed claim
in one real named ledger. Cut launch and release replies after commit. -/

open Hydra.Agent Hydra.Completion
open Hydra.Agent.Control (DispatchHandle)

example (journal : Recovery.DirectJournal) : Recovery.DirectJournal := by
  fail_if_success constructor
  exact journal

private def require (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw (IO.userError why)

private def uncertain (action : IO α) : IO Unit := do
  let .error _ ← action.toBaseIO | throw (IO.userError "unexpected successful call")

private def exercise (sqlite db : System.FilePath) : IO Unit := do
  let store ← ResourceReservedSQLite.openStore sqlite db "pool" #[⟨"cpu", 4⟩]
  let ledger := store.authority
  let some lineage := ledger.lineage | throw (IO.userError "missing lineage")
  let journal ← Recovery.openNamedSQLite sqlite db (some lineage)
  let some managed := journal.managed | throw (IO.userError "missing managed journal")
  ReservationScope.prepareSQLite sqlite db .named lineage
  let inspect := ReservationScope.observePinnedSQLite sqlite db .named lineage
  let (history, some scope) ← inspect | throw (IO.userError "missing worker scope")
  let route : NamedAuthority.Route := ⟨history, scope, 4⟩
  let direct ← Recovery.openDirectNamedSQLite sqlite db lineage scope
  let run := NamedAuthority.serve route inspect ledger direct
  let call := run route
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"job", #[⟨"cpu", 1⟩]⟩)
  let grant := fun (generation : UInt64) => do
    let key : Key := ⟨1, generation⟩
    ledger.reserve key
    let .grant (.recorded (.granted 0)) ← ledger.grant key 7 ⟨4, none, descriptor⟩
      | throw (IO.userError "missing grant")
    let some d ← ledger.dispatch key | throw (IO.userError "missing dispatch")
    pure (⟨key, d⟩ : DispatchHandle)
  uncertain (run { route with claimant := 3 } .verify)
  let h ← grant 1
  let worker ← NamedAuthority.openWorker route run (fun _ => pure ()) true
  let .bound ← worker.bind h | throw (IO.userError "missing binding")
  -- The direct worker already cached this dispatch when the managed claim won.
  let .acquired ← managed.claim h.key h.dispatch ⟨"unit", "attempt"⟩ | throw (IO.userError "managed")
  let .unavailable ← worker.start h | throw (IO.userError "duplicate start")
  let .none ← worker.revoke h | throw (IO.userError "retired managed claim")
  let .claimed ← journal.read h.key h.dispatch | throw (IO.userError "managed state changed")
  let .permission .unknown ← call (.permission h) | throw (IO.userError "visible managed permission")
  uncertain (call (.resolve h .succeeded))
  uncertain (call (.release h))
  let unused ← grant 2
  let .retire .unused ← call (.retire unused) | throw (IO.userError "unused permission")
  let .refused ← managed.claim unused.key unused.dispatch ⟨"unit", "next"⟩
    | throw (IO.userError "resurrected unused permission")
  let .release true ← call (.release unused) | throw (IO.userError "unused release")
  let lost ← grant 3
  let first ← IO.mkRef true
  let interrupted : NamedAuthority.Call := fun pin command => do
    if let .release _ := command then
      if ← first.swap false then throw (IO.userError "release never submitted")
    let reply ← run pin command
    match reply with
    | .claim .acquired =>
      if command = .claim lost then throw (IO.userError "lost claim reply")
      return reply
    | .release true => throw (IO.userError "lost committed release reply")
    | _ => return reply
  let cut ← NamedAuthority.openWorker route interrupted (fun _ => pure ()) true
  let .bound ← cut.bind lost | throw (IO.userError "lost binding")
  uncertain (cut.start lost)
  let .unavailable ← cut.start lost | throw (IO.userError "reissued claim")
  let .claim .alreadyClaimed ← call (.claim lost) | throw (IO.userError "missing launch claim")
  let live ← grant 4
  let .bound ← cut.bind live | throw (IO.userError "direct binding")
  let .started ← cut.start live | throw (IO.userError "direct start")
  for _ in [:100] do
    if let some ⟨_, some (.ok _)⟩ ← cut.observe live then break
    IO.sleep 5
  let wrong := { live with dispatch := { live.dispatch with operation := 8 } }
  uncertain (call (.resolve wrong .succeeded))
  uncertain (call (.release wrong))
  let decideSuccess := fun (_ : Except IO.Error Unit) => pure (some Outcome.succeeded)
  let .proposed .succeeded (.ok .committed) ← cut.complete live decideSuccess
    | throw (IO.userError "direct completion")
  let .proposed .succeeded (.ok .alreadyCommitted) ← cut.complete live decideSuccess
    | throw (IO.userError "direct retry")
  let some .quiescent ← cut.confirmQuiescence live | throw (IO.userError "direct quiescence")
  uncertain (cut.settle live)
  require ((← ledger.held).contains (live.key, 0)) "lost hold before release"
  uncertain (cut.settle live)
  let .settled false ← cut.settle live | throw (IO.userError "release after lost reply")
  let held ← ledger.held
  require (held.size == 2 && held.contains (h.key, 0) && held.contains (lost.key, 0))
    "changed unrelated or uncertain holds"

def main (args : List String) : IO Unit := do
  let [sqlite, database] := args | throw (IO.userError "expected SQLITE DATABASE")
  exercise sqlite database
  IO.println "Direct launch and settlement retained exact named grants and excluded managed claims"
