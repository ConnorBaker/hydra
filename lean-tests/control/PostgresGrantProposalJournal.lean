import HydraCompletionPostgres.Reserved
import HydraAdmission.LiveAdmission
import HydraAdmissionPostgres.GrantProposalJournal
import HydraAdmissionLaws.LiveAdmission
import HydraTestSupport.Assertions

open Hydra.Completion Hydra.Controller
open Hydra.TestSupport (require)

private def openJournal (psql : System.FilePath) (scope : String) :=
  PostgresGrantProposalJournal.openWith
    (Hydra.Sql.Postgres.transactionOn { cmd := psql.toString }) scope

private abbrev Call := Hydra.GrantProposal.Call UInt64 UInt64 String

private def race {α β : Type} (left : IO α) (right : IO β) : IO (α × β) := do
  let a ← IO.asTask (prio := .dedicated) left
  let b ← IO.asTask (prio := .dedicated) right
  let x ← IO.wait a
  let y ← IO.wait b
  return (← IO.ofExcept x, ← IO.ofExcept y)

-- Deliberately contradictory calls and receipts test the journal in isolation.
private def races (psql : System.FilePath) : IO Unit := do
  let scope := "peer\x00\nβ"
  let (a, b) ← race (openJournal psql scope) (openJournal psql scope)
  let high := UInt64.ofNat (UInt64.size - 1)
  let first : Call := ⟨⟨high, high⟩, high, ⟨high, some (2^104), "a:'\n\x00β"⟩⟩
  let other := { first with request := { first.request with descriptor := "different" } }
  let granted : Hydra.ReservedGrant.Result := .grant (.recorded (.granted (2^104 + 1)))
  let rejected : Hydra.ReservedGrant.Result := .grant (.recorded .rejected)
  let .unknown ← b.settle first granted | throw (IO.userError "settled before prepare")
  let (winner, loser) ← match ← race (a.prepare first) (b.prepare other) with
    | (.pending, .conflict) => pure (first, other)
    | (.conflict, .pending) => pure (other, first)
    | _ => throw (IO.userError "inconsistent preparations")
  let peer ← openJournal psql (scope ++ "x")
  let .pending ← peer.prepare loser | throw (IO.userError "collision across scopes")
  let .conflict ← b.settle loser granted | throw (IO.userError "accepted substituted call")
  let .notRecorded ← b.settle winner .reservationRefused
    | throw (IO.userError "treated capacity refusal as a receipt")
  require (decide ((← a.pending) = #[winner])) "lost or mixed pending proposals"
  let receipt ← match ← race (a.settle winner granted) (b.settle winner rejected) with
    | (.settled, .conflict) => pure (GrantRecovery.Receipt.granted (2^104 + 1))
    | (.conflict, .settled) => pure GrantRecovery.Receipt.rejected
    | _ => throw (IO.userError "inconsistent receipt race")
  let restarted ← openJournal psql scope
  let (.settled saved, .settled) ← race (restarted.prepare winner)
    (b.settle winner (.grant (.recorded receipt)))
    | throw (IO.userError "exact mixed replay failed")
  require (decide (saved = receipt ∧ (← restarted.pending) = #[] ∧ (← peer.pending) = #[loser]))
    "receipt replay changed the journal"

private def recovery (psql : System.FilePath) (seed : Bool) : IO Unit := do
  let pool := "one slot"
  let scope := "controller group"
  let authority ← ReservedPostgres.openWith (Hydra.Sql.Postgres.transactionOn { cmd := psql.toString }) pool 1
  let journal ← openJournal psql scope
  let call : Call := ⟨⟨31, 4⟩, 5, ⟨7, none, "build"⟩⟩
  let run := fun journal authority frame => LiveAdmission.run journal authority pool 1
    (pure ⟨frame, #[⟨call.key, .realization, #[⟨"one", "worker", 5, 7, "build"⟩]⟩]⟩)
    (fun snapshot => pure snapshot.plan) (fun _ action => some <$> action)
    (pure .stop) (fun _ => pure ())
  if seed then
    let lost := { authority with grant := fun key operation request => do
      discard <| authority.grant key operation request
      throw (IO.userError "lost grant response") }
    let .stopped ← run journal lost "first" | throw (IO.userError "unexpected admission exit")
    require (decide ((← journal.pending) = #[call] ∧ (← authority.held) = #[(call.key, 0)]))
      "commit without a response must retain the prepared proposal and charge"
    return
  require (decide ((← journal.pending) = #[call] ∧ (← authority.held) = #[(call.key, 0)]))
    "history missing after writer restart"
  let recover (frame : String) := do
    let reopened ← openJournal psql scope
    let writer ← ReservedPostgres.openWith (Hydra.Sql.Postgres.transactionOn { cmd := psql.toString }) pool 1
    let .stopped ← run reopened writer frame | throw (IO.userError "unexpected recovery exit")
    let .settled stored (.granted 0) ← reopened.lookup call.key call.operation
      | throw (IO.userError "lost authoritative grant after restart")
    require (decide (stored = call)) "recovery changed the proposal"
  discard <| race (recover "left") (recover "right")
  require ((← journal.pending).isEmpty && (← authority.held) == #[(call.key, 0)])
    "caller settlement changed authority charges"

def main : List String → IO Unit
  | ["seed", psql] => do
    -- Exit psql successfully after the payload and before the commit.
    -- A reply alone cannot discharge a caller's pending obligation.
    let .error e ← (Hydra.Sql.Postgres.transactionOn { cmd := psql } "SELECT 'settled';\n\\q\n" false).toBaseIO
      | throw (IO.userError "accepted unconfirmed PostgreSQL settlement")
    unless e.toString == "missing PostgreSQL commit confirmation" do throw e
    races psql
    recovery psql true
  | ["recover", psql] => do
    recovery psql false
    IO.println "PostgreSQL grant proposals survived conflicting writers, mixed replay and a lost grant response"
  | _ => throw (IO.userError "expected seed|recover PSQL")
