module

public import HydraCompletionPostgres.ResourceReserved.HeldPage
import all HydraCompletionPostgres.ResourceReserved.HeldPage
import all HydraCompletionPostgres.ResourceReserved
import all HydraCompletionPostgres.Store
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import all Init.System.ST
import all Init.System.IO

/-! A single observation of a named ledger. Physical settlement is separate
from replacement and logical completion. No result here authorizes launch. -/

namespace Hydra.Completion.ResourceReservedPostgres.Decision

open Lean (Json fromJson?)
open Hydra.Completion.ResourceReservation (Limit)

/-- Inputs to the original comparison, including its generation. -/
public abbrev Call := Hydra.GrantProposal.Call UInt64 UInt64 String

/-- A successful comparison with the current state of its own hold. -/
public structure Grant where
  /-- The original request, assignment and exact charge vector. -/
  row : HeldPage.Row
  /-- Whether the corresponding physical allocation remains charged. -/
  held : Bool
  deriving DecidableEq

/-- A decision and one comparison, all at one statement snapshot. -/
public structure View where
  /-- Current authority, including a pending request without any winner. -/
  entry : Authorized.Entry
  /-- The latest successful comparison, even after release or completion. -/
  winner : Option Grant
  /-- The original answer classified against the requested call. -/
  receipt : Option GrantRecovery.Result
  /-- Physical hold of an exactly matched successful call, including a superseded one. -/
  charged : Option Bool
  deriving DecidableEq

private def Grant.valid (w : HeldPage.Window) (key : Key) (g : Grant) : Bool :=
  g.row.call.key == key && g.row.exact w &&
    g.row.assignment == g.row.call.request.expected.elim 0 Nat.succ

private def Grant.classify (g : Grant) (call : Call) :=
  GrantRecovery.Record.classify ⟨g.row.call.request, .granted g.row.assignment⟩ call.request

/-- The same operation must reproduce the winner's classification. An older
successful comparison has a strictly lower assignment and its own hold. -/
public def consistent (call : Call) (view : View) : Bool :=
  view.entry.assignment == view.winner.map (·.row.assignment) &&
  view.winner.all (fun g => g.row.call.operation != call.operation ||
    view.receipt == some (g.classify call)) &&
  match view.receipt with
  | some (.recorded (.granted a)) =>
    view.winner.any fun g =>
      if g.row.call.operation == call.operation then
        decide (g.row.call = call) && a == g.row.assignment && view.charged == some g.held
      else decide (a < g.row.assignment) && view.charged.isSome
  | _ => view.charged.isNone

private def parseGrant (window : HeldPage.Window) (key : Key) (json : Json) :
    Except String (Option Grant) := do
  if json == .null then return none
  let #[row, held] ← json.getArr? | throw "invalid grant observation"
  let result : Grant := ⟨← HeldPage.decodeRow row, ← fromJson? held⟩
  unless result.valid window key do throw "invalid winning or historical comparison"
  return some result

private def parse (w : HeldPage.Window) (call : Call) (answer : String) : IO View := do
  if answer.isEmpty then throw (IO.userError "missing named decision history or pool binding")
  let invalid := IO.userError "inconsistent named grant decision"
  let #[status, current, comparison, original] ← IO.ofExcept (Json.parse answer >>= Json.getArr?)
    | throw invalid
  let entry ← Sql.parseAuthorityEntry (← IO.ofExcept (fromJson? status))
  let winner ← IO.ofExcept (parseGrant w call.key current)
  let receipt ← Sql.parseGrantReceiptLookup (← IO.ofExcept (fromJson? comparison))
  let charged ← match receipt with
    | some (.recorded (.granted a)) => do
      let some grant ← IO.ofExcept (parseGrant w call.key original) | throw invalid
      unless grant.row.call = call ∧ grant.row.assignment = a do throw invalid
      pure (some grant.held)
    | _ => pure none
  return ⟨entry, winner, receipt, charged⟩

private def statement (w : HeldPage.Window) (call : Call) (descriptor : String) :=
  let key := call.key
  let compare := Postgres.classifyGrantReceipt "c" (toString call.request.claimant)
    (Sql.assignmentLiteral call.request.expected) s!"decode('{descriptor}', 'hex')"
  s!"SELECT json_build_array(
      CASE WHEN r.winning_operation IS NULL THEN coalesce(r.state, 'unknown')
        WHEN g.assignment IS NOT NULL THEN concat(r.state, ':', g.assignment)
        ELSE 'invalid' END,
      CASE WHEN r.winning_operation IS NOT NULL THEN
        json_build_array({HeldPage.grantRow "g" "s"}, s.held) END,
      CASE WHEN c.operation IS NULL THEN 'unrecorded'
        WHEN h.held IS NULL OR (c.assignment IS NULL AND h.held) THEN 'invalid'
        ELSE {compare} END,
      CASE WHEN c.assignment IS NOT NULL THEN
        json_build_array({HeldPage.grantRow "c" "h"}, h.held) END)
    FROM {table}.pool p
    LEFT JOIN {table}.recoverable_requests r
      ON (r.request_id, r.generation) = ({key.request}, {key.generation})
    LEFT JOIN {table}.recoverable_grants g ON (g.request_id, g.generation, g.operation)
      = (r.request_id, r.generation, r.winning_operation)
    LEFT JOIN {table}.slot_grants s ON (s.request_id, s.generation, s.operation)
      = (g.request_id, g.generation, g.operation)
    LEFT JOIN {table}.recoverable_grants c ON (c.request_id, c.generation, c.operation)
      = (r.request_id, r.generation, {call.operation})
    LEFT JOIN {table}.slot_grants h ON (h.request_id, h.generation, h.operation)
      = (c.request_id, c.generation, c.operation)
    WHERE p.singleton AND uuid_send(p.lineage) = decode('{w.history}', 'hex')
      AND p.binding = decode('{Sql.encodeBlob w.binding}', 'hex')"

private def query (execute : Postgres.Transaction) (lineage : LedgerLineage)
    (pool : String) (limits : Array Limit) (call : Call) (mode : Mode) : IO View := do
  unless lineage.domain == table && lineage.identity.length == 32 &&
      (Sql.decodeBlob lineage.identity).isSome do
    throw (IO.userError "expected the named reservation ledger")
  let w := HeldPage.window lineage pool limits call.key.request call.key.request mode
  let encoded ← Sql.encodeDispatchDescriptor call.request.descriptor
  parse w call (← execute (statement w call encoded) true)

/-- Observe only the original named ledger, canonical pool and selected mode. The caller
separately establishes enrollment and registration history correspondence. -/
public def read (execute : Postgres.Transaction) (lineage : LedgerLineage)
    (pool : String) (limits : Array Limit) (call : Call) (mode : Mode := .ordinary) : IO View := do
  let result ← query execute lineage pool limits call mode
  unless consistent call result do throw (IO.userError "inconsistent named grant decision")
  return result

/-- Successful point reads check assignment and comparison consistency. -/
public theorem read_consistent {tx : Postgres.Transaction} {pin : LedgerLineage}
    {pool : String} {limits : Array Limit} {call : Call} {mode : Mode} {result : View}
    {s t : ST.Internal.Void IO.RealWorld}
    (ok : read tx pin pool limits call mode s = .ok result t) :
    consistent call result := by
  unfold read at ok
  change EST.bind _ _ _ = _ at ok
  unfold EST.bind at ok
  cases h : query tx pin pool limits call mode s with
  | error => rw [h] at ok; cases ok
  | ok view u =>
    rw [h] at ok
    change (if consistent call view then (pure view : IO View)
      else throw (IO.userError "inconsistent named grant decision")) u = _ at ok
    split at ok
    · cases ok; assumption
    · cases ok

/-- A granted receipt identifies either the exact current call with its
own physical hold, or a strictly older comparison. The older comparison's
hold is observable independently of the current winner's settlement. -/
public theorem granted {call : Call} {view : View} {a : Nat}
    (ok : consistent call view) (receipt : view.receipt = some (.recorded (.granted a))) :
    ∃ g, view.winner = some g ∧ view.entry.assignment = some g.row.assignment ∧
      ((g.row.call = call ∧ a = g.row.assignment ∧ view.charged = some g.held) ∨
       (g.row.call.operation ≠ call.operation ∧ a < g.row.assignment ∧ view.charged.isSome)) := by
  cases winner : view.winner with
  | none => simp [consistent, receipt, winner] at ok
  | some g =>
    simp only [consistent, receipt, winner, Option.map_some, Option.any_some,
      Bool.and_eq_true, beq_iff_eq] at ok
    refine ⟨g, rfl, ok.1.1, ?_⟩
    by_cases same : g.row.call.operation = call.operation
    · left
      simpa [same, and_assoc] using ok.2
    · right
      exact ⟨same, by simpa [same] using ok.2⟩

end Hydra.Completion.ResourceReservedPostgres.Decision
