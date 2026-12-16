module

public import HydraCompletionSQLite.ResourceReserved
import all HydraCompletionSQLite.Reserved
import all HydraCompletionSQLite.ResourceReserved
import HydraCompletionSQLite.History
import HydraCompletionSql.Codec

namespace Hydra.Completion.ResourceReservedSQLite

open Hydra.Completion.SQLiteHistory

private abbrev Call := Hydra.GrantProposal.Call UInt64 UInt64 String

/-- Transfer a single charged assignment to its conditional successor in
one pinned transaction. The caller authenticates retirement of the entire
old occurrence and authorizes the exact new work. Neither the claimant nor
the demand may change. Under the existing resource invariant, copying the
verified charges preserves every pool total even at a saturated limit.

A competing comparison or settlement may win first. A missed comparison
leaves no new receipt. Recover an ambiguous reply by reading the original
operation and exact request on the same history. The adapter supplies
a trusted SQL condition evaluated under the pinned writer lock. -/
public def turnoverWhen (sqlite ledger : System.FilePath) (lineage : LedgerLineage)
    (old : Hydra.GrantProposal.Call UInt64 UInt64 String) (assignment : Authorized.Assignment)
    (next : Hydra.GrantProposal.Call UInt64 UInt64 String) (condition : String) : IO Bool := do
  unless lineage.domain == tablePrefix && old.key == next.key && old.operation != next.operation &&
      old.request.claimant == next.request.claimant && next.request.expected == some assignment do
    return false
  let before ← IO.ofExcept (ResourceReservation.Binding.decode old.request.descriptor)
  let after ← IO.ofExcept (ResourceReservation.Binding.decode next.request.descriptor)
  unless before.demand = after.demand do return false
  let receipt := fun (call : Call) => do
    let descriptor ← Sql.encodeDispatchDescriptor call.request.descriptor
    return ReservedSQLite.grantReceiptQuery tablePrefix call.key call.operation call.request descriptor
  let prior ← receipt old
  let successor ← receipt next
  let bytes ← Sql.encodeDispatchDescriptor next.request.descriptor
  let eligible := s!"EXISTS (SELECT 1 FROM turnover_source)"
  let current := s!"FROM {tablePrefix}_requests AS r {winningGrantJoin tablePrefix}
    WHERE {keyCondition old.key "r."} AND r.state = 'pending' AND g.slot_held = 1"
  let original := s!"{keyCondition old.key} AND operation = '{old.operation}'"
  let result ← queryPinnedWrite lineage sqlite ledger #[
    s!"CREATE TEMP TABLE turnover_source AS
       SELECT 1 {current} AND g.operation = '{old.operation}'
         AND ({prior}) = '{assignment}' AND {exactCharges old.request.descriptor}
         AND {ReservedSQLite.unrecordedGrant tablePrefix next.key next.operation} AND ({condition});",
    s!"UPDATE {tablePrefix}_grants SET slot_held = 0 WHERE {original} AND {eligible};",
    s!"INSERT INTO {tablePrefix}_grants
         (request_id, generation, operation, claimant, expected, descriptor, assignment, slot_held)
       SELECT '{old.key.request}', '{old.key.generation}', '{next.operation}', '{next.request.claimant}',
         '{assignment}', X'{bytes}', '{assignment.succ}', 1 WHERE {eligible};",
    s!"INSERT INTO {tablePrefix}_charges (request_id, generation, operation, resource, units)
       SELECT request_id, generation, '{next.operation}', resource, units
       FROM {tablePrefix}_charges WHERE {original} AND {eligible};",
    -- A suppressed release, insertion, winner change or charge must abort
    -- the whole transaction. A losing comparison did not enter this path.
    "CREATE TEMP TABLE turnover_check (ok INTEGER NOT NULL CHECK (ok = 1));",
    s!"INSERT INTO turnover_check SELECT
       ({prior}) = '{assignment}' AND EXISTS (
         SELECT 1 FROM {tablePrefix}_grants WHERE {original} AND slot_held = 0)
       AND ({successor}) = '{assignment.succ}' AND EXISTS (
         SELECT 1 {current} AND g.operation = '{next.operation}' AND {exactCharges next.request.descriptor})
       WHERE {eligible};",
    s!"SELECT {eligible};"]
  match result with
  | "1" => return true
  | "0" => return false
  | _ => throw (IO.userError "unexpected named assignment turnover result")

/-- Turn over the same demand without additional adapter conditions.
The caller must separately authorize exclusive successor identities. -/
public def turnover (sqlite ledger : System.FilePath) (lineage : LedgerLineage)
    (old : Hydra.GrantProposal.Call UInt64 UInt64 String) (assignment : Authorized.Assignment)
    (next : Hydra.GrantProposal.Call UInt64 UInt64 String) : IO Bool :=
  turnoverWhen sqlite ledger lineage old assignment next "1"

end Hydra.Completion.ResourceReservedSQLite
