module

public import HydraWorkerRpc.Grpc.Activities

/-! Checked storage of a scoped worker observation. The caller obtains the
winning dispatch from its authority. These bytes cannot establish a win. -/

public section

namespace Hydra.Agent.NamedObservation
open Hydra.Agent.Control
open Hydra.Agent.Grpc.Activities

/-- Preserve observed emptiness. Omit an oversized or unrepresentable trace
as a whole, without discarding the selected output. -/
private def pack (q : Query) (rows : Rows) : Option ByteArray := do
  guard (rows.size ≤ 4096)
  -- The wire image must contain every subject verbatim. Check this lower
  -- bound before allocating the message, then check the complete reply.
  guard (rows.foldl (fun n row => n + row.subject.utf8ByteSize) 0 ≤ 2 * 1024 * 1024)
  let bytes := encodeReply q rows
  guard (decodeReply q bytes = some rows)
  return bytes

/-- Reuse the activity protocol's canonical scoped result and optional
reply. Require exact recovery of the dispatch and output before storage. -/
def encode (scope : String) (handle : DispatchHandle) (evidence : Evidence)
    (rows : Option Rows) : Option (ByteArray × Option ByteArray) := do
  let q : Query := ⟨scope, handle, evidence⟩
  let request := encodeRequest q
  guard (decodeRequest request = some q)
  return (request, rows.bind (pack q))

/-- A present reply must match this exact dispatch and its evidence.
Malformed or mismatched replies invalidate the read. -/
def decode (scope : String) (handle : DispatchHandle) (request : ByteArray)
    (reply : Option ByteArray) : Option (Evidence × Option Rows) := do
  let q ← decodeRequest request
  guard (q.scope = scope ∧ q.handle = handle)
  let rows ← reply.mapM (decodeReply q)
  return (q.evidence, rows)

/-- Only a clean miss permits a live query. Propagate lookup failures and
reject bytes that do not match the requested scope and dispatch. -/
def readUsing (load : String → DispatchHandle → IO (Option (ByteArray × Option ByteArray)))
    (scope : String) (h : DispatchHandle) : IO (Option (Evidence × Option Rows)) := do
  let some (request, reply) ← load scope h | return none
  let some found := decode scope h request reply
    | throw (IO.userError "inconsistent named worker observation")
  return some found

end Hydra.Agent.NamedObservation
