import HydraWorkerRpc.Grpc.Activities

/-! Checked storage of a scoped worker observation. The caller obtains the
winning dispatch from its authority. These bytes cannot establish a win. -/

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

private theorem unpack {q : Query} {rows : Rows} {bytes : ByteArray}
    (packed : pack q rows = some bytes) : decodeReply q bytes = some rows := by
  simp [pack, guard, Bind.bind, pure, Option.bind_eq_some_iff] at packed
  obtain ⟨_, _, exactRows, rfl⟩ := packed
  exact exactRows

/-- After a successful encoding, reading the unchanged bytes checks
both scope and full dispatch. It recovers the exact path evidence and
all recorded rows, including their order and multiplicity. -/
theorem replay {original requested : String} {issued asked : DispatchHandle}
    {ev : Evidence} {rows : Option Rows} {request : ByteArray} {reply : Option ByteArray}
    (written : encode original issued ev rows = some (request, reply)) :
    decode requested asked request reply =
      if original = requested ∧ issued = asked then
        some (ev, if reply.isSome then rows else none)
      else none := by
  simp [encode, guard, Bind.bind, pure, Option.bind_eq_some_iff] at written
  obtain ⟨q, rfl, rfl⟩ := written
  by_cases same : original = requested ∧ issued = asked
  · obtain ⟨rfl, rfl⟩ := same
    cases rows with
    | none => simp [decode, q, guard, Option.mapM, Bind.bind]
    | some rs =>
      cases stored : pack ⟨original, issued, ev⟩ rs with
      | none => simp [decode, q, guard, stored, Option.mapM, Bind.bind]
      | some bytes => simp [decode, q, guard, stored, Option.mapM, Bind.bind, unpack stored]
  · simp [decode, q, guard, same, Bind.bind]

end Hydra.Agent.NamedObservation
