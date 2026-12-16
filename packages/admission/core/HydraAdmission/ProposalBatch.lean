module

public import HydraPlanning.Planning

/-! A projection of a checked candidate batch. Its order is local to that
batch and conveys no priority, authorization or successful submission. -/

namespace Hydra.Controller.ProposalBatch

/-- Scope of one protected named queue. -/
public structure Scope where
  history : String
  activation : String
  pool : String
  deriving DecidableEq

/-- The original route selected for a generation. Exclude the descriptor,
worker label and all other offer data from the observation. -/
public structure Row where
  evaluation : Bool
  request : UInt64
  generation : UInt64
  operation : UInt64
  claimant : UInt64
  deriving DecidableEq

/-- One independently replaceable observation, in checked reply order. -/
public structure Batch where
  scope : Scope
  token : String
  rows : Array Row

public abbrev Reader := Scope → IO (Option Batch)
public abbrev Writer := Array Row → IO Unit

private def project (choice : Planning.BoundSelection UInt64 UInt64 String) : Row :=
  let call := choice.call
  ⟨decide (choice.selection.kind = .evaluation), call.key.request, call.key.generation,
    call.operation, call.request.claimant⟩

/-- Keep only the last nonempty checked batch in this sweep. -/
public def capture (pending : IO.Ref (Array Row)) : Planning.Observer UInt64 UInt64 String String :=
  fun observed => do
    if let .ok choices := observed.result then
      unless choices.isEmpty do pending.set (choices.map project)

/-- A failed diagnostic write after admission cannot trigger a submission retry. -/
public def flush (pending : IO.Ref (Array Row)) (write : Writer) : BaseIO Unit := do
  let rows ← pending.modifyGet fun rows => (rows, #[])
  unless rows.isEmpty do discard (write rows).toBaseIO

/-- The original zero-based proposal index, only within this single batch. -/
public def Batch.index? (batch : Batch) (scope : Scope) (row : Row) : Option Nat :=
  if batch.scope = scope then batch.rows.findIdx? (fun r => decide (r = row)) else none

/-- A reported index witnesses the complete identity in the original order. -/
public theorem Batch.index_exact {batch : Batch} {scope : Scope} {row : Row} {i : Nat}
    (found : batch.index? scope row = some i) :
    batch.scope = scope ∧ batch.rows[i]? = some row := by
  unfold index? at found
  split at found
  · rename_i same
    obtain ⟨bound, eq, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    exact ⟨same, by simp [bound, of_decide_eq_true eq]⟩
  · contradiction

end Hydra.Controller.ProposalBatch
