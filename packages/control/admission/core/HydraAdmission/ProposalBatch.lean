module

public import HydraPlanning.Planning
public import HydraFoundation.Distinct

/-! A projection of a checked candidate batch. Its order is local to that
batch and conveys no priority, authorization or successful submission. -/

public section

namespace Hydra.Controller.ProposalBatch

/-- Scope of one protected named queue. -/
structure Scope where
  history : String
  activation : String
  pool : String
  deriving DecidableEq

/-- The original route selected for a generation. Exclude the descriptor,
worker label and all other offer data from the observation. -/
structure Row where
  evaluation : Bool
  request : UInt64
  generation : UInt64
  operation : UInt64
  claimant : UInt64
  deriving DecidableEq, Hashable

/-- One independently replaceable observation, in checked reply order. -/
structure Batch where
  scope : Scope
  token : String
  rows : Array Row

abbrev Reader := Scope → IO (Option Batch)
abbrev Writer := Array Row → IO Unit

private def project (choice : Planning.BoundSelection UInt64 UInt64 String) : Row :=
  let call := choice.call
  ⟨decide (choice.selection.kind = .evaluation), call.key.request, call.key.generation,
    call.operation, call.request.claimant⟩

/-- Keep only the last nonempty checked batch in this sweep. -/
def capture (pending : IO.Ref (Array Row)) : Planning.Observer UInt64 UInt64 String String :=
  fun observed => do
    if let .ok choices := observed.result then
      unless choices.isEmpty do pending.set (choices.map project)

/-- A failed diagnostic write after admission cannot trigger a submission retry. -/
def flush (pending : IO.Ref (Array Row)) (write : Writer) : BaseIO Unit := do
  let rows ← pending.modifyGet fun rows => (rows, #[])
  unless rows.isEmpty do discard (write rows).toBaseIO

/-- Prepare a page of lookups at one checked scope, keeping original ordinals. -/
@[expose] def Batch.index (batch : Batch) (scope : Scope) (queries : Nat) :
    Array.KeyLookup Row (Fin batch.rows.size) :=
  if batch.scope = scope then batch.rows.positionsBy id queries else .scan fun _ => none

/-- A reported index witnesses the complete identity in the original order. -/
theorem Batch.index_exact {batch : Batch} {scope : Scope} {row : Row} {i : Fin batch.rows.size}
    {queries : Nat} (found : (batch.index scope queries).get row = some i) :
    batch.scope = scope ∧ batch.rows[i] = row := by
  unfold index at found
  split at found
  · rename_i same
    have hit := congrArg (Option.map Fin.val) found
    rw [Array.positionsBy_eq] at hit
    obtain ⟨_, eq, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hit
    exact ⟨same, of_decide_eq_true eq⟩
  · contradiction

end Hydra.Controller.ProposalBatch
