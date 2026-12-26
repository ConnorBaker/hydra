module

public import HydraAuthority.GrantProposal
public import HydraCompletionApi.Reserved
public import HydraQueue.DurableQueue.Cursor

public section

namespace Hydra.Controller.DurableQueue.HeldRound

open Hydra.Completion

/-- The scheduler's consideration range and roster. A roster determines
which consumers share a cursor. It does not filter returned grants. -/
inductive Role where
  /-- Evaluation requests from zero through the given maximum, by authority and claimant. -/
  | evaluation (maximum : UInt64) (roster : Array (String × String))
  /-- Realization requests in the inclusive range, by claimant. -/
  | realization (minimum maximum : UInt64) (claimants : Array UInt64)

def Role.first : Role → UInt64
  | .evaluation .. => 0
  | .realization first .. => first

def Role.last : Role → UInt64
  | .evaluation last _ | .realization _ last _ => last

private def Role.name : Role → String
  | .evaluation .. => "evaluation"
  | .realization .. => "realization"

/-- A wake observation for this role and ledger, polymorphic over operation,
claimant, and descriptor types. The original comparison and its assignment
travel together. Dispatch still needs authorization. -/
structure GrantOf (role : Role) (pin : LedgerLineage)
    (Op : Type := UInt64) (Claimant : Type := UInt64) (Descriptor : Type := String) where
  /-- The full request, operation and comparison inputs. -/
  call : Hydra.GrantProposal.Call Op Claimant Descriptor
  /-- The assignment retained by that exact comparison. -/
  assignment : Authorized.Assignment

/-- Concrete wake observation specialized to `UInt64` operations/claimants and `String` descriptors. -/
abbrev Grant (role : Role) (pin : LedgerLineage) := GrantOf role pin

variable {role : Role} {pin : LedgerLineage}

/-- Polymorphic source reading one page at the saved revision. The provider
owns the opaque marker, fixed upper bound, wrap policy and compare-and-set. -/
structure SourceOf (role : Role) (pin : LedgerLineage)
    (Op : Type := UInt64) (Claimant : Type := UInt64) (Descriptor : Type := String) where
  /-- Observe the cursor and its revision-specific advance operation. -/
  observe : IO WindowCursor
  /-- Read from the observed marker, returning the next marker when available. -/
  read : Option String → IO (Array (GrantOf role pin Op Claimant Descriptor) × Option String)

/-- Concrete wake source specialized to `UInt64` operations/claimants and `String` descriptors. -/
abbrev Source (role : Role) (pin : LedgerLineage) := SourceOf role pin

/-- Polymorphic variant of `considerWithLog`: start every visit before joining
using a configurable log sink. -/
def considerWithLogOf {Op Claimant Descriptor : Type} [ToString Op]
    (log : String → IO Unit) (visit : GrantOf role pin Op Claimant Descriptor → IO Unit)
    (rows : Array (GrantOf role pin Op Claimant Descriptor)) : IO Bool := do
  let tasks ← rows.mapM fun row => IO.asTask (prio := .dedicated) (visit row)
  let mut failed := false
  for (row, task) in rows.zip tasks do
    if let .error cause ← IO.wait task then
      failed := true
      let key := row.call.key
      let anchor := s!"{key.request}:{key.generation}:{row.call.operation}"
      log s!"hydra-scheduler: held {role.name} {anchor}: {cause}"
  return failed

/-- Start every visit before joining using a configurable log sink. An
unavailable worker does not prevent another grant on this page from being considered. -/
def considerWithLog (log : String → IO Unit) (visit : Grant role pin → IO Unit)
    (rows : Array (Grant role pin)) : IO Bool :=
  considerWithLogOf log visit rows

/-- Start every visit before joining. An unavailable worker does not
prevent another grant on this page from being considered. -/
def consider (visit : Grant role pin → IO Unit) (rows : Array (Grant role pin)) : IO Bool :=
  considerWithLog IO.eprintln visit rows

/-- Polymorphic variant of `runWithLog`. -/
def runWithLogOf {Op Claimant Descriptor : Type} [ToString Op]
    (log : String → IO Unit) (source : SourceOf role pin Op Claimant Descriptor)
    (visit : GrantOf role pin Op Claimant Descriptor → IO Unit)
    (verify : IO Unit) (once : Bool) : IO Unit :=
  WindowCursor.withPage source.observe source.read fun rows finish => do
    let failed ← considerWithLogOf log visit rows
    verify
    finish do
      if failed && once then
        throw (IO.userError s!"the {role.name} pass had unavailable observations")

/-- Recheck any additional role-specific binding after all joins, before
attempting to save the marker, using a configurable log sink. -/
def runWithLog (log : String → IO Unit) (source : Source role pin)
    (visit : Grant role pin → IO Unit) (verify : IO Unit) (once : Bool) : IO Unit :=
  runWithLogOf log source visit verify once

/-- Recheck any additional role-specific binding after all joins, before
attempting to save the marker. Report a one-shot failure after that attempt. -/
def run (source : Source role pin) (visit : Grant role pin → IO Unit)
    (verify : IO Unit) (once : Bool) : IO Unit :=
  WindowCursor.withPage source.observe source.read fun rows finish => do
    let failed ← consider visit rows
    verify
    finish do
      if failed && once then
        throw (IO.userError s!"the {role.name} pass had unavailable observations")

end Hydra.Controller.DurableQueue.HeldRound
