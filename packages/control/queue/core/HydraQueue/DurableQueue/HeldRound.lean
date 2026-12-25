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

/-- A wake observation for this role and ledger. The original comparison
and its assignment travel together. Dispatch still needs authorization. -/
structure Grant (role : Role) (pin : LedgerLineage) where
  /-- The full request, operation and comparison inputs. -/
  call : Hydra.GrantProposal.Call UInt64 UInt64 String
  /-- The assignment retained by that exact comparison. -/
  assignment : Authorized.Assignment

variable {role : Role} {pin : LedgerLineage}

/-- Read one page at the saved revision. The provider owns the opaque
marker, fixed upper bound, wrap policy and compare-and-set. -/
structure Source (role : Role) (pin : LedgerLineage) where
  /-- Observe the cursor and its revision-specific advance operation. -/
  observe : IO WindowCursor
  /-- Read from the observed marker, returning the next marker when available. -/
  read : Option String → IO (Array (Grant role pin) × Option String)

/-- Start every visit before joining using a configurable log sink. An
unavailable worker does not prevent another grant on this page from being considered. -/
def considerWithLog (log : String → IO Unit) (visit : Grant role pin → IO Unit)
    (rows : Array (Grant role pin)) : IO Bool := do
  let tasks ← rows.mapM fun row => IO.asTask (prio := .dedicated) (visit row)
  let mut failed := false
  for (row, task) in rows.zip tasks do
    if let .error cause ← IO.wait task then
      failed := true
      let key := row.call.key
      let anchor := s!"{key.request}:{key.generation}:{row.call.operation}"
      log s!"hydra-scheduler: held {role.name} {anchor}: {cause}"
  return failed

/-- Start every visit before joining. An unavailable worker does not
prevent another grant on this page from being considered. -/
def consider (visit : Grant role pin → IO Unit) (rows : Array (Grant role pin)) : IO Bool :=
  considerWithLog IO.eprintln visit rows

/-- Recheck any additional role-specific binding after all joins, before
attempting to save the marker, using a configurable log sink. -/
def runWithLog (log : String → IO Unit) (source : Source role pin)
    (visit : Grant role pin → IO Unit) (verify : IO Unit) (once : Bool) : IO Unit :=
  WindowCursor.withPage source.observe source.read fun rows finish => do
    let failed ← considerWithLog log visit rows
    verify
    finish do
      if failed && once then
        throw (IO.userError s!"the {role.name} pass had unavailable observations")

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
