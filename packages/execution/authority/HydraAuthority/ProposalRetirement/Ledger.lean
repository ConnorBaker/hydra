module

public import HydraAuthority.ProposalRetirement
public import HydraCompletionApi.Reserved

namespace Hydra.ProposalRetirement

/-- An exact first-grant operation in a unit-slot pool. -/
public abbrev Call := Hydra.GrantProposal.Call UInt64 UInt64 String

/-- One protected reservation history for a pool and all its grant writers.
A provider must serialize retirement with comparison at the generation and
operation key, retaining the full request binding over the replay interval.
A successful retirement fences every writer, including previously opened
handles. It preserves assignments and holds. An I/O error may hide a commit.
The caller supplies current authorization for fresh effects. -/
public structure Ledger where
  /-- Dispatch, completion and settlement in that same reservation history. -/
  pool : Hydra.Completion.ReservedStore
  /-- Observe a comparison, retirement or binding conflict. Absence gives no fence. -/
  observe : Call → IO (Option Observation)
  /-- Replay an existing decision before checking permission for a fresh retirement.
  Declining a fresh retirement records no decision. -/
  retire : (call : Call) → (permitted : Bool) → IO Retirement
  /-- Check retirement and perform any fresh grant comparison and charge atomically.
  A capacity refusal leaves the operation available for a later attempt. -/
  submit : Call → IO Submission

end Hydra.ProposalRetirement
