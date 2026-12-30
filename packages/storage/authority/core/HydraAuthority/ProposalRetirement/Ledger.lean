module

public import HydraAuthority.ProposalRetirement
public import HydraCompletionApi.Reserved

namespace Hydra.ProposalRetirement

/-- An exact grant operation in a reservation pool. -/
public abbrev CallOf (Op Claimant Descriptor : Type) :=
  Hydra.GrantProposal.Call Op Claimant Descriptor

/-- An exact grant operation in a reservation pool. -/
public abbrev Call := CallOf UInt64 UInt64 String

/-- One protected reservation history for a pool and all its grant writers.
A provider must serialize retirement with comparison at the generation and
operation key, retaining the full request binding over the replay interval.
A successful retirement fences every writer, including previously opened
handles. It preserves assignments and holds. An I/O error may hide a commit.
The caller supplies current authorization for fresh effects. -/
public structure LedgerOf (Op Claimant Descriptor : Type)
    (Decision : Type := Hydra.Completion.Outcome)
    (Read : Type := Hydra.Completion.Observation) where
  /-- Dispatch, completion and settlement in that same reservation history. -/
  pool : Hydra.Completion.ReservedStore Op Claimant Descriptor Decision Read
  /-- Observe a comparison, retirement or binding conflict. Absence gives no fence. -/
  observe : CallOf Op Claimant Descriptor → IO (Option Observation)
  /-- Replay an existing decision before checking permission for a fresh retirement.
  Declining a fresh retirement records no decision. -/
  retire : (call : CallOf Op Claimant Descriptor) → (permitted : Bool) → IO Retirement
  /-- Check retirement and perform any fresh grant comparison and charge atomically.
  A capacity refusal leaves the operation available for a later attempt. -/
  submit : CallOf Op Claimant Descriptor → IO Submission

/-- Concrete unit-slot or named reservation ledger using `UInt64` operations/claimants and `String` descriptors. -/
public abbrev Ledger := LedgerOf UInt64 UInt64 String

end Hydra.ProposalRetirement
