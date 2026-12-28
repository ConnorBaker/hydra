module

public import HydraCompletionApi.EvidencedCompletion
import HydraCompletionApi.AuthorizedCompletion
import HydraCompletionApi.GrantRecovery
import HydraCompletionApi.Completion

/-! A native worker sees one evidenced history through its read and
resolution interfaces. Check the decision projection independently of
physical retirement, retries of the surrounding protocol and transport. -/

namespace Hydra.Agent.ExecutionAuthority.CompletionHistory

open Hydra.Completion

/-- The decision projection of one native worker authority. -/
public abbrev Ledger := GrantRecovery.State UInt64 UInt64 String (Evidenced.Decision ByteArray)

/-- A terminal read alone cannot identify the writer. After takeover the
winning assignment can deposit arbitrary bytes, including a receipt that
names the loser, while the loser's own exact guarded retry stays stale. -/
public theorem unchecked_writer (bytes : ByteArray) :
    let k : Key := ⟨0, 0⟩
    let original := (((GrantRecovery.State.empty : Ledger).reserve k).grant k 0 ⟨4, none, "A"⟩).2
    let next := (original.grant k 1 ⟨4, some 0, "B"⟩).2
    let accepted := next.resolve k 4 1 (.succeeded bytes)
    accepted.1 = .committed ∧ accepted.2.read k = .terminal (.succeeded bytes) ∧
      (accepted.2.resolve k 4 0 (.succeeded bytes)).1 = .stale := by
  intro k original next accepted
  simp [accepted, next, original, k, GrantRecovery.State.resolve, GrantRecovery.State.currentRecord,
    GrantRecovery.State.grant, GrantRecovery.State.remember, GrantRecovery.State.reserve,
    GrantRecovery.State.empty, Authorized.State.assign, Authorized.State.reserve,
    Authorized.State.empty, Authorized.State.resolve, Semantics.WithReceipts.updateKey,
    GrantRecovery.State.read, Authorized.State.read, Authorized.State.history, History.read,
    Authorized.Entry.observe]

end Hydra.Agent.ExecutionAuthority.CompletionHistory
