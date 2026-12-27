module

/-! Pure crash-recoverable two-phase ticketed handoff algebra unifying
`Delivery.deliverM`/`repairM`, `repairTransferredWinner`, `Promotion.runM`,
`ManagedPublication.run`, and `NamedDelivery.Command.{start,retry}`. -/

namespace Hydra.Semantics.TicketedHandoff

/-- Durable state observed for one ticketed handoff key. -/
public inductive State (Ticket Receipt : Type) where
  | settled (receipt : Receipt)
  | pending (ticket : Ticket)
  | idle
  deriving DecidableEq, Repr

/-- Terminal outcome of one `stepM` attempt. -/
public inductive Outcome (Receipt : Type) where
  | replayed (receipt : Receipt)
  | committed (receipt : Receipt)
  | nothingToDo
  | conflict (detail : String)
  deriving DecidableEq, Repr

/-- Durable store projection for one crash-recoverable handoff key. -/
public structure Port (m : Type → Type) (Ticket Evidence Receipt : Type) where
  inspect : m (State Ticket Receipt)
  stage : Ticket → m (Except String Unit)
  commit : Ticket → Evidence → m (Except String Receipt)

/-- Canonical 4-step handoff (`replayed < resumePending < liveStage → effect → commit`).
On crash recovery, an already-persisted `.pending t` bypasses `mintTicket` and
resumes directly at `runEffect t`. -/
public def stepM {m : Type → Type} [Monad m] {Ticket Evidence Receipt : Type}
    (port : Port m Ticket Evidence Receipt)
    (mintTicket : m (Option Ticket))
    (runEffect : Ticket → m Evidence) : m (Outcome Receipt) := do
  match ← port.inspect with
  | .settled r => return .replayed r
  | .pending t =>
    let ev ← runEffect t
    match ← port.commit t ev with
    | .ok r => return .committed r
    | .error e => return .conflict e
  | .idle =>
    let some t ← mintTicket | return .nothingToDo
    match ← port.stage t with
    | .error e => return .conflict e
    | .ok () =>
      let ev ← runEffect t
      match ← port.commit t ev with
      | .ok r => return .committed r
      | .error e => return .conflict e

end Hydra.Semantics.TicketedHandoff
