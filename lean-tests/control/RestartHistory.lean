module

import all HydraSystemLaws.Execution.DatabaseFailover
import all HydraFoundationAlgebras.FencedCell

/-! Only the reservation is protected when the reply gate closes. The old writer
commits without answering. The successor must read and replay the same decision.
These are concrete observations for the offline verifier, not a physical fence. -/

open Hydra.Completion Hydra.Persistence Hydra.Persistence.Failover
open Hydra.Completion.Promotion (Position)
open Hydra.ConcurrentGrants (Invocation)

private def old : Writer := ⟨"jobs", ⟨"db-a", 4⟩, "a"⟩
private def fresh : Writer := ⟨"jobs", ⟨"db-b", 5⟩, "b"⟩
private def stop : Position := ⟨"db", 12⟩
private def active : Position := ⟨"db", 20⟩
private def current : Position := ⟨"db", 22⟩
private def request : Promotion.Request :=
  ⟨"move", "jobs", ⟨"db-a", 4⟩, ⟨"db-b", 5⟩, ⟨"db", 10⟩⟩
private def receipt : Promotion.Receipt :=
  ⟨request, ⟨request, request.watermark⟩, ⟨request, .standby, stop⟩, ⟨request, .writer, active⟩⟩
private def promotion := (Promotion.verify receipt).get (by decide)

private def k : Key := ⟨7, 1⟩
private def won : Observation := .terminal .succeeded
private def gate : Image := ⟨old, request.watermark, [(k, .pending)]⟩
private def saved : Transaction :=
  ⟨old, ⟨0, .reserve k, some (9, .reserved)⟩, .unknown, .reserved, .pending⟩
private def lost : Transaction :=
  ⟨old, ⟨2, .resolve k .succeeded, none⟩, .pending, .resolved .committed, won⟩
private def transfer : Transfer :=
  ⟨[saved, lost], ⟨old, stop, [(k, won)]⟩, ⟨fresh, active, [(k, won)]⟩,
   [⟨fresh, ⟨5, .read k, some (6, .observed won)⟩, won, .observed won, won⟩,
    ⟨fresh, ⟨7, .resolve k .succeeded, some (8, .resolved .alreadyCommitted)⟩,
      won, .resolved .alreadyCommitted, won⟩], ⟨fresh, current, [(k, won)]⟩⟩

-- Caller positions, not journal offsets. The reserve takes effect at 1, but its answer
-- arrives at 9, after the successor answered both new calls.
private def readBack : Invocation Call Reply := ⟨5, .read k, some (6, .observed won)⟩
private def clients : Serial :=
  ⟨[⟨0, .reserve k, some (9, .reserved)⟩, ⟨2, .resolve k .succeeded, none⟩],
   [readBack, ⟨7, .resolve k .succeeded, some (8, .resolved .alreadyCommitted)⟩], Nat.succ, 4⟩
private def source : Hydra.AuthorityHandoff.State Call :=
  ⟨⟨⟨4, [.reserve k, .resolve k .succeeded]⟩, [.reserve k], ⟨[.resolve k .succeeded], rfl⟩⟩, .draining⟩

private theorem stopped : transfer.checkStopped promotion old fresh stop current gate [saved] := by decide
private theorem callerAudit : clients.check transfer := by decide

private theorem restart :
    (replay source.authority.protectedLog).read k = .pending ∧
    transfer.Writers promotion old fresh stop current ∧
    ∃ after, transfer.Recovered source old fresh (clients.earlier ++ clients.later) after ∧
      after.authority.protectedLog = [.reserve k, .resolve k .succeeded, .read k, .resolve k .succeeded] ∧
      after.route = some 5 ∧ ¬ after.CanUse 4 ∧
      let rows := replay after.authority.protectedLog
      rows.read k = .terminal .succeeded ∧
      Sql.basic .postgres rows (.resolve k .succeeded) = (.resolved .alreadyCommitted, rows) ∧
      Sql.basic .postgres rows (.resolve k .failed) = (.resolved .conflict, rows) := by
  obtain ⟨atGate, _, ok⟩ := Transfer.stopped_images stopped
  obtain ⟨first, last, distinct, started, later⟩ := Serial.cuts callerAudit
  obtain ⟨after, recovered⟩ :=
    Transfer.historyAt (before := source) ok first last distinct started later rfl rfl rfl
  have commit := Transfer.retry_at_stop ok (tx := lost) (by decide) (.commit k .succeeded)
  have exposed :=
    recovered.resolutions.1 (i := readBack) (by decide) (time := 6) rfl (.read k .succeeded)
  refine ⟨congrFun atGate.symm k, Transfer.writersAt ok, after, recovered, recovered.protectedLog,
    recovered.route, (recovered.future after .refl).1, ?_⟩
  rw [← recovered.reopened]
  exact ⟨commit.1, commit.2 .succeeded, exposed.2.2 .failed⟩

-- Omitting the replay changes no image, but loses a delivered result.
private theorem missingReplay :
    let short := {transfer with later := transfer.later.take 1}
    short.checkStopped promotion old fresh stop current gate [saved] ∧
      clients.check short = false := by decide

-- The same calls, rows and route cannot excuse a different committing writer.
private theorem substitutedCommit :
    let other := {transfer with earlier := [saved, {lost with writer.incarnation := "c"}]}
    clients.check other ∧
      other.checkStopped promotion old fresh stop current gate [saved] = false := by decide
