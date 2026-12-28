module

public import HydraNotificationsPostgres.Postgres
public import HydraNotificationsJson.Recovery
public import HydraNotificationsJsonLaws.Recovery
import all HydraNotificationsJsonLaws.Recovery
import all HydraNotificationsPostgres.Postgres
import all HydraNotifications.Notifications

namespace Hydra.Controller.Notifications.Postgres

open Lean (ToJson FromJson)
open JournalJson Hydra.Semantics

/-- No intervening commit can change the target of the conditional write. -/
public theorem Locked.stable {hash : String → Int} {key : String} {snapshot before : Raw}
    (lock : Locked hash key snapshot before) : snapshot key = before key := by
  induction lock with
  | start => rfl
  | peer _ other _ ih =>
    have diff : key ≠ _ := fun eq => other (congrArg _ eq.symm)
    simp [TwoStageLedger.Keyed.updateEntry, diff, ih]

/-- The post-lock READ COMMITTED snapshot suffices for both reply and table. -/
public theorem Mutation.refines (op : Mutation) {hash : String → Int} {snapshot before : Raw}
    (lock : Locked hash op.row.id snapshot before) :
    op.answer snapshot = RawSql.encodeTag (op.change before).1 ∧ op.commit snapshot before = (op.change before).2 := by
  have stable := lock.stable; obtain ⟨row, evidence⟩ := op; dsimp only at stable
  cases found : before row.id with
  | none => cases evidence <;> simp [answer, fallback, commit, written, change, stable, found,
      TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.State.acknowledge, RawSql.encodeTag]
  | some entry =>
    obtain ⟨binding, prior⟩ := entry
    by_cases same : binding = row.binding
    · subst binding
      cases evidence <;> cases prior <;> simp [answer, fallback, commit, written, change, stable, found,
        TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.State.acknowledge, RawSql.encodeTag]
      split <;> simp_all
    · cases evidence <;> simp [answer, fallback, commit, written, change, stable, found,
        TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.State.acknowledge, same, RawSql.encodeTag]

/-- The raw result remains fixed even if the client loses the reply. -/
public theorem Committed.effect {op : Mutation} {before after : Raw} {answer : String}
    (done : Committed op before after answer) :
    answer = RawSql.encodeTag (op.change before).1 ∧ after = (op.change before).2 :=
  let ⟨_, _, lock, h1, h2⟩ := done.transaction; h1 ▸ h2 ▸ op.refines lock

/-- Lifting the committed effect to its own encoded scope preserves all other scopes. -/
public theorem Committed.scoped {op : Mutation} {scope : String} {table : String → Raw}
    {after : Raw} {answer : String}
    (done : Committed op (table (encodeScope scope)) after answer) (other : String)
    (different : encodeScope other ≠ encodeScope scope) :
    Function.update table (encodeScope scope) after (encodeScope other) = table (encodeScope other) ∧
    Function.update table (encodeScope scope) after (encodeScope scope) =
      (op.change (table (encodeScope scope))).2 :=
  ⟨Function.update_of_ne different _ _, (Function.update_self ..).trans done.effect.2⟩

variable {I D P R : Type}
  [ToJson I] [FromJson I] [ToJson D] [FromJson D]
  [ToJson P] [FromJson P] [ToJson R] [FromJson R]

/-- Raw SQL operations backing a PostgreSQL notification store. -/
public def ops (history : History) (scope : String) : RawSql.Ops I D P R :=
  -- Specify the individual calls independently of the adapter wiring. The
  -- generic refinement below must reduce to these exact SQL commands.
  { (backend history scope).ops with
    separator := ":"
    recordOp row := history.run (Mutation.sql ⟨encodeRow row, none⟩ scope)
    acknowledgeOp row receipt := history.run (Mutation.sql ⟨encodeRow row, some (encode receipt)⟩ scope)
    lookupOp id := history.run (readKey scope (encode id))
    pendingOp := history.run (readScope scope) }

variable [DecidableEq I] [DecidableEq D] [DecidableEq P] [DecidableEq R]

/-- Under canonical codecs, `History.store` refines its raw SQL operations. -/
public theorem refines (history : History) (scope : String) :
    RawSql.Refines (history.store scope : Store I D P R) (ops history scope) :=
  RawSql.storeOf_refines (backend history scope)

end Hydra.Controller.Notifications.Postgres
