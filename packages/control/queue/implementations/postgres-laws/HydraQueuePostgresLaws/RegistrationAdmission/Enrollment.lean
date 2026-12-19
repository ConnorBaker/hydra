module

public import HydraQueuePostgres.RegistrationAdmission.Enrollment
public import HydraQueuePostgres.RegistrationAdmission
import all HydraQueuePostgres.RegistrationAdmission
import all HydraQueue.DurableQueue.RegistrationAdmission
import all HydraCompletionPostgres.ResourceReserved
import HydraFoundationProof.WP
import all HydraQueuePostgres.RegistrationAdmission.Enrollment
public import HydraQueueLaws.DurableQueue.RegistrationAdmission
public import HydraQueuePostgresLaws.RegistrationAdmission

namespace Hydra.Controller.DurableQueue.PostgresAdmission.Enrollment

open Hydra.Completion Hydra.Completion.ResourceReservedPostgres Hydra.WP Std.WP

open Lean (Json fromJson? toJson FromJson ToJson)

local notation "Scope" => PostgresRegistration.Cursor.Scope

local notation "Tx" => Hydra.Sql.Postgres.Transaction

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

/-- A confirmed enrollment checked the supplied item and obtained the
writer's exact acknowledgement for that item. -/
public theorem retained {tx : Tx} {s : Scope} {read} {call : Call} {item a b}
    (ok : retain tx s read call item a = .ok () b) :
    ∃ sql u, insert s call item = .ok sql ∧
      (PostgresAdmission.port tx s read 1 (fun _ => some item)).check call a = .ok true u ∧
      ledger tx s sql false u = .ok "retained" b := by
  apply Triple.of_ok ok
  unfold retain
  set_option experimental.vcgen true in vcgen
  grind

/-- Every issued insertion checks that the proposed row decodes to the
same expectation before reaching the writer. -/
public theorem representable {s : Scope} {call : Call} {item sql}
    (ok : insert s call item = .ok sql) :
    (decode s call (encode s call item)).toOption = some item := by
  unfold insert at ok
  dsimp only at ok
  split at ok
  · assumption
  · contradiction

/-- Under exact comparison of a retained encoding, a second insert at
this address can only replay the original expectation. -/
public theorem unique {s : Scope} {call : Call} {left right x y}
    (first : insert s call left = .ok x) (second : insert s call right = .ok y)
    (same : encode s call left = encode s call right) : left = right := by
  have h := representable first
  rw [same, representable second] at h
  exact Option.some.inj h.symm

/-- A successful check used a retained entry followed by a successful
point comparison of precisely that entry. -/
public theorem compared {tx : Tx} {s : Scope} {read limit} {call : Call} {a b}
    (ok : (port tx s read limit).check call a = .ok true b) :
    ∃ item u, recover tx s call a = .ok (some item) u ∧
      (PostgresAdmission.port tx s read limit (fun _ => some item)).check call u = .ok true b := by
  apply Triple.of_ok ok
  simp only [port]
  set_option experimental.vcgen true in vcgen
  subst_vars
  rename_i u hrec _ hport
  cases item with
  | none =>
    exfalso
    apply Triple.of_ok hport
    simp only [PostgresAdmission.port]
    set_option experimental.vcgen true in vcgen
  | some val =>
    exact ⟨val, u, hrec, hport⟩

/-- The recheck after reservation recovers the original expectation.
The same lookup and authorization theorem for external expectations
then applies to the exact returned grant. -/
public theorem granted {tx : Tx} {s : Scope} {read limit store} {call : Call} {a b result}
    (ok : ((port tx s read limit).guarded store).grant
      call.key call.operation call.request a = .ok result b) :
    ∃ item u, recover tx s call a = .ok (some item) u ∧
      ((PostgresAdmission.port tx s read limit (fun _ => some item)).guarded store).grant
        call.key call.operation call.request u = .ok result b := by
  obtain ⟨v, check, sent⟩ := RegistrationAdmission.Port.granted (call := call) ok
  obtain ⟨item, u, saved, checked⟩ := compared check
  refine ⟨item, u, saved, ?_⟩
  unfold RegistrationAdmission.Port.guarded RegistrationAdmission.Port.guardedUsing
    RegistrationAdmission.guardGrant
  dsimp only
  rw [EIO.bind_of_ok _ checked]
  exact sent

/-- Recovery of an entry requires a successful read at this address
and the exact decoding of its returned bytes. -/
public theorem recovered {tx : Tx} {s : Scope} {call : Call} {a b item}
    (ok : recover tx s call a = .ok (some item) b) :
    ∃ reply text, ledger tx s (statement s call) true a = .ok reply b ∧
      (Sql.decodeBlob reply >>= String.fromUTF8?) = some text ∧ decode s call text = .ok item := by
  apply Triple.of_ok ok
  unfold recover
  set_option experimental.vcgen true in vcgen
  subst_vars
  rename_i reply hread h
  unfold parse at h
  split at h
  · cases h
  split at h
  · rename_i text bytes
    cases valid : decode s call text with
    | error err => rw [valid] at h; contradiction
    | ok entry =>
      rw [valid] at h
      cases h
      exact ⟨_, text, by grind, bytes, valid⟩
  · contradiction

/-- Given a faithful read of the bytes protected at insertion, even a
retry on a later page must use the same original entry for its grant. -/
public theorem original {tx : Tx} {s : Scope} {read limit store} {call : Call}
    {a b result item capture source start finish}
    (savedItem : retain capture s source call item start = .ok () finish)
    (protectedRead : ∀ reply u, ledger tx s (statement s call) true a = .ok reply u →
      (Sql.decodeBlob reply >>= String.fromUTF8?) = some (encode s call item))
    (ok : ((port tx s read limit).guarded store).grant
      call.key call.operation call.request a = .ok result b) :
    ∃ u, ((PostgresAdmission.port tx s read limit (fun _ => some item)).guarded store).grant
      call.key call.operation call.request u = .ok result b := by
  obtain ⟨current, u, saved, effect⟩ := granted (call := call) ok
  obtain ⟨reply, text, read, bytes, parsed⟩ := recovered saved
  rw [protectedRead _ _ read] at bytes
  cases bytes
  obtain ⟨_, _, issued, _, _⟩ := retained savedItem
  have h := representable issued
  rw [parsed] at h
  cases h
  exact ⟨u, effect⟩

end Hydra.Controller.DurableQueue.PostgresAdmission.Enrollment
