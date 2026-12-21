module

public import HydraQueuePostgres.RegistrationAdmission
public import HydraQueuePostgres.RegistrationAdmission.Enrollment
public import HydraQueuePostgres.RegistrationAdmission.Identity
public import HydraQueuePostgres.RegistrationAdmission.PlacementSet
public import HydraQueue.DurableQueue.RegistrationAdmission
public import HydraQueue.NamedEvaluationMaterialization.PlacementSet
public import HydraQueuePostgres.RegistrationPage.Cursor
public import HydraQueuePostgres.Enrollment
public import HydraAdmissionPostgres.GrantProposalJournal
public import HydraRegistry.JobsetRunRegistry.Allocation
public import HydraRegistryPostgres.JobsetRunRegistry
public import HydraRegistryPostgres.RealizationRegistration
public import HydraFoundationProof.WP
import all HydraCompletionPostgres.ResourceReserved
import all HydraQueuePostgres.RegistrationAdmission
import all HydraQueuePostgres.RegistrationAdmission.Enrollment
import all HydraQueue.DurableQueue.RegistrationAdmission
import all HydraQueuePostgres.Enrollment
import all HydraRegistryPostgres.JobsetRunRegistry
import all HydraRegistryPostgres.RealizationRegistration
import all HydraQueuePostgres.RegistrationPage.Cursor
import all HydraQueuePostgres.Cursor
import all HydraQueuePostgres.RegistrationAdmission.Identity
import all HydraQueuePostgres.RegistrationAdmission.PlacementSet
public import HydraQueueLaws.DurableQueue.RegistrationAdmission
public import HydraQueuePostgresLaws.Cursor
public import HydraQueuePostgresLaws.Enrollment
public import HydraQueuePostgresLaws.RegistrationPage

namespace Hydra.Controller.DurableQueue.PostgresAdmission

open Hydra.Completion Hydra.Completion.ResourceReservedPostgres Hydra.WP Std.WP

set_option experimental.vcgen true

local notation "Scope" => PostgresRegistration.Cursor.Scope
local notation "Tx" => Hydra.Sql.Postgres.Transaction
local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

section Top

/-- Each successful guarded transaction used the original roster
statement on a writable ledger connection. -/
public theorem executed {tx : Tx} {s : Scope} {sql ro a reply b}
    (ok : ledger tx s sql ro a = .ok reply b) :
    ∃ guarded, command s sql = .ok guarded ∧ tx guarded false a = .ok reply b := by
  apply Triple.of_ok ok
  unfold ledger
  vcgen
  exact ⟨_, by assumption, by grind⟩

/-- Even after reservation, the actual underlying grant result requires
the independent entry, original alternative and both authorization reads
in order. The source remains independently protected through commit. -/
public theorem granted {tx : Tx} {s : Scope} {read limit expected store}
    {call : Call} {a b result}
    (ok : ((port tx s read limit expected).guarded store).grant
      call.key call.operation call.request a = .ok result b) :
    ∃ item u offers v view w x, expected call = some item ∧ item.served s ∧
      PostgresEnrollment.lookup (atKey read call) call.key s.allocation a = .ok (some item.entry) u ∧
      item.entry.offers s.limits u = .ok offers v ∧ call.request.expected = none ∧
      (∃ p ∈ offers, p.id = item.id ∧ p.worker = item.worker ∧ p.operation = call.operation ∧
        p.claimant = call.request.claimant ∧ p.descriptor = call.request.descriptor) ∧
      s.binding.observe v = .ok view w ∧ s.binding.permitted view ∧
      s.binding.authorize w = .ok s.binding.expected x ∧
      store.grant call.key call.operation call.request x = .ok result b := by
  obtain ⟨x, checked, granted⟩ := RegistrationAdmission.Port.granted (call := call) ok
  cases found : expected call with
  | none =>
    exfalso; apply Triple.of_ok checked; simp only [port, found]; vcgen
  | some item =>
    have hchk : (PostgresEnrollment.check (atKey read call) s.binding s.limits
        item.entry item.id item.worker call s.allocation) a = .ok true x ∧ item.served s := by
      apply Triple.of_ok checked; simp only [port, found]; vcgen <;> grind
    obtain ⟨u, offers, v, view, w, lookup, alternatives, first, exactOffer, seen, permitted, auth⟩ :=
      PostgresEnrollment.checked hchk.1
    exact ⟨item, u, offers, v, view, w, x, rfl, hchk.2, lookup, alternatives, first,
      exactOffer, seen, permitted, auth, granted⟩

/-- Even a stopped pass may report failed attempts. Its setup nevertheless
reopened the original roster cursor, scoped journal and named store, and
used those handles for the shared pass. -/
public theorem opened {tx : Tx} {s : Scope} {read limit expected id planner observe a exit b}
    (ok : runOnce tx s read limit expected id planner observe a = .ok exit b) :
    ∃ u saved v journal w store x, s.binding.verify a = .ok () u ∧
      PostgresRegistration.Cursor.observe tx s u = .ok saved v ∧
      PostgresGrantProposalJournal.recoverWith (ledger tx s) (journalName s) v = .ok journal w ∧
      ResourceReservedPostgres.reopen (ledger tx s) s.pool s.limits s.pin.identity w = .ok store x ∧
      RegistrationAdmission.runOnce (port tx s read limit expected) journal store id planner observe x =
        .ok exit b := by
  apply Triple.of_ok ok
  unfold runOnce runPort
  vcgen
  exact ⟨_, _, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption, by grind⟩

end Top

namespace Enrollment

section Enrollment

open Lean (Json fromJson? toJson FromJson ToJson)

/-- A confirmed enrollment checked the supplied item and obtained the
writer's exact acknowledgement for that item. -/
public theorem retained {tx : Tx} {s : Scope} {read} {call : Call} {item a b}
    (ok : retain tx s read call item a = .ok () b) :
    ∃ sql u, insert s call item = .ok sql ∧
      (PostgresAdmission.port tx s read 1 (fun _ => some item)).check call a = .ok true u ∧
      ledger tx s sql false u = .ok "retained" b := by
  apply Triple.of_ok ok; unfold retain; vcgen; grind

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
  vcgen
  subst_vars
  rename_i u hrec _ hport
  cases item with
  | none =>
    exfalso
    apply Triple.of_ok hport
    simp only [PostgresAdmission.port]
    vcgen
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
  apply Triple.of_ok ok; unfold recover; vcgen
  subst_vars; rename_i _ hread h
  unfold parse at h
  split at h; · cases h
  split at h
  · rename_i text bytes
    cases valid : decode s call text with
    | error => rw [valid] at h; contradiction
    | ok => rw [valid] at h; cases h; exact ⟨_, text, by grind, bytes, valid⟩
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

end Enrollment

end Enrollment

namespace Identity

section Identity

/-- A successful reply uses the exact retained value in the point comparison. -/
public theorem enrollment_checked {source writer : Tx} {c : Config} {call s item t}
    (ok : checkedEnrollment source writer c call s = .ok (some item) t) :
    let roster := scope source writer c
    ∃ u, Enrollment.recover (ledger writer roster) roster call s = .ok (some item) u ∧
      (PostgresAdmission.port (ledger writer roster) roster (read source c) 1 (fun _ => some item)).check call u =
        .ok true t := by
  apply Triple.of_ok ok
  unfold checkedEnrollment
  vcgen
  all_goals try (exfalso; grind)
  rename_i htrue h2 h3
  cases htrue
  cases h2
  cases h3
  exact ⟨_, by assumption, by assumption⟩

/-- Successful reads execute the guarded source statement on a read-only
transaction. Physical attachment of that connection remains external. -/
public theorem executed {tx : Tx} {c : Config} {sql a reply b}
    (ok : read tx c sql a = .ok reply b) :
    ∃ guarded, command c sql = .ok guarded ∧ tx guarded true a = .ok reply b := by
  apply Triple.of_ok ok
  unfold read
  vcgen
  exact ⟨_, by assumption, by grind⟩

/-- A successful reverse check issued the exact roster comparison on
the ledger connection. The response names no worker activation. -/
public theorem authorized {source writer : Tx} {c : Config} {a b reply}
    (ok : (scope source writer c).binding.authorize a = .ok reply b) :
    reply = ⟨c.origin, none⟩ ∧ ∃ guarded,
      ledgerCommand (scope source writer c) "SELECT 'authorized'" = .ok guarded ∧
      writer guarded true a = .ok "authorized" b := by
  apply Triple.of_ok ok
  unfold scope roster ledger expected
  dsimp only
  vcgen
  all_goals try (exfalso; grind)
  · grind
  · exact ⟨_, by assumption, by grind⟩

/-- A returned enrollment requires a guarded query for its role. -/
public theorem point {source : Tx} {c : Config} {call : Call} {a row b}
    (ok : PostgresEnrollment.lookup (atKey (read source c) call) call.key c.allocation a = .ok (some row) b) :
    ∃ sql guarded answer u, command c sql = .ok guarded ∧ source guarded true a = .ok answer u := by
  apply Triple.of_ok ok; unfold PostgresEnrollment.lookup; vcgen
  all_goals try (exfalso; grind)
  · have eval : isEvaluationRequest call.key.request = true := by assumption
    have hby : ∃ res u, PostgresJobsetRunRegistry.byInvocationUsing (atKey (read source c) call)
        call.key.request c.allocation a = .ok res u := ⟨_, _, by assumption⟩
    obtain ⟨_, _, hby⟩ := hby
    apply Triple.of_ok hby; unfold PostgresJobsetRunRegistry.byInvocationUsing; vcgen
    rename_i answer u hran _ _ _ _ _
    simp only [atKey, eval, ↓reduceIte] at hran
    obtain ⟨guarded, formed, done⟩ := executed hran
    exact ⟨_, guarded, answer, u, formed, done⟩
  · have sel : ¬isEvaluationRequest call.key.request = true := by assumption
    rename_i hres _ hby hmap hb
    cases hb; unfold PostgresRealizationRegistration.byKeyUsing at hby
    split at hby
    · exfalso; apply Triple.of_ok hby; vcgen; rename_i hnone _; rw [← hnone] at hmap; cases hmap
    · dsimp only at hby
      obtain ⟨answer, u, hran, _⟩ := EIO.bind_ok hby
      simp only [atKey, sel] at hran
      obtain ⟨guarded, formed, done⟩ := executed hran
      exact ⟨_, guarded, answer, u, formed, done⟩

/-- A returned grant used a retained entry, a guarded point read and
then the independent source and ledger checks. The two writers must
preserve their bindings through the underlying grant. -/
public theorem granted {source writer : Tx} {c : Config} {limit store} {call : Call} {a b result}
    (ok : ((port source writer c limit).guarded store).grant
      call.key call.operation call.request a = .ok result b) :
    ∃ item u v sql guarded answer t w x y,
      recover source writer c call a = .ok (some item) u ∧
      PostgresEnrollment.lookup (atKey (read source c) call) call.key c.allocation u = .ok (some item.entry) v ∧
      command c sql = .ok guarded ∧ source guarded true u = .ok answer t ∧
      read source c "SELECT 'verified'" w = .ok "verified" x ∧
      (scope source writer c).binding.authorize x = .ok ⟨c.origin, none⟩ y ∧
      store.grant call.key call.operation call.request y = .ok result b := by
  unfold port at ok
  obtain ⟨entry, u, saved, effect⟩ := Enrollment.granted (call := call) ok
  have hsaved : recover source writer c call a = .ok (some entry) u := by
    unfold recover withScope
    change ((pure (⟨source, writer, c⟩ : Context) : IO _) >>= fun ctx =>
      Enrollment.recover (ledger ctx.writer (scope ctx.source ctx.writer ctx.config))
        (scope ctx.source ctx.writer ctx.config) call) a = .ok (some entry) u
    apply Triple.ok_of; vcgen <;> grind
  obtain ⟨item, v, _, w, view, x, z, same, _, lookup, _, _, _, seen, _, auth, sent⟩ :=
    PostgresAdmission.granted (call := call) effect
  obtain ⟨sql, guarded, answer, t, formed, ran⟩ := point lookup
  cases same; unfold scope roster observe at seen; dsimp only at seen
  apply Triple.of_ok seen; vcgen
  rename_i reply u' hread heq _ _
  cases beq_iff_eq.mp heq
  cases (by assumption : u' = x)
  exact ⟨_, _, _, _, _, _, _, _, _, _, hsaved, lookup, formed, ran, hread, auth, sent⟩

end Identity

end Identity

namespace Enrollment

section PlacementSet

open NamedEvaluationMaterialization
open RealizationHandoff (SelectedIntent)

local notation "Input" => PlacementSet.Discovery.Input

/-- The operation group and the exact transaction accepted by its writer. -/
public def RetainedGroup (tx : Tx) (c : Identity.Config) (r : Rule) (item : SelectedIntent)
    (key : Key) (rows : Fin r.placements.size → Input) (u v : World) : Prop :=
    let s := Identity.scope tx tx c .managedWarm
    ∃ d : PlacementSet.Discovery r c.limits item item, ∃ a sql,
      PostgresEnrollment.lookup (Identity.read tx c) key none u = .ok (some (.realization item)) a ∧
      PlacementSet.discover r c.limits item item = .ok d ∧ d.inputs key = .ok rows ∧
      (groupStatement s r item key rows >>= Identity.command c) = .ok sql ∧
      ledger (Identity.ledger tx s) s sql false a = .ok "retained" v

/-- A reported success ties the complete input function to the registered
intent observed at the supplied key and to the reply of the guarded writer.
SQL execution and durability are assumptions on that writer. -/
public theorem retainedGroup {tx : Tx} {c : Identity.Config} {r : Rule} {item key rows u v}
    (ok : retainRegistered tx c r item key u = .ok rows v) :
    RetainedGroup tx c r item key rows u v := by
  unfold RetainedGroup
  apply Triple.of_ok ok
  unfold retainRegistered
  vcgen
  let disc : PlacementSet.Discovery r c.limits item _ := by assumption
  have heq := disc.exact
  cases heq
  subst_vars
  exact ⟨_, _, _, by assumption, by assumption, by assumption, by assumption, by grind⟩

end PlacementSet

end Enrollment

end Hydra.Controller.DurableQueue.PostgresAdmission
