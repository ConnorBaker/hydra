module

public import HydraFoundationProof.WP
import HydraFoundation.Config
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic
public import HydraDirectorySession.Protocol.ExecutorRegistration
public import HydraDirectoryScheduler.ExecutorDirectory.Command
public import HydraDirectoryScheduler.ExecutorDirectory.Admission.Config
public import HydraDirectoryPostgres.ExecutorDirectory.Refresh
public import HydraDirectoryPostgres.ExecutorDirectory
import all HydraDirectoryScheduler.ExecutorDirectory.Command
import all HydraDirectoryPostgres.ExecutorDirectory
import all HydraDirectoryPostgres.ExecutorDirectory.Refresh
import all HydraQueue.Directory.ExecutorDirectory
import all HydraDirectorySession.Protocol.ExecutorRegistration
public import HydraDirectoryLaws.ExecutorDirectory
public import HydraQueueLaws.Directory.ExecutorDirectory

/-! From a successful scheduler directory registration and postgres refresh
to the exact role comparison. -/

namespace Hydra.Controller.ExecutorDirectory.Postgres

open Hydra.Sql.Postgres (Transaction)
open Hydra.Agent (WorkerInstance)
open Hydra.WP Std.WP

section
set_option experimental.vcgen true

/-- A positive comparison obtained the affirmative writer response to this
exact role, revision, instance and endpoint statement. -/
public theorem refreshed {execute id claimant expected worker address s t}
    (ok : refresh execute id claimant expected worker address s = .ok true t) :
    ∃ sql u, refreshStatement id claimant expected worker address s = .ok sql u ∧
      execute sql false u = .ok "t" t := by
  apply Triple.of_ok ok; unfold refresh; vcgen; grind

end

end Hydra.Controller.ExecutorDirectory.Postgres

namespace Hydra.Controller.ExecutorDirectory.Command

open Lean (Json fromJson?)
open Hydra.Protocol.ExecutorRegistration
open Hydra.Agent (WorkerInstance)
open Hydra.GrantProposal (Call)
open Hydra.WP Std.WP

section
set_option experimental.vcgen true

private theorem parsed {queue : Json} {role : Role} {instanceName host port : String}
    {command : Change Address}
    (ok : parseChange queue role ["register", instanceName, host, port] = .ok command) :
    ∃ worker n fixed,
      WorkerInstance.parse instanceName = .ok worker ∧ number port = .ok n ∧
      Admission.roster queue = .ok fixed ∧ fixed[role]? = some (⟨host, n⟩ : Address) ∧
      command = .register worker ⟨host, n⟩ := by
  simp only [parseChange] at ok
  cases hW : WorkerInstance.parse instanceName <;> simp only [hW, Bind.bind, Except.bind] at ok
  · cases ok
  cases hP : number port <;> simp only [hP] at ok
  · cases ok
  cases hR : Admission.roster queue <;> simp only [hR] at ok
  · cases ok
  split at ok <;> cases ok
  exact ⟨_, _, _, rfl, rfl, rfl, eq_of_beq ‹_›, rfl⟩

/-- The information consumed by the operator before updating the role. -/
public structure Registration where
  current : Snapshot Address
  role : Role
  worker : WorkerInstance
  address : Address
  fixed : Std.HashMap Role Address

public def Registration.request (r : Registration) : Request Address :=
  ⟨r.current.identity, r.role, r.current.revision r.role, .register r.worker r.address⟩

/-- Parse the saved observation, compare it with the live role and
submit exactly that revision. The comparison does not lock the read. -/
public def Registration.Checked (r : Registration) (queue : Json) (provider : Provider Address)
    (path : System.FilePath) (instanceName host port : String) (s t : World) : Prop :=
  ∃ saved u, readJson path s = .ok saved u ∧
    (saved.getObjValAs? (List String) "role" >>= parseRole) = .ok r.role ∧
    WorkerInstance.parse instanceName = .ok r.worker ∧ number port = .ok r.address.port ∧
    host = r.address.host ∧ Admission.roster queue = .ok r.fixed ∧
    r.fixed[r.role]? = some r.address ∧ provider.read u = .ok r.current t ∧
    (saved == observation r.current r.role) = true

variable {s t : World} {provider : Provider Address} {queue : Json}
  {path : System.FilePath} {instanceName host port : String}

private theorem role_field_ok {doc : Json} {raw : List String}
    (ok : Hydra.Config.decodeObj doc (Hydra.Config.field (α := List String) · "role") = .ok raw) :
    doc.getObjValAs? (List String) "role" = .ok raw := by
  unfold Hydra.Config.decodeObj at ok
  cases doc with
  | null | bool _ | num _ | str _ | arr _ => simp [Json.getObj?, Bind.bind, Except.bind] at ok
  | obj fields =>
    simp only [Json.getObj?, pure, Except.pure, Bind.bind, Except.bind,
      Hydra.Config.Validate.toExceptString, Hydra.Config.Validate.toExcept, Hydra.Config.field,
      Hydra.Config.fieldWith, Hydra.Config.Validate.ofExcept, Hydra.Config.Validate.mapErrors,
      Hydra.Config.Validate.fail] at ok
    cases hGet : fields.get? "role" <;> simp [hGet] at ok
    rename_i val
    cases hJson : fromJson? (α := List String) val <;> simp [hJson] at ok
    subst ok
    simp [Json.getObjValAs?, Json.getObjValD, Json.getObjVal?, pure, Except.pure,
      Except.toOption, Option.getD, hGet, hJson]

private theorem submitted
    (done : change queue provider path ["register", instanceName, host, port] s = .ok () t) :
    ∃ (r : Registration) (x y : World), r.Checked queue provider path instanceName host port s x ∧
      submit (fun _ => true) provider r.request x = .ok true y ∧
      IO.println (Json.mkObj [("revision", Lean.toJson (toString (r.request.expected + 1)))]).compress y =
        .ok () t := by
  apply Triple.of_ok done; unfold change; vcgen; subst_vars
  cases hRaw : Hydra.Config.decodeObj ‹Json› (Hydra.Config.field (α := List String) · "role") with
  | error => simp [hRaw, Bind.bind, Except.bind] at *
  | ok raw =>
    have roleOk : (‹Json›.getObjValAs? (List String) "role" >>= parseRole) = .ok ‹Role› := by
      have hRole := ‹(Hydra.Config.decodeObj _ _ >>= parseRole) = .ok _›
      rw [role_field_ok hRaw]; simpa [Bind.bind, Except.bind, hRaw] using hRole
    obtain ⟨worker, n, fixed, workerOk, nOk, roster, allowed, rfl⟩ := parsed ‹parseChange _ _ _ = _›
    exact ⟨⟨_, _, worker, ⟨host, n⟩, fixed⟩, _, _,
      ⟨_, _, ‹readJson _ _ = _›, roleOk, workerOk, nOk, rfl, roster, allowed,
        ‹Provider.read _ _ = _›, ‹(_ == _) = true›⟩,
      ‹Provider.update _ _ _ _ _ _ = _›, ‹IO.println _ _ = _›⟩

private theorem pin_matches {psql : System.FilePath} {id : Identity} {r : Registration} {x y : World}
    (opened : Postgres.openProvider psql id s = .ok provider t)
    (ack : submit (fun _ => true) provider r.request x = .ok true y) :
    r.current.identity = id := by
  apply Triple.of_ok opened; unfold Postgres.openProvider Postgres.openWith; vcgen; subst_vars
  apply Triple.of_ok ack; simp only [submit, ite_true]; vcgen; simp_all [Registration.request]

/-- Link the queue configuration and pin read to this exact provider. -/
public def Opened (file : System.FilePath) (queue : Json) (provider : Provider Address)
    (id : Identity) (s t : World) : Prop :=
  ∃ psql config a b, readJson file s = .ok queue a ∧
    Admission.psql queue = .ok (some psql) ∧ fromJson? queue = .ok config ∧
    DurableQueue.Pins.read config a = .ok id b ∧ Postgres.openProvider psql id b = .ok provider t

public theorem register_submitted {file : System.FilePath}
    (done : runFile file ["register", path.toString, instanceName, host, port] s = .ok 0 t) :
    ∃ (r : Registration) (queue : Json) (provider : Provider Address) (a b c : World),
      Opened file queue provider r.current.identity s a ∧
      r.Checked queue provider path instanceName host port a b ∧
      submit (fun _ => true) provider r.request b = .ok true c ∧
      IO.println (Json.mkObj [("revision", Lean.toJson (toString (r.request.expected + 1)))]).compress c =
        .ok () t := by
  apply Triple.of_ok done; unfold runFile; vcgen; all_goals try grind
  simp only [List.cons.injEq, true_and, and_true] at *
  rcases ‹path.toString = _ ∧ _› with ⟨hpath, rfl, rfl, rfl⟩; subst_vars
  have ch := ‹change _ _ _ _ _ = _›
  rw [show System.FilePath.mk path.toString = path by cases path; rfl] at ch
  obtain ⟨r, b, c, checkedRoute, updated, written⟩ := submitted (path := path) ch
  have same := pin_matches ‹Postgres.openProvider _ _ _ = _› updated
  have hpin := ‹DurableQueue.Pins.read _ _ = _›
  have hopen := ‹Postgres.openProvider _ _ _ = _›
  rw [← same] at hpin hopen
  exact ⟨r, _, _, _, b, c,
    ⟨_, _, _, _, ‹readJson _ _ = _›, ‹Admission.psql _ = _›, ‹fromJson? _ = _›, hpin, hopen⟩,
    checkedRoute, updated, written⟩

/-- The operator's address policy. Access to the command itself requires
independent authorization. Drain and withdrawal need no roster entry. -/
public def listed (fixed : Std.HashMap Role Address) (q : Request Address) : Bool :=
  match q.change with
  | .register _ route => decide (fixed[q.role]? = some route)
  | .drain | .withdraw => true

variable {r : Registration} {a b c : World} {before after : Snapshot Address}

/-- Under a serialized comparison, the command has a projected registration
exchange. Its post-state admits each call resolving to this role through
the roster test alone. The grant authority still decides on admission. -/
public theorem Registration.projected
    (checked : r.Checked queue provider path instanceName host port a b)
    (ack : submit (fun _ => true) provider r.request b = .ok true c)
    (atomic : AtomicAt provider r.request b c before after) :
    (∀ old, Hydra.Protocol.AuthorityCall.Projected
      (fun q answer => (perform (listed r.fixed) before q).1 = answer) r.request old
        [.request r.request, .response true]) ∧
    before.revision r.role = r.current.revision r.role ∧
    after.identity = r.current.identity ∧
    after.revision r.role = r.current.revision r.role + 1 ∧
    after.lookup r.role = some ⟨r.worker, r.address, false⟩ ∧
    ∀ call : Call UInt64 UInt64 String, Role.ofCall call = some r.role →
      after.routes r.current.identity (Admission.approves r.fixed) call = true := by
  obtain ⟨_, _, _, _, _, _, _, _, route, _, _⟩ := checked
  have submittedWithPolicy : submit (listed r.fixed) provider r.request b = .ok true c := by
    simpa [submit, listed, request, route] using ack
  obtain ⟨_, scope, stable, current, rev, row, _⟩ := submit_effect submittedWithPolicy atomic
  have installed : after.lookup r.role = some ⟨r.worker, r.address, false⟩ := (Option.some.inj row).symm
  exact ⟨fun old => submit_projected old submittedWithPolicy (fun _ returned => (atomic true returned).1),
    current, stable.trans scope, rev, installed,
    fun call resolved => (Admission.approved_iff ..).mpr ⟨stable.trans scope, r.role, _, resolved, installed, rfl, route⟩⟩

/-- Only continuity from the comparison read to the writer's pre-state
identifies which previous worker or absence the operator replaced. -/
public theorem Registration.prior
    (ack : submit (fun _ => true) provider r.request b = .ok true c)
    (atomic : AtomicAt provider r.request b c before after)
    (continuous : (r.current.observation r.role).Advances (before.observation r.role)) :
    before.lookup r.role = r.current.lookup r.role :=
  (continuous.2.resolve_right (Nat.not_lt_of_ge (Nat.le_of_eq (submit_effect ack atomic).2.2.2.1))).2

end

end Hydra.Controller.ExecutorDirectory.Command
