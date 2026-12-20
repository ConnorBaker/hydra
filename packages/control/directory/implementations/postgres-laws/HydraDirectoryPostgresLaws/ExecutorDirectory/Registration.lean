module

public import HydraFoundationProof.WP
import HydraFoundation.Config
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic
public import HydraDirectorySession.Protocol.ExecutorRegistration
public import HydraDirectoryScheduler.ExecutorDirectory.Command
public import HydraDirectoryScheduler.ExecutorDirectory.Admission
import all HydraDirectoryScheduler.ExecutorDirectory.Command
import all HydraDirectoryPostgres.ExecutorDirectory
import all HydraQueue.Directory.ExecutorDirectory
import all HydraDirectorySession.Protocol.ExecutorRegistration
public import HydraDirectoryLaws.Protocol.ExecutorRegistration
public import HydraQueueLaws.Directory.ExecutorDirectory

/-! From a successful scheduler directory registration to the exact
role comparison. The operator and the writer must be trusted independently.
A configured route is neither a serving lease nor a capacity grant. -/

namespace Hydra.Controller.ExecutorDirectory.Command

open Lean (Json fromJson?)
open Hydra.Protocol.ExecutorRegistration
open Hydra.Agent (WorkerInstance)
open Hydra.GrantProposal (Call)
open Hydra.WP Std.WP

/-- The information consumed by the operator before updating the role. -/

private theorem parsed {queue : Json} {role : Role} {instanceName host port : String}
    {command : Change Address}
    (ok : parseChange queue role ["register", instanceName, host, port] = .ok command) :
    ∃ worker n fixed,
      WorkerInstance.parse instanceName = .ok worker ∧ number port = .ok n ∧
      Admission.roster queue = .ok fixed ∧ fixed[role]? = some (⟨host, n⟩ : Address) ∧
      command = .register worker ⟨host, n⟩ := by
  simp only [parseChange] at ok
  cases w : WorkerInstance.parse instanceName <;> rw [w] at ok <;> [cases ok; skip]
  cases p : number port <;> rw [p] at ok <;> [cases ok; skip]
  cases r : Admission.roster queue <;> rw [r] at ok <;> [cases ok; skip]
  simp only [Bind.bind, Except.bind] at ok
  split at ok
  · next matchesAddress =>
    cases ok
    exact ⟨_, _, _, rfl, rfl, rfl, eq_of_beq matchesAddress, rfl⟩
  · cases ok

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
  | null | bool _ | num _ | str _ | arr _ =>
    simp [Json.getObj?, Bind.bind, Except.bind] at ok
  | obj fields =>
    simp only [Json.getObj?, pure, Except.pure, Bind.bind, Except.bind,
      Hydra.Config.Validate.toExceptString,
      Hydra.Config.Validate.toExcept, Hydra.Config.field, Hydra.Config.fieldWith,
      Hydra.Config.Validate.ofExcept, Hydra.Config.Validate.mapErrors,
      Hydra.Config.Validate.fail] at ok
    cases hGet : fields.get? "role" with
    | none => simp [hGet] at ok
    | some val =>
      cases hJson : fromJson? (α := List String) val with
      | error => simp [hGet, hJson] at ok
      | ok res =>
        simp [hGet, hJson] at ok
        subst ok
        simp [Json.getObjValAs?, Json.getObjValD, Json.getObjVal?, pure, Except.pure,
          Except.toOption, Option.getD, hGet, hJson]

private theorem submitted
    (done : change queue provider path ["register", instanceName, host, port] s = .ok () t) :
    ∃ (r : Registration) (x y : World), r.Checked queue provider path instanceName host port s x ∧
      submit (fun _ => true) provider r.request x = .ok true y ∧
      IO.println (Json.mkObj [("revision", Lean.toJson (toString (r.request.expected + 1)))]).compress y =
        .ok () t := by
  unfold change at done
  obtain ⟨saved, a, read, fromSaved⟩ := EIO.bind_ok done
  obtain ⟨role, b, parsedRole, fromRole⟩ := EIO.bind_ok fromSaved
  obtain ⟨command, c, parsedChange, fromCommand⟩ := EIO.bind_ok fromRole
  obtain ⟨current, x, fresh, rest⟩ := EIO.bind_ok fromCommand
  obtain ⟨roleOk, rfl⟩ := IO.ofExcept_ok parsedRole
  have roleOk : (saved.getObjValAs? (List String) "role" >>= parseRole) = .ok role := by
    cases hRaw : Hydra.Config.decodeObj saved (Hydra.Config.field (α := List String) · "role") with
    | error => simp [hRaw, Bind.bind, Except.bind] at roleOk
    | ok raw =>
      simp only [hRaw, Bind.bind, Except.bind] at roleOk ⊢
      rw [role_field_ok hRaw]
      exact roleOk
  obtain ⟨commandOk, rfl⟩ := IO.ofExcept_ok parsedChange
  obtain ⟨worker, n, fixed, workerOk, nOk, roster, allowed, rfl⟩ := parsed commandOk
  dsimp only at rest
  split at rest
  · next matched =>
    obtain ⟨accepted, y, updated, reported⟩ := EIO.bind_ok rest
    cases accepted
    · obtain ⟨_, _, no, _⟩ := EIO.bind_ok reported
      exact (EIO.throw_ok_absurd no).elim
    · exact ⟨⟨current, role, worker, ⟨host, n⟩, fixed⟩, x, y,
        ⟨saved, a, read, roleOk, workerOk, nOk, rfl, roster, allowed, fresh, matched⟩, updated, reported⟩
  · obtain ⟨_, _, no, _⟩ := EIO.bind_ok rest
    exact (EIO.throw_ok_absurd no).elim

private theorem pin_matches {psql : System.FilePath} {id : Identity} {r : Registration} {x y : World}
    (opened : Postgres.openProvider psql id s = .ok provider t)
    (ack : submit (fun _ => true) provider r.request x = .ok true y) :
    r.current.identity = id := by
  unfold Postgres.openProvider Postgres.openWith at opened
  obtain ⟨_, _, _, next⟩ := EIO.bind_ok opened
  obtain ⟨_, _, _, rest⟩ := EIO.bind_ok next
  split at rest
  · obtain ⟨rfl, _⟩ := EIO.pure_ok rest
    simp only [submit, ite_true] at ack
    by_cases eq : r.request.identity = id
    · exact eq
    · rw [ite_eq_right eq] at ack
      have ⟨hfalse, _⟩ := EIO.pure_ok ack
      cases hfalse
  · obtain ⟨_, _, no, _⟩ := EIO.bind_ok rest
    exact (EIO.throw_ok_absurd no).elim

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
  simp only [runFile] at done
  obtain ⟨json, x, read, rest⟩ := EIO.bind_ok done
  obtain ⟨parsed, y, checked, rest⟩ := EIO.bind_ok rest
  obtain ⟨known, rfl⟩ := IO.ofExcept_ok checked
  cases parsed
  · exact (EIO.throw_ok_absurd rest).elim
  rename_i psql
  dsimp only at rest
  obtain ⟨cfg, z, parseConfig, fromConfig⟩ := EIO.bind_ok rest
  obtain ⟨cfgOk, rfl⟩ := IO.ofExcept_ok parseConfig
  obtain ⟨id, u, pins, fromPin⟩ := EIO.bind_ok fromConfig
  obtain ⟨p, a, opened, fromOpen⟩ := EIO.bind_ok fromPin
  obtain ⟨⟨⟩, _, changed, ret⟩ := EIO.bind_ok fromOpen
  obtain ⟨_, rfl⟩ := EIO.pure_ok ret
  obtain ⟨r, b, c, checkedRoute, updated, written⟩ := submitted (path := path) changed
  have same := pin_matches opened updated
  subst id
  exact ⟨r, json, p, a, b, c, ⟨psql, cfg, x, u, read, known, cfgOk, pins, opened⟩,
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
  have ok : listed r.fixed r.request = true := by
    simp only [listed, request, route, decide_true]
  have submittedWithPolicy : submit (listed r.fixed) provider r.request b = .ok true c := by
    simp only [submit, ok, ite_true]
    exact ack
  obtain ⟨_, scope, stable, current, rev, row, _⟩ := submit_effect submittedWithPolicy atomic
  have installed : after.lookup r.role = some ⟨r.worker, r.address, false⟩ :=
    (Option.some.inj row).symm
  refine ⟨?_, current, stable.trans scope, rev, installed, ?_⟩
  · intro old
    exact submit_projected old submittedWithPolicy (fun _ returned => (atomic true returned).1)
  · intro call resolved
    exact (Admission.approved_iff ..).mpr
      ⟨stable.trans scope, r.role, _, resolved, installed, rfl, route⟩

/-- Only continuity from the comparison read to the writer's pre-state
identifies which previous worker or absence the operator replaced. -/
public theorem Registration.prior
    (ack : submit (fun _ => true) provider r.request b = .ok true c)
    (atomic : AtomicAt provider r.request b c before after)
    (continuous : (r.current.observation r.role).Advances (before.observation r.role)) :
    before.lookup r.role = r.current.lookup r.role := by
  have rev := (submit_effect ack atomic).2.2.2.1
  exact (continuous.2.resolve_right (Nat.not_lt_of_ge (Nat.le_of_eq rev))).2

end Hydra.Controller.ExecutorDirectory.Command
