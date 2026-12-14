module

import HydraFoundation.EST
public import HydraDirectorySession.Protocol.ExecutorRegistration
public import HydraDirectoryScheduler.ExecutorDirectory.Command
public import HydraDirectoryScheduler.ExecutorDirectory.Admission
import all HydraDirectoryScheduler.ExecutorDirectory.Command
import all HydraDirectoryPostgres.ExecutorDirectory
import all HydraDirectoryNamed.ExecutorDirectory
import all HydraDirectorySession.Protocol.ExecutorRegistration
import all Init.System.IO
import all Init.System.ST

/-! From a successful scheduler directory registration to the exact
role comparison. The operator and the writer must be trusted independently.
A configured route is neither a serving lease nor a capacity grant. -/

namespace Hydra.Controller.ExecutorDirectory.Command

open Lean (Json fromJson?)
open Hydra.Protocol.ExecutorRegistration
open Hydra.Agent (WorkerInstance)
open Hydra.GrantProposal (Call)

local notation "Token" => ST.Internal.Void IO.RealWorld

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

private theorem lifted {α : Type} {e : Except String α} {a : α} {s t : Token}
    (result : IO.ofExcept e s = .ok a t) : e = .ok a ∧ s = t := by
  cases e <;> cases result
  exact ⟨rfl, rfl⟩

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
    (path : System.FilePath) (instanceName host port : String) (s t : Token) : Prop :=
  ∃ saved u, readJson path s = .ok saved u ∧
    (saved.getObjValAs? (List String) "role" >>= parseRole) = .ok r.role ∧
    WorkerInstance.parse instanceName = .ok r.worker ∧ number port = .ok r.address.port ∧
    host = r.address.host ∧ Admission.roster queue = .ok r.fixed ∧
    r.fixed[r.role]? = some r.address ∧ provider.read u = .ok r.current t ∧
    (saved == observation r.current r.role) = true

variable {s t : Token} {provider : Provider Address} {queue : Json}
  {path : System.FilePath} {instanceName host port : String}

private theorem submitted
    (done : change queue provider path ["register", instanceName, host, port] s = .ok () t) :
    ∃ (r : Registration) (x y : Token), r.Checked queue provider path instanceName host port s x ∧
      submit (fun _ => true) provider r.request x = .ok true y ∧
      IO.println (Json.mkObj [("revision", Lean.toJson (toString (r.request.expected + 1)))]).compress y =
        .ok () t := by
  unfold change at done
  obtain ⟨saved, a, read, fromSaved⟩ := EST.bind_ok.mp done
  obtain ⟨role, b, parsedRole, fromRole⟩ := EST.bind_ok.mp fromSaved
  obtain ⟨command, c, parsedChange, fromCommand⟩ := EST.bind_ok.mp fromRole
  obtain ⟨current, x, fresh, rest⟩ := EST.bind_ok.mp fromCommand
  obtain ⟨roleOk, rfl⟩ := lifted parsedRole
  obtain ⟨commandOk, rfl⟩ := lifted parsedChange
  obtain ⟨worker, n, fixed, workerOk, nOk, roster, allowed, rfl⟩ := parsed commandOk
  dsimp only at rest
  split at rest
  · next matched =>
    obtain ⟨accepted, y, updated, reported⟩ := EST.bind_ok.mp rest
    cases accepted
    · obtain ⟨_, _, no, _⟩ := EST.bind_ok.mp reported
      cases no
    · exact ⟨⟨current, role, worker, ⟨host, n⟩, fixed⟩, x, y,
        ⟨saved, a, read, roleOk, workerOk, nOk, rfl, roster, allowed, fresh, matched⟩, updated, reported⟩
  · obtain ⟨_, _, no, _⟩ := EST.bind_ok.mp rest
    cases no

private theorem pin_matches {psql : System.FilePath} {id : Identity} {r : Registration} {x y : Token}
    (opened : Postgres.openProvider psql id s = .ok provider t)
    (ack : submit (fun _ => true) provider r.request x = .ok true y) :
    r.current.identity = id := by
  unfold Postgres.openProvider Postgres.openWith at opened
  obtain ⟨_, _, _, next⟩ := EST.bind_ok.mp opened
  obtain ⟨_, _, _, rest⟩ := EST.bind_ok.mp next
  split at rest
  · cases rest
    simp only [submit, ite_true] at ack
    by_cases eq : r.request.identity = id
    · exact eq
    · rw [ite_eq_right eq] at ack; cases ack
  · obtain ⟨_, _, no, _⟩ := EST.bind_ok.mp rest
    cases no

/-- Link the queue configuration and pin read to this exact provider. -/
public def Opened (file : System.FilePath) (queue : Json) (provider : Provider Address)
    (id : Identity) (s t : Token) : Prop :=
  ∃ psql config a b, readJson file s = .ok queue a ∧
    Admission.psql queue = .ok (some psql) ∧ fromJson? queue = .ok config ∧
    DurableQueue.Pins.read config a = .ok id b ∧ Postgres.openProvider psql id b = .ok provider t

public theorem register_submitted {file : System.FilePath}
    (done : runFile file ["register", path.toString, instanceName, host, port] s = .ok 0 t) :
    ∃ (r : Registration) (queue : Json) (provider : Provider Address) (a b c : Token),
      Opened file queue provider r.current.identity s a ∧
      r.Checked queue provider path instanceName host port a b ∧
      submit (fun _ => true) provider r.request b = .ok true c ∧
      IO.println (Json.mkObj [("revision", Lean.toJson (toString (r.request.expected + 1)))]).compress c =
        .ok () t := by
  simp only [runFile] at done
  obtain ⟨json, x, read, rest⟩ := EST.bind_ok.mp done
  obtain ⟨parsed, y, checked, rest⟩ := EST.bind_ok.mp rest
  obtain ⟨known, rfl⟩ := lifted checked
  cases parsed
  · cases rest
  rename_i psql
  dsimp only at rest
  obtain ⟨cfg, z, parseConfig, fromConfig⟩ := EST.bind_ok.mp rest
  obtain ⟨cfgOk, rfl⟩ := lifted parseConfig
  obtain ⟨id, u, pins, fromPin⟩ := EST.bind_ok.mp fromConfig
  obtain ⟨p, a, opened, fromOpen⟩ := EST.bind_ok.mp fromPin
  obtain ⟨⟨⟩, _, changed, ret⟩ := EST.bind_ok.mp fromOpen
  cases ret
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

variable {r : Registration} {a b c : Token} {before after : Snapshot Address}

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
