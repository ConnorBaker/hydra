module

public import HydraRegistryLaws.Protocol.JobsetRegistration.AllocationHistory
public import HydraRegistryPostgres.JobsetRunRegistry
import all HydraRegistryLaws.Protocol.JobsetRegistration.AllocationHistory
import all HydraRegistryLaws.Protocol.JobsetRegistration.Traversal
import all HydraRegistryLaws.Protocol.JobsetRegistration
import all HydraRegistryLaws.Protocol.JobsetRegistration.Service
import all HydraRegistryPostgres.JobsetRunRegistry
import all HydraRegistryStorage.JobsetRunRegistry
import HydraFoundation.EST
import all Init.System.ST

/-! Successful calls through an assigned PostgreSQL listener. The provider
supplies the serialization position and the transmitted SQL fields at that
position. Compare these to the retained order before decoding a reply. -/

namespace Hydra.Controller.PostgresJobsetRunRegistry.Transfer

open JobsetRunRegistry JobsetRunRegistrySql
open Hydra.Protocol.JobsetRegistration
open Hydra.Protocol.JobsetRegistration.AllocationHistory

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Port" => Registry ByteArray ByteArray ByteArray ByteArray
local notation "Stored" => Run ByteArray ByteArray
local notation "Input" => Service.Command (ByteArray × ByteArray) ByteArray ByteArray
local notation "Reply" => Registration ByteArray ByteArray

/-- Registration sends the assignment, scoped submission and candidate
to the function which takes the writer lock and checks the assignment. -/
public def write (pin : Assignment) (cmd : Input) : String :=
  let expected := blob pin.binding
  s!"SELECT hydra_jobset_run_registry.register_run(
    {blob cmd.call.address.1}, {blob cmd.call.address.2}, {blob cmd.call.submission}, {blob cmd.candidate}, {expected});"

/-- The read transaction checks the same pin and compares both key columns. -/
public def read (pin : Assignment) (scope trigger : ByteArray) : String :=
  checkAllocation (blob pin.binding) ++ s!"SELECT {runColumns} FROM hydra_jobset_run_registry.runs
    WHERE {equalBytes "scope" scope} AND {equalBytes "trigger_id" trigger};"

/-- SQL transmits invocation, submission and binding. It omits the attempt
number. Only initial attempts are representable. -/
public def Fields (values : List String) (run : Stored) : Prop :=
  ∃ invocation submission binding,
    values = [invocation, submission, binding] ∧
    Hydra.Sql.decodeUInt64 invocation = pure run.attempt.invocation ∧
    parseHex submission = pure run.request ∧ parseHex binding = pure run.binding

/-- Raw response from a committed registration transaction. The match is
against the prior row and remaining capacity in the supplied owner order. -/
public def Decision (pin : Assignment) (prior : List Input) (cmd : Input) (answer : String) : Prop :=
  let state := recover pin.allocation prior
  match state.history cmd.call.address with
  | some r =>
    if r.request = cmd.call.submission then
      ∃ fields, answer.splitOn ":" = "replayed" :: fields ∧ Fields fields r
    else answer.splitOn ":" = ["conflict"]
  | none =>
    if state.next ≤ pin.allocation.last then
      ∃ fields, answer.splitOn ":" = "accepted" :: fields ∧
        Fields fields ⟨cmd.call.submission, cmd.candidate, ⟨state.next.toUInt64, 0⟩⟩
    else answer.splitOn ":" = ["exhausted"]

/-- A point read at the indicated applied prefix. Absence uses empty SQL
output and positive observations must describe the exact scoped row. -/
public def Point (pin : Assignment) (view : List Input) (scope trigger : ByteArray)
    (answer : String) : Prop :=
  match (recover pin.allocation view).history (scope, trigger) with
  | some r => answer.isEmpty = false ∧ Fields (answer.splitOn ":") r
  | none => answer = ""

/-- The omitted attempt number follows from the accepting occurrence,
including when a later lookup or replay supplies its SQL fields. -/
public theorem initial {a : Allocation} {log : List Input} {key : ByteArray × ByteArray} {r : Stored}
    (found : (recover a log).history key = some r) : r.attempt.number = 0 := by
  rcases key with ⟨scope, trigger⟩
  have member : (trigger, r) ∈ rows a (log.map id) scope := by
    rw [List.map_id]
    exact mem_rows.mpr found
  obtain ⟨_, _, _, _, _, fresh⟩ := accepting_occurrence id member
  simp [register, Service.perform, Authority.perform, registry] at fresh
  split at fresh <;> split at fresh <;> simp_all
  rename_i taken
  rw [← fresh, ← taken.2.2]

private theorem parse {values : List String} {run : Stored} (ok : Fields values run)
    (zero : run.attempt.number = 0) :
    parseRun values = pure run := by
  obtain ⟨invocation, submission, binding, rfl, number, req, data⟩ := ok
  rcases run with ⟨r, b, id, n⟩
  change n = 0 at zero
  subst n
  rw [parseRun, number, req, data]
  rfl

variable {execute : Hydra.Sql.Postgres.Transaction} {port : Port} {pin : Assignment} {s t u v : Token}
  {scope trigger : ByteArray} {cmd : Input} {prior : List Input}

private theorem decode {answer : String} (sql : Decision pin prior cmd answer) :
    parseRegistration answer = pure (register pin.allocation (recover pin.allocation prior) cmd).1 := by
  unfold Decision at sql
  dsimp only at sql
  generalize eq : recover pin.allocation prior = st at sql ⊢
  cases h : st.history cmd.call.address with
  | none =>
    by_cases room : st.next ≤ pin.allocation.last
    · simp only [h, room, ↓reduceIte] at sql
      obtain ⟨fields, tag, values⟩ := sql
      simp only [parseRegistration, tag, parse values rfl, register, Service.perform, Authority.perform, registry,
        h, room, ↓reduceIte, Option.map_some]
      rfl
    · simp only [h, room, ↓reduceIte] at sql
      rw [parseRegistration, sql]
      simp [register, Service.perform, Authority.perform, registry, h, room]
  | some r =>
    by_cases same : r.request = cmd.call.submission
    · simp only [h, same, ↓reduceIte] at sql
      obtain ⟨fields, tag, values⟩ := sql
      have zero := initial (eq.symm ▸ h : (recover pin.allocation prior).history cmd.call.address = some r)
      simp only [parseRegistration, tag, parse values zero, register, Service.perform, Authority.perform, registry,
        h, same, ↓reduceIte]
      rfl
    · simp only [h, same, ↓reduceIte] at sql
      rw [parseRegistration, sql]
      simp [register, Service.perform, Authority.perform, registry, h, same]

/-- The actual installed write action yields the order comparison needed
by the listener. A failed transaction produces no definitive reply here. -/
public theorem compared (opened : recoverAssigned execute pin s = .ok port t)
    (provider : ∀ answer w, execute (write pin cmd) false u = .ok answer w →
      Decision pin prior cmd answer) :
    ∀ reply finish, port.ensure cmd.call.address.1 cmd.call.address.2 cmd.call.submission cmd.candidate u =
      .ok reply finish → (register pin.allocation (recover pin.allocation prior) cmd).1 = reply := by
  intro reply finish returned
  unfold recoverAssigned openConfigured at opened
  dsimp only at opened
  obtain ⟨_, _, _, opened⟩ := Hydra.EST.bind_ok.mp opened
  split at opened <;> cases opened
  simp only [ensure] at returned
  obtain ⟨answer, w, transaction, decoded⟩ := Hydra.EST.bind_ok.mp returned
  rw [decode (provider _ _ transaction)] at decoded
  cases decoded
  rfl

/-- The installed point read recovers the row or absence from that prefix. -/
public theorem applied (opened : recoverAssigned execute pin s = .ok port t)
    (provider : ∀ answer w, execute (read pin scope trigger) true u = .ok answer w →
      Point pin prior scope trigger answer) :
    ∀ result, port.lookup scope trigger u = .ok result v →
      result = (recover pin.allocation prior).history (scope, trigger) := by
  intro result returned
  unfold recoverAssigned openConfigured at opened
  dsimp only at opened
  obtain ⟨_, _, _, opened⟩ := Hydra.EST.bind_ok.mp opened
  split at opened <;> cases opened
  simp only [lookup] at returned
  obtain ⟨answer, w, transaction, decoded⟩ := Hydra.EST.bind_ok.mp returned
  have sql := provider _ _ transaction
  unfold Point at sql
  cases h : (recover pin.allocation prior).history (scope, trigger) with
  | none =>
    rw [h] at sql
    change answer = "" at sql
    subst answer
    cases decoded
    rfl
  | some r =>
    rw [h] at sql
    obtain ⟨positive, fields⟩ := sql
    simp only [parseLookup, positive, Bool.false_eq_true, ↓reduceIte, parse fields (initial h)] at decoded
    cases decoded
    rfl

/-- An interrupted read, including failure of the assignment check,
propagates its error. It cannot supply the empty result used for absence. -/
public theorem interrupted {err : IO.Error} (opened : recoverAssigned execute pin s = .ok port t)
    (failed : execute (read pin scope trigger) true u = .error err v) :
    port.lookup scope trigger u = .error err v := by
  unfold recoverAssigned openConfigured at opened
  dsimp only at opened
  obtain ⟨_, _, _, opened⟩ := Hydra.EST.bind_ok.mp opened
  split at opened <;> cases opened
  simp only [lookup]
  exact Hydra.EST.bind_error.mpr (.inl failed)

end Hydra.Controller.PostgresJobsetRunRegistry.Transfer
