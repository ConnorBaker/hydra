module

public import HydraRegistryLaws.Protocol.JobsetRegistration.AllocationHistory
public import HydraRegistryPostgres.JobsetRunRegistry
public import HydraRegistryStorage.JobsetRunRegistry
public import HydraRegistryLaws.Protocol.JobsetRegistration.Traversal
import all HydraRegistryLaws.Protocol.JobsetRegistration.AllocationHistory
import all HydraRegistryLaws.Protocol.JobsetRegistration.Traversal
import all HydraRegistryLaws.Protocol.JobsetRegistration
import all HydraRegistryLaws.Protocol.JobsetRegistration.Service
import all HydraRegistryPostgres.JobsetRunRegistry
import all HydraRegistryStorage.JobsetRunRegistry
public import HydraFoundationProof.WP
import HydraSemantics.KeysetScan

/-! Successful calls through an assigned PostgreSQL listener. The provider
supplies the serialization position and the transmitted SQL fields at that
position. Compare these to the retained order before decoding a reply. -/

namespace Hydra.Controller.PostgresJobsetRunRegistry.Transfer

open JobsetRunRegistry JobsetRunRegistrySql
open Hydra.Protocol.JobsetRegistration
open Hydra.Protocol.JobsetRegistration.AllocationHistory
open Hydra.WP Std.WP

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
  simp only [pure_bind]

variable {execute : Hydra.Sql.Postgres.Transaction} {port : Port} {pin : Assignment} {s t u v : World}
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
        h, room, ↓reduceIte, Option.map_some, pure_bind]
    · simp only [h, room, ↓reduceIte] at sql
      rw [parseRegistration, sql]
      simp [register, Service.perform, Authority.perform, registry, h, room]
  | some r =>
    by_cases same : r.request = cmd.call.submission
    · simp only [h, same, ↓reduceIte] at sql
      obtain ⟨fields, tag, values⟩ := sql
      have zero := initial (eq.symm ▸ h : (recover pin.allocation prior).history cmd.call.address = some r)
      simp only [parseRegistration, tag, parse values zero, register, Service.perform, Authority.perform, registry,
        h, same, ↓reduceIte, pure_bind]
    · simp only [h, same, ↓reduceIte] at sql
      rw [parseRegistration, sql]
      simp [register, Service.perform, Authority.perform, registry, h, same]

section
set_option experimental.vcgen true

private theorem recoverAssigned_ok (opened : recoverAssigned execute pin s = .ok port t) :
    let checked : Hydra.Sql.Postgres.Transaction := fun sql readOnly =>
      execute (checkAllocation (blob pin.binding) ++ sql) readOnly
    port.ensure = ensure execute (blob pin.binding) ∧
    port.lookup = lookup checked ∧ port.page = page checked := by
  have hport : port = {
      ensure := ensure execute (blob pin.binding)
      lookup := lookup fun sql readOnly => execute (checkAllocation (blob pin.binding) ++ sql) readOnly
      latest := latest fun sql readOnly => execute (checkAllocation (blob pin.binding) ++ sql) readOnly
      inventory := inventory fun sql readOnly => execute (checkAllocation (blob pin.binding) ++ sql) readOnly
      pageCeiling := some ⟨maxPageSize, by decide⟩
      page := page fun sql readOnly => execute (checkAllocation (blob pin.binding) ++ sql) readOnly
    } := by
    apply Triple.of_ok opened; unfold recoverAssigned openConfigured; vcgen; subst_vars; rfl
  subst hport; exact ⟨rfl, rfl, rfl⟩

/-- The actual installed write action yields the order comparison needed
by the listener. A failed transaction produces no definitive reply here. -/
public theorem compared (opened : recoverAssigned execute pin s = .ok port t)
    (provider : ∀ answer w, execute (write pin cmd) false u = .ok answer w →
      Decision pin prior cmd answer) :
    ∀ reply finish, port.ensure cmd.call.address.1 cmd.call.address.2 cmd.call.submission cmd.candidate u =
      .ok reply finish → (register pin.allocation (recover pin.allocation prior) cmd).1 = reply := by
  intro reply finish returned
  rw [(recoverAssigned_ok opened).1] at returned
  apply Triple.of_ok returned; simp only [ensure]; vcgen; subst_vars
  rename_i answer w transaction _ _ decoded
  rw [decode (provider _ _ transaction)] at decoded
  exact (EIO.pure_ok decoded).1

/-- The installed point read recovers the row or absence from that prefix. -/
public theorem applied (opened : recoverAssigned execute pin s = .ok port t)
    (provider : ∀ answer w, execute (read pin scope trigger) true u = .ok answer w →
      Point pin prior scope trigger answer) :
    ∀ result, port.lookup scope trigger u = .ok result v →
      result = (recover pin.allocation prior).history (scope, trigger) := by
  intro result returned
  rw [(recoverAssigned_ok opened).2.1] at returned
  apply Triple.of_ok returned; simp only [lookup]; vcgen; subst_vars
  rename_i answer w transaction _ _ decoded
  have sql := provider _ _ transaction
  unfold Point at sql
  cases h : (recover pin.allocation prior).history (scope, trigger) with
  | none =>
    rw [h] at sql; change answer = "" at sql; subst answer
    simp only [parseLookup, show "".isEmpty = true from rfl, ↓reduceIte] at decoded
    exact (EIO.pure_ok decoded).1.symm
  | some r =>
    rw [h] at sql; obtain ⟨positive, fields⟩ := sql
    simp only [parseLookup, positive, Bool.false_eq_true, ↓reduceIte, parse fields (initial h), pure_bind] at decoded
    exact (EIO.pure_ok decoded).1.symm

/-- An interrupted read, including failure of the assignment check,
propagates its error. It cannot supply the empty result used for absence. -/
public theorem interrupted {err : IO.Error} (opened : recoverAssigned execute pin s = .ok port t)
    (failed : execute (read pin scope trigger) true u = .error err v) :
    port.lookup scope trigger u = .error err v := by
  rw [(recoverAssigned_ok opened).2.1]; simp only [lookup]; exact EIO.bind_of_error _ failed

open Hydra.Protocol.JobsetRegistryRead

local notation "Entry" => ByteArray × Stored
variable {after : UInt64} {limit : Nat}

/-- The assigned read checks the policy and scope, excludes the cursor
and caps the ordered result in the same read-only transaction. -/
public def pageQuery (pin : Assignment) (scope : ByteArray) (after : UInt64) (limit : Nat) : String :=
  checkAllocation (blob pin.binding) ++ s!"SELECT {entryColumns} FROM hydra_jobset_run_registry.runs
    WHERE {equalBytes "scope" scope} AND invocation > {after}
    ORDER BY invocation LIMIT {min limit maxPageSize};"

/-- The four SQL fields, before the registry constructs a run. -/
public def EntryFields (line : String) (row : Entry) : Prop :=
  ∃ trigger fields, line.splitOn ":" = trigger :: fields ∧ parseHex trigger = pure row.1 ∧
    Fields fields row.2

/-- Provider obligation at one owner prefix. Require every line in order,
including the original trigger, submission and winning binding. -/
public def PageFields (pin : Assignment) (prior : List Input) (scope : ByteArray)
    (after : UInt64) (limit : Nat) (answer : String) : Prop :=
  List.Forall₂ EntryFields (if answer.isEmpty then [] else answer.splitOn "\n")
    (_root_.Hydra.Semantics.KeysetScan.page invocation after.toNat (min limit maxPageSize) (rows pin.allocation prior scope))

private theorem decodeLines {lines : List String} {entries : List Entry}
    (sql : List.Forall₂ EntryFields lines entries)
    (zero : ∀ row ∈ entries, row.2.attempt.number = 0) :
    lines.mapM parseEntry = pure entries := by
  induction sql with
  | nil => simp
  | cons head _ ih =>
    obtain ⟨trigger, fields, line, key, values⟩ := head
    rw [List.mapM_cons, parseEntry, line]
    simp only [key, parse values (zero _ List.mem_cons_self),
      ih (fun _ h => zero _ (List.mem_cons_of_mem _ h)), pure_bind]

private theorem decodePage {answer : String} (sql : PageFields pin prior scope after limit answer) :
    parseInventory answer = pure (observe (snapshot pin.allocation prior)
      (.page scope after (min limit maxPageSize))) := by
  have decoded := decodeLines sql (by
    rintro ⟨trigger, run⟩ member
    exact initial (mem_rows.mp (List.mem_filter.mp (List.mem_of_mem_take member)).1))
  unfold parseInventory; split
  · rename_i empty; unfold PageFields at sql; rw [ite_eq_left empty] at sql
    have absent := List.length_eq_zero_iff.mp sql.length_eq.symm
    rw [observe]; change _ = pure (_root_.Hydra.Semantics.KeysetScan.page invocation after.toNat (min limit maxPageSize)
      (rows pin.allocation prior scope)).toArray; rw [absent]
  · rename_i nonempty; rw [ite_eq_right nonempty] at decoded
    rw [List.mapM_toArray, decoded, map_pure]; rfl

/-- Recovering the assigned listener installs this exact read action.
Only a zero width or the end of the signed SQL namespace bypasses the check. -/
public theorem page_action (opened : recoverAssigned execute pin s = .ok port t)
    (scope : ByteArray) (after : UInt64) (limit : Nat) :
    port.page scope after limit =
      if limit = 0 ∨ 9223372036854775807 ≤ after then pure #[]
      else execute (pageQuery pin scope after limit) true >>= parseInventory := by
  rw [(recoverAssigned_ok opened).2.2]; simp only [page, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; rfl

/-- Successful reads yield the exact capped page at the applied prefix.
No provider observation is needed past the largest possible invocation. -/
public theorem page_applied (opened : recoverAssigned execute pin s = .ok port t)
    (provider : 0 < limit → after < 9223372036854775807 →
      ∀ answer w, execute (pageQuery pin scope after limit) true u = .ok answer w →
      PageFields pin prior scope after limit answer) :
    ∀ result, port.page scope after limit u = .ok result v →
      result = observe (snapshot pin.allocation prior) (.page scope after (min limit maxPageSize)) := by
  intro result returned
  rw [page_action opened] at returned
  apply Triple.of_ok returned; vcgen
  · subst_vars
    have skip : limit = 0 ∨ 9223372036854775807 ≤ after := by assumption
    rw [observe, _root_.Hydra.Semantics.KeysetScan.page]
    rcases skip with rfl | high
    · simp
    have none : _root_.Hydra.Semantics.KeysetScan.pending invocation after.toNat (rows pin.allocation prior scope) = [] := by
      apply List.filter_eq_nil_iff.mpr
      rintro ⟨key, run⟩ mem
      have bound := (in_assignment (mem_rows.mp mem)).2.trans (signed_ceiling pin.allocation)
      exact fun h => (not_lt_of_ge (bound.trans (high : 9223372036854775807 ≤ after.toNat))) (of_decide_eq_true h)
    change #[] = ((_root_.Hydra.Semantics.KeysetScan.pending invocation after.toNat (rows pin.allocation prior scope)).take _).toArray
    rw [none]; simp
  · subst_vars
    rename_i active answer w transaction _ _ decoded
    have width : 0 < limit := Nat.pos_of_ne_zero (fun h => active (.inl h))
    have room : after < 9223372036854775807 := Nat.lt_of_not_ge (fun h => active (.inr h))
    rw [decodePage (provider width room _ _ transaction)] at decoded
    exact (EIO.pure_ok decoded).1.symm

end

/-- A failed read or failed assignment check cannot report exhaustion. -/
public theorem page_interrupted {err : IO.Error} (opened : recoverAssigned execute pin s = .ok port t)
    (positive : 0 < limit) (within : after < 9223372036854775807)
    (failed : execute (pageQuery pin scope after limit) true u = .error err v) :
    port.page scope after limit u = .error err v := by
  rw [page_action opened]; split
  · rcases (by assumption : limit = 0 ∨ 9223372036854775807 ≤ after) with h | h
    · exact (Nat.ne_of_gt positive h).elim
    · exact (Nat.not_le_of_gt within h).elim
  exact EIO.bind_of_error _ failed

end Hydra.Controller.PostgresJobsetRunRegistry.Transfer
