module

public import HydraRegistryLaws.Protocol.JobsetRegistration.Promotion
public import HydraRegistryPostgres.JobsetRunRegistry
public import HydraRegistryStorage.JobsetRunRegistry
import all HydraRegistryLaws.Protocol.JobsetRegistration.Promotion
import all HydraRegistryPostgres.JobsetRunRegistry
import all HydraRegistryStorage.JobsetRunRegistry
import HydraFoundationProof.WP

namespace Hydra.Controller.PostgresJobsetRunRegistry

open JobsetRunRegistry JobsetRunRegistrySql
open Hydra.Protocol.JobsetRegistration.Promotion
open Hydra.Evaluator.Journal (Attempt)

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Port" => Registry ByteArray ByteArray ByteArray ByteArray
local notation "Stored" => Run ByteArray ByteArray
local notation "Input" => Hydra.Protocol.JobsetRegistration.Service.Command
  (ByteArray × ByteArray) ByteArray ByteArray

/-- The dedicated handle sends the supplied candidate, even when the
transaction will return the binding selected by an earlier invocation. -/
public def registrationQuery (scope trigger submission candidate : ByteArray) : String :=
  let expected := "NULL"
  s!"SELECT hydra_jobset_run_registry.register_run(
    {blob scope}, {blob trigger}, {blob submission}, {blob candidate}, {expected});"

variable {execute : Hydra.Sql.Postgres.Transaction} {port : Port} {s t u v : Token}
  {scope trigger submission candidate : ByteArray}

section
set_option experimental.vcgen true
open scoped Hydra.WP

private theorem io_bind_ok {ε α β : Type} {x : EIO ε α} {k : α → EIO ε β}
    {s t : Hydra.WP.World} {b : β} :
    (x >>= k) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ k a u = .ok b t := by
  constructor
  · intro h
    cases hx : x s with
    | ok a u =>
      rw [Hydra.WP.EIO.bind_of_ok _ hx] at h
      exact ⟨a, u, rfl, h⟩
    | error e u =>
      rw [Hydra.WP.EIO.bind_of_error _ hx] at h
      cases h
  · rintro ⟨a, u, hx, hk⟩
    exact (Hydra.WP.EIO.bind_of_ok _ hx).trans hk

private theorem eio_pure_refl {ε α : Type} (a : α) (s : Hydra.WP.World) :
    (Pure.pure a : EIO ε α) s = .ok a s :=
  Hydra.WP.Triple.ok_of (by vcgen)

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Hydra.WP.World}
    (h : (Pure.pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Hydra.WP.Triple.of_ok h
  vcgen
  all_goals grind

private theorem eio_throw_ne_ok {ε α : Type} {e : ε} {a : α} {s t : Hydra.WP.World}
    (h : (throw e : EIO ε α) s = .ok a t) : False := by
  apply Hydra.WP.Triple.of_ok h
  vcgen

end

/-- The actual port installed by the dedicated PostgreSQL opener uses
one read-write call followed by the shared registration decoder. -/
public theorem ensure_returned_iff
    (opened : openWith execute s = .ok port t)
    (result : Registration ByteArray ByteArray) :
    port.ensure scope trigger submission candidate u = .ok result v ↔
      ∃ answer w, execute (registrationQuery scope trigger submission candidate) false u =
        .ok answer w ∧ parseRegistration answer w = .ok result v := by
  unfold openWith openConfigured at opened
  dsimp only at opened
  obtain ⟨_, _, _, opened⟩ := io_bind_ok.mp opened
  split at opened
  · obtain ⟨ho, rfl⟩ := eio_pure_ok opened
    cases ho
    simp only [ensure, registrationQuery, Option.map, Option.getD]
    exact io_bind_ok
  · obtain ⟨_, _, ht, _⟩ := io_bind_ok.mp opened
    exact False.elim (eio_throw_ne_ok ht)

/-- The three SQL fields omit the attempt number. Their correspondence
to the selected row is a provider premise. -/
public def ReplayFields (answer : String) (run : Stored) : Prop :=
  ∃ invocation submission binding,
    answer.splitOn ":" = ["replayed", invocation, submission, binding] ∧
    Hydra.Sql.decodeUInt64 invocation = pure run.attempt.invocation ∧
    parseHex submission = pure run.request ∧ parseHex binding = pure run.binding

private theorem pure_bind_io {α β : Type} (x : α) (f : α → IO β) :
    (pure x >>= f) = f x :=
  pure_bind x f

/-- With all transmitted fields fixed, the installed decoder recovers
the exact run if and only if it has the initial attempt number. -/
public theorem parse_replay_iff {answer : String} {run : Stored}
    (fields : ReplayFields answer run) (w : Token) :
    parseRegistration answer w = .ok (.replayed run) w ↔ run.attempt.number = 0 := by
  obtain ⟨invocation, submission, binding, tag, number, request, original⟩ := fields
  rcases run with ⟨req, launch, id, attempt⟩
  simp only [parseRegistration, tag, parseRun, number, request, original, pure_bind_io]
  constructor
  · intro h
    obtain ⟨he, _⟩ := eio_pure_ok h
    injection he with h'
    injection h' with _ _ h''
    injection h'' with _ hn
    exact hn.symm
  · intro h
    subst h
    exact eio_pure_refl _ _

/-- The candidate may have changed since the issued command. Bind the
transaction's response to some row for this trigger at the served cut.
Protection and trigger uniqueness identify it with the original run. -/
public theorem protected_ensure {issued : Input → Attempt → Prop}
    {before : Hydra.AuthorityPromotion.State (ByteArray × Stored)}
    {epoch : Nat} {run : Stored} {answer : String}
    (commit : Commit issued scope before epoch (trigger, run))
    (initial : run.attempt.number = 0)
    (cut : Cut issued scope)
    (steps : Relation.ReflTransGen (Step issued scope) commit.protectedState cut.active)
    (opened : openWith execute s = .ok port t)
    (transaction : execute (registrationQuery scope trigger run.request candidate) false u =
      .ok answer v)
    (selected : ∃ stored, (trigger, stored) ∈ cut.rows ∧ ReplayFields answer stored) :
    issued ⟨⟨(scope, trigger), run.request⟩, run.binding⟩ run.attempt ∧
      before.writer.observation ++ [(trigger, run)] <+: cut.rows ∧
      port.ensure scope trigger run.request candidate u = .ok (.replayed run) v := by
  have seen := Hydra.AuthorityPromotion.State.served_prefix_of_steps (history steps) cut.served
  change (before.append epoch [(trigger, run)]).writer.observation <+: cut.rows at seen
  rw [appended commit] at seen
  obtain ⟨stored, found, fields⟩ := selected
  have retained : (trigger, run) ∈ cut.rows := seen.subset (by simp)
  have same := List.inj_on_of_nodup_map cut.valid.unique found retained rfl
  cases (Prod.mk.inj same).2
  exact ⟨commit.origin.1, seen, (ensure_returned_iff opened _).mpr
    ⟨answer, v, transaction, (parse_replay_iff fields v).mpr initial⟩⟩

/-- The same transmitted fields also describe a later attempt of the same
invocation, but the registration decoder always reconstructs attempt zero. -/
public theorem later_attempt_omitted {answer : String} {run : Stored}
    (fields : ReplayFields answer run) (w : Token) :
    let later := { run with attempt := { run.attempt with number := 1 } }
    let first := { run with attempt := { run.attempt with number := 0 } }
    ReplayFields answer later ∧ parseRegistration answer w = .ok (.replayed first) w ∧
      parseRegistration answer w ≠ .ok (.replayed later) w := by
  intro later first
  refine ⟨fields, (parse_replay_iff (run := first) fields w).mpr rfl, ?_⟩
  intro wrong
  exact (by decide : (1 : UInt64) ≠ 0) ((parse_replay_iff (run := later) fields w).mp wrong)

end Hydra.Controller.PostgresJobsetRunRegistry
