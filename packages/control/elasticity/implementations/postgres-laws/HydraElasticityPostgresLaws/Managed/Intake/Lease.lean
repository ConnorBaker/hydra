module

public import HydraElasticityPostgres.Managed.Intake.Lease
public import Lean.Data.Json
public import HydraElasticityPostgres.Managed.Intake
import all HydraElasticityPostgres.Managed.Intake
import all HydraElasticityPostgres.Managed
import all HydraElasticityPostgres.WarmPool
public import HydraWorker.ReservationScope.Core
import HydraFoundationProof.WP
import all HydraElasticityPostgres.Managed.Intake.Lease
public import HydraElasticityPostgresLaws.Managed.Intake

namespace Hydra.Controller.WarmPool.Postgres.Managed.Intake.Lease

open Hydra.Sql.Postgres (Transaction)
open Hydra.WP Std.WP

set_option experimental.vcgen true

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem eioBindOk {α β : Type} {x : IO α} {f : α → IO β} {b : β} {s t : Token}
    (h : (x >>= f) s = .ok b t) : ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok h
  vcgen
  rename_i a u hx _ _ hf hb ht
  subst hb ht
  exact ⟨a, u, hx, hf⟩

private theorem eioPureEq {α : Type} {a b : α} {s t : Token}
    (h : (pure a : IO α) s = .ok b t) : a = b ∧ s = t := by
  apply Triple.of_ok h
  vcgen
  · assumption
  · assumption

private theorem pure_run {α : Type} (a : α) (s : Token) :
    (pure a : IO α) s = .ok a s := by
  apply Triple.ok_of
  vcgen

/-- The checked predecessor and successor determine the exact transaction.
The confirmation branch is a guarded comparison of the last handoff. -/
public def Handoff (tx : Transaction) (c : Config) (t : Term) (holder : String)
    (confirmation : Bool) (s u : Token) : Prop :=
  ∃ a d b v,
    validate c t s = .ok () a ∧ validate c (t.next holder) a = .ok () d ∧
    bind c .managedWarm d = .ok b v ∧
    if confirmation then tx (confirmationSQL b t holder) false v = .ok "t" u
    else stamped tx t (transferSQL b t holder) false v = .ok "transferred" u

variable {tx : Transaction} {c : Config} {t : Term} {holder : String} {s u : Token}

/-- Success requires the exact issued transaction and reply. The returned
ordinal advances even if the holder did not change. -/
public theorem transferred {result} :
    transfer tx c t holder s = .ok result u ↔
      Handoff tx c t holder false s u ∧ result = t.next holder ∧ t.number < result.number := by
  constructor
  case mpr =>
    rintro ⟨⟨a, d, b, v, first, second, bound, reply⟩, rfl, _⟩
    unfold transfer
    rw [EIO.bind_of_ok _ first, EIO.bind_of_ok _ second, EIO.bind_of_ok _ bound,
      EIO.bind_of_ok _ reply]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact pure_run _ _
  intro ok
  unfold transfer at ok
  obtain ⟨_, a, first, rest⟩ := eioBindOk ok
  obtain ⟨_, d, second, rest⟩ := eioBindOk rest
  obtain ⟨b, v, bound, rest⟩ := eioBindOk rest
  obtain ⟨answer, w, reply, done⟩ := eioBindOk rest
  split at done
  · rename_i hit
    have same := LawfulBEq.eq_of_beq hit
    subst answer
    obtain ⟨eqRes, rfl⟩ := eioPureEq done
    cases eqRes
    exact ⟨⟨a, d, b, v, first, second, bound, reply⟩, rfl, Nat.lt_succ_self _⟩
  · apply Triple.of_ok done; vcgen

/-- Only the positive comparison for this precise transfer counts. -/
public theorem positive :
    confirmed tx c t holder s = .ok true u ↔ Handoff tx c t holder true s u := by
  constructor
  case mpr =>
    rintro ⟨a, d, b, v, first, second, bound, reply⟩
    unfold confirmed
    rw [EIO.bind_of_ok _ first, EIO.bind_of_ok _ second, EIO.bind_of_ok _ bound,
      EIO.bind_of_ok _ reply]
    exact pure_run _ _
  intro ok
  unfold confirmed at ok
  obtain ⟨_, a, first, rest⟩ := eioBindOk ok
  obtain ⟨_, d, second, rest⟩ := eioBindOk rest
  obtain ⟨b, v, bound, rest⟩ := eioBindOk rest
  obtain ⟨answer, w, reply, done⟩ := eioBindOk rest
  split at done
  · obtain ⟨_, rfl⟩ := eioPureEq done
    exact ⟨a, d, b, v, first, second, bound, reply⟩
  · cases (eioPureEq done).1
  · apply Triple.of_ok done; vcgen

/-- Authorization for the exact original term at the input state. -/
public def Authorized (tx : Transaction) (c : Config) (t : Term) (s u : Token) : Prop :=
  ∃ a b v, validate c t s = .ok () a ∧ bind c .managedWarm a = .ok b v ∧
    tx (authorizationSQL b t) false v = .ok "authorized" u

private theorem originalTerm {writer} (ok : authorized tx c t s = .ok writer u) :
    Authorized tx c t s u ∧ writer = stamped tx t := by
  unfold authorized at ok
  obtain ⟨_, a, first, rest⟩ := eioBindOk ok
  obtain ⟨b, v, bound, rest⟩ := eioBindOk rest
  obtain ⟨answer, w, reply, done⟩ := eioBindOk rest
  split at done
  · rename_i hit
    have same := LawfulBEq.eq_of_beq hit
    subst answer
    obtain ⟨eqW, rfl⟩ := eioPureEq done
    cases eqW
    exact ⟨⟨a, b, v, first, bound, reply⟩, rfl⟩
  · apply Triple.of_ok done; vcgen

/-- Acquisition passes the independently supplied term to the epoch writer. -/
public def Enrollment (tx : Transaction) (c : Config) (t : Term)
    (owner : Owner) (s u : Token) : Prop :=
  ∃ a, Authorized tx c t s a ∧ Intake.acquire (stamped tx t) c a = .ok owner u

/-- A scaler cannot switch the term between checking and enrolling. -/
public theorem acquired {owner} (ok : acquire tx c t s = .ok owner u) :
    Enrollment tx c t owner s u := by
  unfold acquire at ok
  obtain ⟨_, a, auth, enrolled⟩ := eioBindOk ok
  obtain ⟨issued, rfl⟩ := originalTerm auth
  exact ⟨a, issued, enrolled⟩

/-- Both comparisons travel on the same transaction. Capturing a newer
intake token cannot substitute the current holder for the supplied term. -/
public def Captured (tx : Transaction) (c : Config) (t : Term)
    (writer : Transaction) (s u : Token) : Prop :=
  ∃ token : String, Intake.capture (stamped tx t) c t.claimant s = .ok writer u ∧
    ∀ sql ro, writer sql ro = stamped tx t (s!"SET LOCAL hydra.warm_intake = '{token}';" ++ sql) ro

private theorem captured {writer}
    (ok : Intake.capture (stamped tx t) c t.claimant s = .ok writer u) :
    Captured tx c t writer s u := by
  have proof := ok
  unfold Intake.capture at proof
  obtain ⟨_, _, _, rest⟩ := eioBindOk proof
  obtain ⟨token, _, _, done⟩ := eioBindOk rest
  split at done
  · obtain ⟨eqW, rfl⟩ := eioPureEq done
    cases eqW
    exact ⟨token, ok, fun _ _ => rfl⟩
  · apply Triple.of_ok done; vcgen

/-- Open the original controller pool with only the supplied term. -/
public def Original (tx : Transaction) (c : Config) (t : Term)
    (pool : Managed.Pool) (s u : Token) : Prop :=
  Managed.reopen (stamped tx t) c t.claimant s = .ok pool u

/-- The scheduler's grant comes from the doubly stamped opening. The
original term-stamped opening supplies all other fields and capacity. -/
public theorem attached {result} (ok : attach tx c t s = .ok result u) :
    ∃ a original b writer v bound,
      Authorized tx c t s a ∧
      Original tx c t original a b ∧
      Captured tx c t writer b v ∧
      Managed.reopen writer c t.claimant v = .ok bound u ∧
      result.1 = {original.store with grant := bound.store.grant} ∧ result.2 = original.capacity := by
  unfold attach at ok
  obtain ⟨_, a, auth, rest⟩ := eioBindOk ok
  obtain ⟨issued, rfl⟩ := originalTerm auth
  unfold Intake.attach at rest
  obtain ⟨original, b, once, rest⟩ := eioBindOk rest
  obtain ⟨writer, v, read, rest⟩ := eioBindOk rest
  obtain ⟨bound, _, twice, done⟩ := eioBindOk rest
  obtain ⟨eqRes, rfl⟩ := eioPureEq done
  cases eqRes
  exact ⟨a, original, b, writer, v, bound, issued, once, captured read, twice, rfl, rfl⟩

end Hydra.Controller.WarmPool.Postgres.Managed.Intake.Lease
