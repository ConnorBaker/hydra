module

public import HydraRegistryStorage.RealizationRegistration
public import HydraRegistryPostgres.RealizationRegistration
import all HydraRegistryPostgres.RealizationRegistration
import HydraFoundationProof.WP

namespace Hydra.Controller.RealizationInventory

open Hydra.Completion (Key)
open Hydra.Evaluator.Journal (Attempt)
open Hydra.Controller.RegistrationSql
open Hydra.Controller.RealizationHandoff (Registry)

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Port" => Registry Attempt (List String) String ByteArray
variable {s t u v : Token} {initial last : UInt64} {port : Port}
    {rows : Array (RealizationHandoff.SelectedIntent × Key)}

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

/-- The PostgreSQL observation is one read-only call on the supplied
transaction port, followed by the unsigned request decoder. -/
public theorem postgres_read {execute : Hydra.Sql.Postgres.Transaction}
    (opened : PostgresRealizationRegistration.openWith execute initial last s = .ok port t)
    (read : port.observe u = .ok rows v) :
    ∃ answer w, execute "SELECT concat(invocation, ':', attempt, ':', encode(name, 'hex'), ':',
      encode(selection, 'hex'), ':', ordinal, ':', encode(evidence, 'hex'), ':', request_id)
    FROM hydra_realization_registration.bindings ORDER BY request_id;" true u = .ok answer w ∧
      decodeInventory decodeUInt64 answer w = .ok rows v := by
  unfold PostgresRealizationRegistration.openWith at opened
  dsimp only at opened
  split at opened
  case isFalse =>
    obtain ⟨_, _, ht, _⟩ := io_bind_ok.mp opened
    exact False.elim (eio_throw_ne_ok ht)
  obtain ⟨_, _, _, opened⟩ := io_bind_ok.mp opened
  split at opened
  case isFalse =>
    obtain ⟨_, _, ht, _⟩ := io_bind_ok.mp opened
    exact False.elim (eio_throw_ne_ok ht)
  obtain ⟨ho, rfl⟩ := eio_pure_ok opened
  cases ho
  simpa only [PostgresRealizationRegistration.selections, String.reduceAppend] using
    io_bind_ok.mp read

end Hydra.Controller.RealizationInventory
