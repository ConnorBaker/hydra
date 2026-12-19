module

public import HydraQueueSQLite.DurableQueue.Pins.Core
import all HydraQueueSQLite.DurableQueue.Pins.Core

namespace Hydra.Controller.DurableQueue.Pins

open Hydra.Agent.ReservationScope

/-- A successful observation preserves both wire identities from the
same ledger row. The registration binding must match and any supplied
source pin must name that scope. -/
public theorem decode_ok {registrations observation : String}
    {identity : Hydra.Agent.ReservationIdentity} (ok : decode registrations observation = some identity) :
    ∃ evaluation realization pin row,
      registrations.splitOn ":" = [evaluation, realization, pin] ∧
      observation.splitOn "\n" = [evaluation ++ ":" ++ realization, row] ∧
      row.splitOn ":" = [identity.history, identity.scope] ∧
      identity.domain = "hydra_resource_reserved" ∧ evaluation ≠ realization ∧
      valid evaluation = true ∧ valid realization = true ∧
      valid identity.history = true ∧ valid identity.scope = true ∧
      (pin = "-" ∨ pin = identity.scope) := by
  unfold decode at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp [guard, and_assoc] at ok
  split at ok <;> try contradiction
  rename_i first
  split at ok <;> try contradiction
  rename_i second
  obtain ⟨rfl, h₁, h₂, different⟩ := first
  cases ok
  exact ⟨_, _, _, _, by assumption, by assumption, by assumption, rfl, different, h₁, h₂, second⟩

end Hydra.Controller.DurableQueue.Pins
