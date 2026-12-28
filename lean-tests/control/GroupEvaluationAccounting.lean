import HydraQueue.GroupEvaluationBudget

open Hydra.Controller.GroupEvaluationBudget

-- A released row must not mask the first held predecessor. Its later duplicate
-- is covered too, but must not win. Only the full identity pairs across a swap.
#guard Id.run do
  let p : HoldEntry := ⟨⟨"a", 1, 2, 3⟩, 0, 9, #[⟨"cpu", 2⟩, ⟨"cpu", 3⟩], true, none, #[]⟩
  let big := { p with demand := #[⟨"cpu", 99⟩] }
  let s := { p with id := { p.id with operation := 4 }, demand := #[⟨"mem", 7⟩], swappingFrom := some 3 }
  let b := { p with id := { p.id with ledgerHistory := "b" } }
  let policy : Policy := ⟨"pool", #[⟨"mem", 7⟩, ⟨"cpu", 10⟩], some 1⟩
  let state : State := ⟨policy, #[], #[{ big with held := false }, p, big, s, b]⟩
  let a := (accounting state.grants).lane "a"
  return a.heldCount == 3 && a.effectiveCount == 1 && state.fitsPolicy &&
    a.usedUnits policy.resourceLimits == #[⟨"mem", 7⟩, ⟨"cpu", 5⟩] &&
    !({ state with grants := #[big, p, s, b] }).fitsPolicy &&
    !({ state with grants := state.grants.push { b with demand := #[] } }).fitsPolicy
