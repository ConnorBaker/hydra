module

public import HydraQueueNix.Planning.WorkerLocality.Roster
import Std.Data.ExtTreeSet

/-! A bounded joint comparison for callers with a coherent roster reader.
Scalar worker observations cannot supply this capability. The caller must
pin the sources and receivers for the same cut throughout each read. -/

namespace Hydra.Controller.Planning.WorkerLocality.Roster

open Hydra.Scheduler Hydra.Completion
open Hydra.Controller.DurableQueue.RealizationEligibility (Policy)

/-- One provider-owned observation window. The provider binds the route
pins to distinct receivers and attests to one coherent registration state. -/
public structure Window where
  /-- Fresh identity for this comparison. -/
  invocation : String
  /-- Common observation pin across the provisioned stores. -/
  cut : String
  /-- Return complete missing sets through the scoped reader. -/
  provider : Provider
  /-- Recheck the pin after pricing, before releasing the window. -/
  current : IO Bool
  /-- End this read even on error or refusal. -/
  release : IO Unit

/-- Open a common observation under the scheduler's absolute monotonic
deadline in milliseconds. Missing coverage leaves the incumbent in force. -/
public abbrev Acquire := Nat → IO (Option Window)

private abbrev Choices := List (List Snapshot.Selection)

-- Count every assignment before hard filtering. Stop before acquiring a
-- window or constructing any combinations if the work exceeds the budget.
private def choices (s : Snapshot) (inc : Snapshot.Plan)
    (maxOffers budget : Nat) : Option Choices := do
  guard (inc.selected.all (·.kind == .realization))
  let requests := s.requestLookup inc.selected.size
  let (_, _, groups) ← inc.selected.foldlM (init := (0, 1, [])) fun (count, product, groups) selected => do
    let r ← requests.get selected.requestId
    let count := count + r.alternatives.size
    guard (count ≤ maxOffers)
    let product := product * r.alternatives.size
    guard (0 < product && product ≤ budget)
    return (count, product, r.alternatives.toList.map (Snapshot.Selection.mk r.id r.kind) :: groups)
  return groups.reverse

private local instance {α β} [Ord α] [Ord β] : Ord (α × β) := lexOrd

-- A plan can share a path within one receiving store only.
private def price (rows : Array.KeyLookup (String × String) Reply) (plan : Snapshot.Plan) : Option Nat := do
  let mut seen : Std.ExtTreeSet (UInt64 × String) lexOrd.compare := {}
  let mut total := 0
  for choice in plan.selected do
    let row ← rows.get (choice.requestId, choice.alternative.id)
    for (path, bytes) in row.missing do
      let key := (row.item.grant.request.claimant, path)
      unless seen.contains key do
        total := total + bytes
        seen := seen.insert key
  return total

private def chooseWith {q : Request} (rows : Accepted q) (groups : Choices)
    (inc : Snapshot.Plan) (fits : Snapshot → Snapshot.Plan → Bool) : Option Snapshot.Plan := do
  let rows := rows.val.lookupByKey (fun row => (requestId row.item.grant.key, row.item.alternative)) rows.val.size
  let mut best := inc
  let mut cost ← price rows inc
  let assignments : List (List Snapshot.Selection) := groups.mapM id
  for xs in assignments do
    let candidate : Snapshot.Plan := ⟨q.scope.snapshot.id, xs.toArray⟩
    if fits q.scope.snapshot candidate then
      let bytes ← price rows candidate
      if bytes < cost then
        best := candidate
        cost := bytes
  return best

-- Keep the last checked clock reading with the selected plan. The window
-- remains open until the provider has rechecked the observation pin.
private def priceWindow (clock : IO Nat) (config : Config) (policy : Policy)
    (offers : Capture) (incumbent : PhaseAdvice.Incumbent offers.snapshot) {budget : Nat}
    (groups : {gs // choices offers.snapshot incumbent config.maxOffers budget = some gs})
    (window : Window) (opened deadline : Nat) : IO (Option (Snapshot.Plan × Nat)) := do
  let some q := request? config policy offers incumbent window.invocation window.cut | return none
  let some (rows, measured) ← readTimed clock window.provider q opened deadline | return none
  -- Each combination uses one exact offer per incumbent request. Still check their joint load.
  let some winner := chooseWith rows groups.val incumbent (fun s p => s.bounded p.selected)
    | return none
  let priced ← clock
  unless measured ≤ priced && priced < deadline do return none
  unless ← window.current do return none
  return some (winner, priced)

/-- End an acquired observation even when comparison refuses or raises an IO error.
An unsuccessful release invalidates an otherwise successful comparison. -/
public def Window.use {α : Type} (window : Window) (compare : IO α) : IO α :=
  tryFinally compare window.release

private def compareWindow (clock : IO Nat) (config : Config) (policy : Policy)
    (budget : Nat) (acquire : Acquire) (authority : LedgerLineage)
    (offers : Capture) (incumbent : PhaseAdvice.Incumbent offers.snapshot) :
    IO (PhaseAdvice.Advice offers.snapshot incumbent) := do
  let start ← clock
  let deadline := start + config.timeoutMs
  authority.verify
  unless incumbent.val.selected.size ≤ config.maxOffers do return .unavailable
  let some groups := (choices offers.snapshot incumbent config.maxOffers budget).attach | return .unavailable
  let opened ← clock
  unless start ≤ opened && opened < deadline do return .unavailable
  let some window ← acquire deadline | return .unavailable
  let some (plan, priced) ← window.use
      (priceWindow clock config policy offers incumbent groups window opened deadline) | return .unavailable
  authority.verify
  let closed ← clock
  unless priced ≤ closed && closed < deadline do return .unavailable
  return .direct plan

/-- Opt in via the queue's live comparison slot. The checked incumbent
supplies the ordered work. Accept only a strict joint improvement on the
original hard snapshot. A late or unavailable comparison keeps the first
plan. The queue still authorizes and reserves each original proposal. -/
public def refine (clock : IO Nat) (config : Config) (policy : Policy)
    (budget : Nat) (acquire : Acquire) (lineage : Option LedgerLineage) (_pool : String)
    (_planner : Snapshot → IO (Except String Snapshot.Plan)) :
    OfferedRefinement UInt64 UInt64 String :=
  attempt config policy lineage (compareWindow clock config policy budget acquire)

end Hydra.Controller.Planning.WorkerLocality.Roster
