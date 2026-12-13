import HydraEvaluationShards.ShardPlanner

open Hydra.Evaluator.ShardPlanner

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do
    throw (IO.userError message)

private def orThrow (result : Except String α) : IO α :=
  match result with
  | .ok value => pure value
  | .error message => throw (IO.userError message)

def main : IO Unit := do
  require (geometry 8 0 2).toOption.isNone "zero shards accepted"
  require (geometry 8 9 2).toOption.isNone "fan-out limit ignored"
  require (geometry UInt32.size UInt32.size 2).toOption.isNone "Iets integer width ignored"
  let partition ← orThrow (geometry 8 3 2)
  let chunks := partition.chunks
  require (chunks.map Fin.val == #[0, 1, 2]) "partition inventory differs"
  for (path, expected) in [
      (["earlyFailure"], 0), (["groups", "others", "a"], 0),
      (["groups", "others", "broken"], 0), (["groups", "odd"], 2),
      (["has.a.dot", "1Password"], 2), (["has.a.dot", "λ", "5"], 2), (["plain"], 2)] do
    require ((partition.owner path).val == expected)
      s!"shard routing differs from pinned Iets on {repr path}"
  require (partition.flags (partition.owner ["plain"]) ==
    #["--chunks", "3", "--chunk", "2", "--chunk-depth", "2"]) "Iets argument geometry differs"

  let context : Context := ⟨"source+inputs+evaluator".toUTF8, "x86_64-linux"⟩
  let wrongSource : Offer := ⟨{ context with binding := "different".toUTF8 }, ⟨"a", "bad-source", #[1]⟩⟩
  let wrongSystem : Offer := ⟨{ context with system := "aarch64-linux" }, ⟨"b", "bad-system", #[1]⟩⟩
  let preferred : Offer := ⟨context, ⟨"c", "east", #[1]⟩⟩
  let free : Offer := ⟨context, ⟨"d", "west", #[0]⟩⟩
  let inventory : Inventory :=
    ⟨"snapshot", context, partition, #[⟨"cpu", 2, 1⟩],
      #[#[wrongSource, wrongSystem, preferred], #[preferred], #[free]]⟩
  let plan ← orThrow inventory.plan
  orThrow (inventory.validate plan)
  require (plan.placement.selected.map (·.requestId) == #["0", "2"])
    "planner omitted a compatible shard or ignored cumulative load"
  let machines := plan.geometry.chunks.map fun chunk =>
    (plan.find? chunk).map (·.alternative.machine)
  require (machines == #[some "east", none, some "west"])
    "planner selected an incompatible context or lost shard attribution"
  let adversarial := { plan with placement := { plan.placement with
    selected := #[⟨"0", .evaluation, wrongSource.alternative⟩] } }
  require (inventory.validate adversarial).toOption.isNone "validator accepted mismatched source offer"
  let overbooked := { plan with placement := { plan.placement with
    selected := plan.placement.selected.push ⟨"1", .evaluation, preferred.alternative⟩ } }
  require (inventory.validate overbooked).toOption.isNone "validator accepted excess capacity"
  let changedGeometry ← orThrow (geometry 8 3 1)
  require (inventory.validate { plan with geometry := changedGeometry }).toOption.isNone
    "validator accepted different partition with the same count"
  require (({ inventory with offers := inventory.offers.pop : Inventory }).plan.toOption.isNone)
    "planner accepted a missing shard in the inventory"
