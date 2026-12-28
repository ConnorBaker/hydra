import HydraElasticitySchedulerPostgres.WarmPool.PostgresHostGroup
import Lean.Data.Json

open Lean
open Hydra.Controller.SchedulerPostgresHost.Group

private def extractMinimalConfig (md : String) : Except String String := do
  let marker := "Minimal configuration ("
  let parts := md.splitOn marker
  let some afterMarker := parts[1]? | throw "missing Minimal configuration section in Autoscaling.lean"
  let blocks := afterMarker.splitOn "```\n"
  let some jsonBlock := blocks[1]? | throw "missing fenced JSON block after Minimal configuration"
  return jsonBlock.trimAscii.toString

def main (args : List String) : IO Unit := do
  let [docPath] := args | throw (IO.userError "expected path to Autoscaling.lean")
  let content ← IO.FS.readFile docPath
  let jsonText ← IO.ofExcept (extractMinimalConfig content)
  let json ← IO.ofExcept (Json.parse jsonText)
  let cfg : GroupHostConfig ← IO.ofExcept (fromJson? json)
  unless cfg.history.length == 32 && cfg.wireHistory.length == 64 && cfg.scope.length == 64 do
    throw (IO.userError s!"invalid hex pin lengths in documented GroupHostConfig: history={cfg.history.length}, wireHistory={cfg.wireHistory.length}, scope={cfg.scope.length}")
  let some member := cfg.members[0]? | throw (IO.userError "expected at least one documented member")
  let some expected := member.expectedWorker | throw (IO.userError "expected documented expectedWorker")
  unless expected.text == "worker-19-boot-1" && cfg.claimants == #[19] && member.claimant == 19 do
    throw (IO.userError s!"unexpected documented GroupHostConfig member values: {repr member}")
  -- Member order need not be claimant order, nor must every claimant have
  -- a host. A crossed roster still fails before a controller can start.
  let other := {member with claimant := 27}
  let roster := {cfg with claimants := #[19, 23, 27], members := #[other, member]}
  IO.ofExcept roster.validate
  let b ← Hydra.Controller.WarmPool.Postgres.bind {roster.toWarmFleet with claimants := #[27, 19, 23]} .managedWarm
  unless b.roster == "ARRAY[19,23,27]::numeric[]" && b.members.contains 23 && !b.members.contains 28 do
    throw (IO.userError "gate membership and canonical SQL roster disagree")
  for invalid in #[{roster with claimants := #[19, 23]}, {roster with claimants := #[27, 19, 27]},
      {roster with members := #[other, other]}] do
    if invalid.validate.isOk then throw (IO.userError "accepted missing or duplicate claimant")
  IO.println "Documented GroupHostConfig JSON sample parses verbatim with valid hex pins and expectedWorker"
