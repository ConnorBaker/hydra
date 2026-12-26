module

public import HydraJobsetApi.Service

/-! Read-only parity projection helper for remote and scheduled jobset gateways.
Delegates all shared query arms to `Hydra.Web.Jobsets.defaultParityQuery`,
supplying only the remote catalog/worker-health `globalQueue` overlay. -/

namespace Hydra.Web.Jobsets.Remote

open Hydra.Jobset

private def collectCatalogRuns (service : Service) (maxPages : Nat := 64) :
    IO (Array CatalogRun) := do
  let mut runs : Array CatalogRun := #[]
  let mut before : Option CatalogCursor := none
  for _ in [0:maxPages] do
    match ← service.catalog ⟨before, 64⟩ with
    | .page cat =>
      if cat.runs.isEmpty then break
      runs := runs ++ cat.runs
      match cat.next with
      | none => break
      | some nextCursor =>
        if before == some nextCursor then break
        before := some nextCursor
    | _ => break
  return runs

/-- Serve read-only `ParityQuery` requests against any existing `Service`
without altering its authority or storage model. -/
public def readParity (service : Service) (storeDir : String := "/nix/store") :
    ParityQuery → IO ParityResponse :=
  let src : ParityReadSource :=
    ⟨service.list, service.read, service.history, service.run, service.operations, service.catalog⟩
  let overlay : ParityReadOverlay := {
    storeDir
    includeBuildPendingReasons := false
    runPendingReasons? := some fun p n e id _ => do
      let mut reasons : Array PendingReason := #[]
      for run in ← collectCatalogRuns service do
        if run.project == p && run.name == n && run.handle.epoch == some e && run.handle.id == id then
          for b in run.builds do
            match b.work.status with
            | some .pending | some .running =>
              match b.work.grant with
              | some g => reasons := reasons.push (.heldGrant g.claimant g.assignment)
              | none =>
                if b.work.status == some .pending then
                  reasons := reasons.push .awaitingEvaluator
            | _ => pure ()
      return reasons
    globalQueue? := some fun ops => do
      let mut entries := activeJobsetQueueEntries ops
      for run in ← collectCatalogRuns service do
        if let some ep := run.handle.epoch then
          for b in run.builds do
            match b.work.status with
            | some .pending | some .running =>
              let st : Status := if b.work.status == some .pending then .pending else .running
              let reason : Option PendingReason := match b.work.grant with
                | some g => some (.heldGrant g.claimant g.assignment)
                | none => if st == .pending then some .awaitingEvaluator else none
              let pos := b.work.proposal.map (·.position) |>.getD (entries.size + 1)
              unless entries.any (fun e => e.project == run.project && e.name == run.name &&
                  e.epoch == ep && e.runId == run.handle.id && e.selection == b.selection) do
                entries := entries.push {
                  position := pos, project := run.project, name := run.name
                  epoch := ep, runId := run.handle.id, selection := b.selection
                  status := st, priority := 0, pendingReason := reason }
            | _ => pure ()
      let workers : Array WorkerHealth := match ops.realizationRoutes with
        | some routes =>
          routes.map fun claimant =>
            let alive := match (ops.realizationChecks.getD #[]).find? (·.claimant == claimant) with
              | some ⟨_, .answered⟩ => true
              | _ => false
            let held := ((ops.realizationHolds.getD #[]).find? (·.claimant == claimant)).map (·.held) |>.getD 0
            let (cpuLoadMilli, memoryBytes, lastHeartbeatMs) :=
              match (ops.realizationLoads.getD #[]).find? (·.claimant == claimant) with
              | some row =>
                match row.sample with
                | .recent last _ _ cpuMilli mem =>
                  let bytes := mem.map fun | .charged b | .physicalFootprint b => b
                  (some cpuMilli, bytes, some (Int.ofNat last))
                | .stale last => (none, none, some (Int.ofNat last))
                | .unavailable | .rejected => (none, none, none)
              | none => (none, none, none)
            { name := s!"claimant-{claimant}", role := .realization, alive
              activeBuilds := held, slots := 0, cpuLoadMilli, memoryBytes, lastHeartbeatMs }
        | none => workersOfMachines ops.machines
      return { paused := false, entries, workers }
  }
  defaultParityQuery src overlay

end Hydra.Web.Jobsets.Remote
