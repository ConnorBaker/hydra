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

private def active? (work : Work) : Option (Status × Option PendingReason) := do
  let status ← work.status
  guard (status == .pending || status == .running)
  let reason := match work.grant with
    | some g => some (PendingReason.heldGrant g.claimant g.assignment)
    | none => if status == .pending then some .awaitingEvaluator else none
  return (status, reason)

/-- Serve read-only `ParityQuery` requests against any existing `Service`
without altering its authority or storage model. -/
public def readParity (service : Service) (storeDir : String := "/nix/store") :
    (q : ParityQuery) → IO (QueryResult q.projection.Payload) :=
  let overlay : ParityReadOverlay := {
    storeDir
    includeBuildPendingReasons := false
    runPendingReasons? := some fun p n e id _ => do
      let mut reasons : Array PendingReason := #[]
      for run in ← collectCatalogRuns service do
        if run.project == p && run.name == n && run.handle.epoch == some e && run.handle.id == id then
          for b in run.builds do
            if let some (_, some reason) := active? b.work then reasons := reasons.push reason
      return reasons
    globalQueue? := some fun ops => do
      let mut entries := activeJobsetQueueEntries ops
      let runs ← collectCatalogRuns service
      let mut seen : Std.HashSet InputKey := if runs.isEmpty then {} else
        entries.foldl (init := .emptyWithCapacity entries.size) fun keys e =>
          keys.insert ⟨e.project, e.name, e.epoch, e.runId, e.selection⟩
      for run in runs do
        let some ep := run.handle.epoch | continue
        for b in run.builds do
          let some (status, pendingReason) := active? b.work | continue
          let (duplicate, next) := seen.containsThenInsert ⟨run.project, run.name, ep, run.handle.id, b.selection⟩
          seen := next
          unless duplicate do
            entries := entries.push {
              position := b.work.proposal.elim (entries.size + 1) (·.position)
              project := run.project, name := run.name, epoch := ep, runId := run.handle.id
              selection := b.selection, status, priority := 0, pendingReason }
      let workers : Array WorkerHealth := match ops.realizationRoutes with
        | some routes =>
          let checks := (ops.realizationChecks.getD #[]).lookupByKey RouteObservation.claimant routes.size
          let holds := (ops.realizationHolds.getD #[]).lookupByKey RouteHold.claimant routes.size
          let loads := (ops.realizationLoads.getD #[]).lookupByKey RouteLoad.claimant routes.size
          routes.map fun claimant =>
            let alive := (checks.get claimant).any (·.response == .answered)
            let held := (holds.get claimant).elim 0 RouteHold.held
            let (cpuLoadMilli, memoryBytes, lastHeartbeatMs) := match (loads.get claimant).map RouteLoad.sample with
              | some (.recent last _ _ cpuMilli mem) =>
                let bytes := mem.map fun | .charged b | .physicalFootprint b => b
                (some cpuMilli, bytes, some (Int.ofNat last))
              | some (.stale last) => (none, none, some (Int.ofNat last))
              | _ => (none, none, none)
            { name := s!"claimant-{claimant}", role := .realization, alive
              activeBuilds := held, slots := 0, cpuLoadMilli, memoryBytes, lastHeartbeatMs }
        | none => workersOfMachines ops.machines
      return { paused := false, entries, workers }
  }
  defaultParityQuery service.toReads overlay

end Hydra.Web.Jobsets.Remote
