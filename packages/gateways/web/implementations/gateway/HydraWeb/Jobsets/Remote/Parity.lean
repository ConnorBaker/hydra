module

public import HydraJobsetApi.Service

/-! Read-only parity projection helper for remote and scheduled jobset gateways.
Computes cross-run comparisons, diagnostics, evaluated jobs, step comparisons,
global queue views, dependencies, reproduction commands, products, channels,
`nix-cache-info`, and realized-only `narInfo` purely from the underlying
service's `list`, `read`, `history`, `run`, and `operations` observations. -/

namespace Hydra.Web.Jobsets.Remote

open Hydra.Jobset

private def findBuild? (d : RunDetail) (sel : Selection) : Option Build :=
  d.run.builds.find? (·.selection == sel)

private def storePathHash? (storeDir path : String) : Option String :=
  let prefixDir := if storeDir.endsWith "/" then storeDir else storeDir ++ "/"
  if path.startsWith prefixDir then
    let hash := ((path.drop prefixDir.length).take 32).toString
    let sep := ((path.drop (prefixDir.length + 32)).take 1).toString
    if validNixStoreHash hash && sep == "-" then some hash else none
  else none

/-- Serve read-only `ParityQuery` requests against any existing `Service`
without altering its authority or storage model. -/
public def readParity (service : Service) (storeDir : String := "/nix/store") :
    ParityQuery → IO ParityResponse
  | .projects => do
    let summaries ← service.list
    let mut map : Std.HashMap String ProjectInfo := {}
    for row in summaries do
      let cur := map.getD row.project { name := row.project, displayName := row.project }
      let js := if cur.jobsets.contains row.name then cur.jobsets else cur.jobsets.push row.name
      map := map.insert row.project { cur with jobsets := js }
    return .projects (map.toArray.map (·.2) |>.qsort (fun a b => a.name < b.name))
  | .project name => do
    let summaries ← service.list
    let js := (summaries.filter (·.project == name)).map (·.name)
    if js.isEmpty then return .notFound
    return .project { name, displayName := name, jobsets := js }
  | .jobsetConfig p n => do
    let some d ← service.read p n | return .notFound
    return .jobsetConfig {
      project := d.project, name := d.name, enabled := d.enabled
      source := d.source, selections := d.selections }
  | .runDiagnostics p n e id => do
    let some d ← service.run p n e id | return .notFound
    let mut reasons : Array PendingReason := #[]
    if d.run.evaluation.status == .pending || d.run.evaluation.status == .running then
      reasons := reasons.push .awaitingEvaluator
    let pubs := d.run.builds.filterMap fun b => b.publication.map (b.selection, ·)
    return .runDiagnostics {
      project := d.project, name := d.name, epoch := d.epoch, id := d.run.id
      status := d.run.status, evaluation := d.run.evaluation
      message := d.run.message, pendingReasons := reasons, publications := pubs }
  | .compareRuns bp bn be bi tp tn te ti => do
    let some b ← service.run bp bn be bi | return .notFound
    let some t ← service.run tp tn te ti | return .notFound
    return .runComparison (compareRunDetails b t)
  | .evaluatedJobs p n => do
    let some d ← service.read p n | return .notFound
    let rows := d.selections.map fun sel =>
      let st := d.latest.bind fun r => (r.builds.find? (·.selection == sel)).map (·.status)
      { name := sel.name, outputs := #[sel.output], selected := true, latestStatus := st : EvaluatedJobRow }
    return .evaluatedJobs rows
  | .aggregateConstituents p n job => do
    let some d ← service.read p n | return .notFound
    let cs := (d.latest.map (·.builds) |>.getD #[]).filterMap fun b =>
      if b.selection.name == job then some (b.selection, some b.status) else none
    return .aggregateConstituents { project := p, name := n, aggregate := job, constituents := cs }
  | .jobAnalytics p n job => do
    let some h ← service.history p n | return .notFound
    let mut pts : Array JobSeriesPoint := #[]
    for run in h.runs do
      if let some ep := run.epoch then
        if let some d ← service.run p n ep run.id then
          for b in d.run.builds do
            if b.selection.name == job then
              let elapsed := match b.timing with
                | some (.finished _ _ e) => e
                | _ => none
              pts := pts.push { epoch := ep, runId := run.id, status := b.status, elapsedMs := elapsed }
    return .jobAnalytics { project := p, name := n, job, points := pts }
  | .stepProgress p n e id sel => do
    let some d ← service.run p n e id | return .notFound
    let some b := findBuild? d sel | return .notFound
    return .stepProgress {
      project := p, name := n, epoch := e, id, selection := sel
      live := b.status == .running, activities := b.activities.getD #[] }
  | .compareSteps bp bn be bi bs tp tn te ti ts => do
    let some bd ← service.run bp bn be bi | return .notFound
    let some td ← service.run tp tn te ti | return .notFound
    let some bb := findBuild? bd bs | return .notFound
    let some tb := findBuild? td ts | return .notFound
    return .stepComparison (compareBuildSteps (bb.activities.getD #[]) (tb.activities.getD #[]))
  | .globalQueue => do
    let ops ← service.operations
    let mut entries : Array GlobalQueueEntry := #[]
    for row in ops.jobsets do
      if let (some ep, some rid, some act) := (row.epoch, row.runId, row.activity) then
        for b in act.builds do
          if b.status == .pending || b.status == .running then
            entries := entries.push {
              position := entries.size + 1, project := row.project, name := row.name
              epoch := ep, runId := rid, selection := b.selection, status := b.status
              priority := 0, worker := b.worker }
    if let .page cat ← service.catalog ⟨none, 64⟩ then
      for run in cat.runs do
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
      | none =>
        ops.machines.map fun m => {
          name := m.name, role := m.role, alive := true
          activeBuilds := m.inUse.getD 0, slots := m.slots.getD 0 }
    return .globalQueue { paused := false, entries, workers }
  | .dependencies p n e id sel => do
    let some d ← service.run p n e id | return .notFound
    let some b := findBuild? d sel | return .notFound
    let direct := match b.declaredInputs with
      | none => #[]
      | some di =>
        (di.sources.map fun s => ⟨b.derivationPath, s, .directBuild, #[]⟩) ++
        (di.derivations.map fun dep => ⟨b.derivationPath, dep.path, .directBuild, dep.outputs⟩)
    return .dependencies {
      project := p, name := n, epoch := e, runId := id, selection := sel
      derivationPath := b.derivationPath, outputPath := b.outputPath
      direct, runtimeReferences := b.outputPath.toArray }
  | .reproduction p n e id sel => do
    let some d ← service.run p n e id | return .notFound
    let some b := findBuild? d sel | return .notFound
    let inputs := match b.declaredInputs with
      | none => #[]
      | some di => di.sources ++ di.derivations.map (·.path)
    return .reproduction {
      project := p, name := n, epoch := e, runId := id, selection := sel
      derivationPath := b.derivationPath
      command := s!"nix-store --realise {b.derivationPath}", inputs }
  | .products p n e id sel => do
    let some d ← service.run p n e id | return .notFound
    let some b := findBuild? d sel | return .notFound
    let items := match b.outputPath with
      | none => #[]
      | some path => #[{
          project := p, name := n, epoch := e, runId := id, selection := sel
          productType := "nix-build", subtype := sel.output
          nameLabel := String.intercalate "." sel.name, storePath := path : BuildProduct }]
    return .products items
  | .channels p js => do
    let summaries ← service.list
    let matching := summaries.filter fun s => s.project == p && js.all (· == s.name)
    if matching.isEmpty then return .notFound
    let mut entries : Array ChannelEntry := #[]
    for s in matching do
      if let some d ← service.read s.project s.name then
        if let (some ep, some run) := (d.epoch, d.latest) then
          for b in run.builds do
            if b.status == .succeeded then
              if let some path := b.outputPath then
                entries := entries.push {
                  project := s.project, jobset := js
                  channelName := s!"{s.project}-{s.name}-{b.selection.output}"
                  epoch := ep, runId := run.id, selection := b.selection, storePath := path }
    return .channels entries
  | .cacheInfo => return .cacheInfo { storeDir, wantMassQuery := true, priority := 30 }
  | .narInfo _ =>
    -- Remote and scheduled gateways have no colocated store reader for real NAR hashes/sizes.
    return .unsupported
  | .adminStatus => return .unsupported

end Hydra.Web.Jobsets.Remote
