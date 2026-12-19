import HydraQueueSQLite.DurableQueue
import HydraCompletionSQLite.Store
import HydraWeb.Jobsets.NamedCatalog
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistrySQLite.RealizationRegistration
import HydraWeb.Jobsets.Recovery
import HydraCompletionSQLiteLaws.Store

open Hydra.Controller Hydra.Web.Jobsets Hydra.Evaluator.Journal

private def busy : Scope := ("fixture", "busy")
private def waiting : Scope := ("fixture", "waiting")

private def configured (scope : Scope) : Jobset := {
  project := scope.1
  name := scope.2
  source := "source"
  selections := #[⟨["job"], "out"⟩] }

private def register (service : DurableService) (scope : Scope) (token : String) : IO DurableReceipt := do
  let .accepted receipt false ← service.register scope token false
    | throw (IO.userError s!"expected a new durable registration for {token}")
  return receipt

open Hydra.Completion in
private def catalog (sqlite database : System.FilePath) : IO Unit := do
  let source := database.addExtension "registrations"
  let ledger := database.addExtension "ledger"
  let config : NamedQueue.Config := {
    ledger, pool := "fixture", resourceLimits := #[⟨"cpu", 4⟩]
    evaluation := .single ⟨"evaluator", 17, 7, #[⟨"cpu", 1⟩]⟩ }
  let registry ← SQLiteJobsetRunRegistry.openRegistry sqlite source
  let intents ← SQLiteRealizationRegistration.openRegistration sqlite source
    DurableQueue.firstRealization DurableQueue.lastRealization
  discard <| SQLite.openGuardedStore sqlite source
  let (gateway, lineage, identity) ← NamedQueue.openSQLiteWithIdentity sqlite source config
    registry (fun drv _ => drv.toUTF8)
  let store := (← ResourceReservedSQLite.openStore sqlite ledger config.pool config.resourceLimits).authority
  let profile : Hydra.Evaluator.Profiles.Profile := { key := "jobs", source := "source" }
  let targets := #[configured busy, configured waiting]
  let durable := gateway.enroll (← openDurable targets registry fun _ => pure {
    profile := profile.key, journalSource := profile.binding "fixture", authority := some "journal"
    operation := some ⟨Array.replicate 32 1⟩, historyEpoch := some "221" })
  let first ← register durable busy "old"
  let key : Key := ⟨first.attempt.invocation, first.attempt.number⟩
  let #[(_, op, offer)] ← NamedQueue.registeredOffers registry config first
    | throw (IO.userError "missing evaluator enrollment")
  let directory := database.addExtension "proposals"
  IO.FS.createDir directory
  let scheduler : DurableQueue.Config := {
    sqlite := some sqlite, registrations := source, ledger, pool := config.pool
    resourceLimits := some config.resourceLimits, proposalDirectory := some directory
    evaluationScopes := #[(Lean.toJson busy).compress] }
  -- The ordinary planner callback must work without any stdout reporting.
  discard <| DurableQueue.run scheduler true
  discard <| DurableQueue.run scheduler true
  let scope : ProposalBatch.Scope := ⟨lineage.identity, identity, config.pool⟩
  let expected : ProposalBatch.Row := ⟨true, key.request, key.generation, op, offer.claimant⟩
  let some batch ← DurableQueue.ProposalFile.reader directory scope
    | throw (IO.userError "missing checked proposal after an empty sweep")
  unless batch.rows == #[expected] do throw (IO.userError "incorrect proposal binding")
  discard <| register durable waiting "other"
  let read := NamedCatalog.read sqlite source config lineage identity targets "237"
  let .page { runs := #[head], next := some next, .. } ← read ⟨none, 1⟩
    | throw (IO.userError "missing catalog cursor")
  unless head.name == waiting.2 && head.evaluation.status.isNone do
    throw (IO.userError "registration alone supplied a status")
  let newest ← register durable busy "new"
  -- With two matching rows, a missing pin must not let the first row
  -- stand in for the registration binding or expose the second row.
  let other := (if identity.startsWith "0" then "1" else "0") ++ (identity.drop 1).toString
  let calls ← IO.mkRef 0
  let page := fun pin => NamedCatalog.scheduledPage sqlite source pin
    #[(Lean.toJson busy).compress.toUTF8] none 2 (fun _ _ => calls.modify (· + 1))
  let .error _ ← (page other).toBaseIO | throw (IO.userError "read another ledger’s registrations")
  unless (← calls.get) == 0 do throw (IO.userError "decoded a registration before checking its pin")
  discard <| page identity
  unless (← calls.get) == 2 do throw (IO.userError "missing original registrations")
  let .page { runs := #[old], next := none, .. } ← read ⟨some next, 1⟩
    | throw (IO.userError "a fresh registration displaced the earlier attempt")
  unless old.handle.id == key.request.toNat && old.evaluation.status == some .pending &&
      old.evaluation.assigned == some true do
    throw (IO.userError "assignment without launch lost its pending status")
  let json := Lean.toJson old.evaluation
  unless (json.getObjVal? "grant").toOption.isNone do
    throw (IO.userError "disclosed a grant by default")
  let winner := fun held => do
    let .page { runs := #[run], .. } ← NamedCatalog.read sqlite source config lineage identity
        targets "237" ⟨some next, 1⟩ true | throw (IO.userError "missing grant page")
    unless run.evaluation.status == some .pending && run.evaluation.assigned == some true &&
        run.evaluation.grant == some ⟨op, offer.claimant, 0, held⟩ do
      throw (IO.userError "pending winner disagrees with exact reservation")
  winner true
  let position := fun (showGrants : Bool) => do
    let .page { runs := #[run], .. } ← NamedCatalog.read sqlite source
        { config with proposalDirectory := some directory } lineage identity targets "237" ⟨some next, 1⟩ showGrants
      | throw (IO.userError "missing proposal page")
    unless showGrants == run.evaluation.grant.isSome do throw (IO.userError "proposal changed grant disclosure")
    return run.evaluation.proposal
  unless (← position true) == some ⟨batch.token, 1⟩ && (← position false).isNone do
    throw (IO.userError "wrong order or disclosed a proposal without a grant")
  let write := DurableQueue.ProposalFile.writer directory
  for different in [{scope with activation := other}, {scope with history := ""}, {scope with pool := "other"}] do
    write different #[expected]
    unless (← position true).isNone do throw (IO.userError "accepted an unrelated proposal history")
  for row in [{expected with evaluation := false}, {expected with request := key.request + 1},
      {expected with generation := key.generation + 1}, {expected with operation := op + 1},
      {expected with claimant := offer.claimant + 1}] do
    write scope #[row]
    unless (← position true).isNone do throw (IO.userError "accepted a crossed proposal")
  write scope #[expected, expected]
  unless (← position true).isNone do throw (IO.userError "duplicate proposal key")
  write scope #[{expected with request := key.request + 1}, expected]
  unless (← position true).map (·.position) == some 1 do throw (IO.userError "disclosed a hidden proposal")
  -- A second genuine batch visits the two fresh registrations in source
  -- order. Catalog rows arrive in the opposite order. One scope is hidden
  -- when the gateway is configured for just the last registration.
  discard <| DurableQueue.run { scheduler with
    evaluationScopes := #[(Lean.toJson waiting).compress, (Lean.toJson busy).compress] } true
  let filtered := fun visible => NamedCatalog.read sqlite source {config with proposalDirectory := some directory}
    lineage identity visible "237" ⟨none, 3⟩ true
  let .page allPage ← filtered targets | throw (IO.userError "missing full page")
  unless allPage.runs.map (fun r => r.evaluation.proposal.map (·.position)) == #[some 2, some 1, none] do
    throw (IO.userError "lost proposal order")
  let .page onePage ← filtered #[configured busy] | throw (IO.userError "missing filtered page")
  unless onePage.runs.map (fun r => r.evaluation.proposal.map (·.position)) == #[some 1, none] do
    throw (IO.userError "disclosed a proposal outside the visible scopes")
  unless ← store.release key 0 do throw (IO.userError "missing grant reservation")
  winner false
  let .expired ← read ⟨some { next with scope := "238" }, 1⟩
    | throw (IO.userError "continued a different catalog")
  let .grant (.recorded (.granted 1)) ← store.grant key 18 { offer with expected := some 0 }
    | throw (IO.userError "missing successor")
  let .committed ← store.resolve key offer.claimant 1 .failed
    | throw (IO.userError "successor decision missing")
  let .error _ ← (read ⟨some next, 1⟩).toBaseIO
    | throw (IO.userError "attributed a successor decision to the original enrollment")
  -- The lookahead row determines continuation only. Registering an intent
  -- from the decoder cannot change the snapshot that supplied this page.
  let evidence := "job evidence".toUTF8
  let select := fun (attempt : Attempt) => intents.ensure ⟨⟨attempt, ["job"], "out"⟩, 0, evidence⟩
  let .registered _ ← select first.attempt | throw (IO.userError "missing lookahead intent")
  let .registered _ ← select { newest.attempt with number := 1 }
    | throw (IO.userError "missing later attempt")
  let headPage := NamedCatalog.scheduledPage sqlite source identity
    #[(Lean.toJson busy).compress.toUTF8] none 1 fun _ _ => select newest.attempt
  let (#[.registered newestKey], true, #[], _) ← headPage
    | throw (IO.userError "observed a later intent or one outside the page")
  let (#[.registered sameKey], true, #[(intent, observed)], _) ← headPage
    | throw (IO.userError "missing selected intent on the next read")
  unless sameKey == newestKey && observed == newestKey && intent.origin.attempt == newest.attempt &&
      intent.evidence == evidence do
    throw (IO.userError "catalog changed the selected registration")
  IO.println "Named catalog preserved the earlier attempt and rejected a successor decision."

private def waitUntil (condition : BaseIO Bool) (timeout : Nat) : BaseIO Bool := do
  let deadline := (← IO.monoMsNow) + timeout
  repeat
    if ← condition then return true
    if (← IO.checkCanceled) || deadline ≤ (← IO.monoMsNow) then return false
    IO.sleep 10

/-- A fixed scan must keep the receipt from Latest across page failures.
Use real SQLite rows with a gap between scoped invocations. Interpose only
at the registry read port, including a changed binding at the same key. -/
private def fixedCut (sqlite database : System.FilePath) : IO Unit := do
  let registry ← SQLiteJobsetRunRegistry.openRegistry sqlite (database.addExtension "cut")
  let targets := #[configured busy, configured waiting]
  let resolve : Jobset → IO ProducerBinding := fun _ => pure
    { profile := "fixture", journalSource := "original".toUTF8 }
  let source ← openDurable targets registry resolve
  let a ← register source busy "first"
  discard <| register source waiting "other-scope"
  let b ← register source busy "second"
  let c ← register source busy "third"
  let last ← register source busy "through"
  let later ← openDurable targets registry fun _ =>
    pure { profile := "fixture", journalSource := "newer".toUTF8 }
  let latest ← Std.Mutex.new 0
  let cursors ← IO.mkRef (#[] : Array UInt64)
  let submissions ← IO.mkRef (#[] : Array DurableReceipt)
  let service ← openDurable targets { registry with
    latest := fun scope => do
      if (← latest.atomically (modifyGet fun n => (n, n + 1))) > 0 then return none
      let head ← registry.latest scope
      discard <| register later busy "after-cut"
      return head
    page := fun scope after limit => do
      let index ← cursors.modifyGet fun seen => (seen.size, seen.push after)
      let rows ← registry.page scope after limit
      match index with
      | 0 => return #[]
      | 1 => throw (IO.userError "interrupted page")
      | 2 => return rows.extract 0 2
      | 3 | 4 =>
        let #[before, high, newer] := rows | throw (IO.userError "unexpected recovery window")
        if index == 3 then return #[before, newer]
        return #[before, (high.1, { high.2 with binding := newer.2.binding })]
      | _ => return rows } resolve
  let recovery ← Recovery.create
  recovery.withPolling #[busy] service (fun run => do
      submissions.modify (·.push run)
      return true) do
    unless ← waitUntil (latest.atomically do return (← get) > 1) 20000 do
      throw (IO.userError "recovery failed to finish the original window")
    let k := b.attempt.invocation
    unless (← cursors.get) == #[0, 0, 0, k, k, k] && (← submissions.get) == #[a, b, c, last] do
      throw (IO.userError "recovery dropped its cut or submitted from a contradictory page")

private structure Sweep where
  refusals : Nat := 0
  accepted : Array (Scope × String × Attempt) := #[]
  released : Bool := true

private def run (sqlite database : System.FilePath) : IO Unit := do
  let registry ← SQLiteJobsetRunRegistry.openRegistry sqlite database
  let durable ← openDurable #[configured busy, configured waiting] registry fun _ =>
    pure { profile := "fixture", journalSource := "retained-source".toUTF8 }
  -- A malformed fresh candidate must not leave an unreadable registration.
  let malformed ← openDurable #[configured busy] registry fun _ =>
    pure {
      profile := "fixture"
      journalSource := "retained-source".toUTF8
      operation := some ⟨Array.replicate 31 0⟩ }
  let .error _ ← (malformed.register busy "pressure-0" false).toBaseIO
    | throw (IO.userError "accepted a malformed operation token")
  unless (← durable.latest busy).isNone do
    throw (IO.userError "invalid operation consumed a registration")
  let pressure ← (List.range 4).mapM fun index => register durable busy s!"pressure-{index}"
  -- Fill the first page without asking for a fifth coordinator slot yet.
  let accounted ← (List.range 4).mapM fun index => register durable busy s!"accounted-{index}"
  let nextBusy ← register durable busy "next-pressure-page"
  let retained ← register durable waiting "wait-for-capacity"
  let .page { source := .registry, runs := #[row], next := some _, .. } ←
      NamedCatalog.readRegistry sqlite database #[configured busy] "249" ⟨none, 1⟩
    | throw (IO.userError "missing registry-only catalog")
  unless row.handle.id == nextBusy.attempt.invocation.toNat && row.evaluation.status.isNone &&
      row.evaluation.request.isNone && row.evaluation.assigned.isNone && row.builds.isEmpty do
    throw (IO.userError "registry-only observation changed scope or inferred progress")
  let recovery ← Recovery.create
  for receipt in accounted do
    unless ← recovery.schedule receipt (fun _ => pure true) do
      throw (IO.userError "could not seed previously accounted receipts")
    unless ← waitUntil (return !(← recovery.isActive receipt.attempt)) 5000 do
      throw (IO.userError "accounted receipt did not finish")
  let sweep ← Std.Mutex.new ({} : Sweep)
  let submit := fun (receipt : DurableReceipt) => do
    let before ← sweep.atomically get
    let scheduled ← recovery.schedule receipt (automatic := true) fun work => do
      if work.scope == waiting then return true
      -- The busy scope can refill all its slots on each subsequent sweep.
      -- Each wave returns an inconclusive result after the other scope defers.
      discard <| waitUntil (sweep.atomically do return (← get).refusals > before.refusals) 12000
      return false
    if scheduled then
      sweep.atomically do
        modify fun observed =>
          { observed with accepted := observed.accepted.push (receipt.scope, receipt.triggerId, receipt.attempt) }
    else if receipt.scope == waiting then
      sweep.atomically do modify fun observed => { observed with refusals := observed.refusals + 1 }
      let released ← waitUntil (pressure.allM fun run => return !(← recovery.isActive run.attempt)) 5000
      unless released do sweep.atomically do modify fun observed => { observed with released := false }
    return scheduled
  recovery.withPolling #[busy, waiting] durable submit do
    let initialPageSize := pressure.length + accounted.length
    unless ← waitUntil (sweep.atomically do return (← get).accepted.size > initialPageSize) 18000 do
      throw (IO.userError "the sweep never offered a receipt after releasing coordinator capacity")
    let observed ← sweep.atomically get
    let expected := some (retained.scope, retained.triggerId, retained.attempt)
    unless observed.released && observed.refusals == 1 && observed.accepted[initialPageSize]? == expected do
      throw (IO.userError "the busy scope reacquired capacity before the exact deferred receipt")
    let next := some (nextBusy.scope, nextBusy.triggerId, nextBusy.attempt)
    unless ← waitUntil (sweep.atomically do return (← get).accepted[initialPageSize + 1]? == next) 12000 do
      throw (IO.userError "scope rotation did not resume after the deferred receipt recovered")
  let .accepted replayed true ← durable.register waiting retained.triggerId false
    | throw (IO.userError "exact replay lost the original waiting trigger")
  unless replayed.attempt == retained.attempt &&
      replayed.binding.producer.journalSource.data == retained.binding.producer.journalSource.data do
    throw (IO.userError "recovery changed the retained attempt or source binding")
  IO.println "The exact deferred receipt recovered before the busy scope could refill its slots."

def main : List String → IO Unit
  | [sqlite, database] => do
    catalog sqlite database
    fixedCut sqlite database
    run sqlite database
  | _ => throw (IO.userError "expected SQLITE DATABASE")
