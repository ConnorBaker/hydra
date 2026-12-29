import HydraDeliveryPostgres.NamedDelivery.Managed.PlacementSet
import HydraElasticityPostgres.Managed
import HydraQueueNix.NamedPlacement.Offer
import HydraQueue.NamedEvaluationMaterialization.Codec
import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import HydraDeliveryPostgresLaws.NamedDelivery.Managed
import HydraQueuePostgresLaws.NamedRealizationConsumer
import HydraTestSupport.Assertions

open Hydra Hydra.Completion Hydra.Controller Hydra.Controller.DurableQueue
open Hydra.TestSupport (check reject)
open NamedEvaluationMaterialization RealizationHandoff PostgresAdmission PostgresAdmission.Identity
open WarmPool.Postgres NamedRealizationConsumer.Postgres.ManagedObservation

private def limits : Array ResourceReservation.Limit := #[⟨"a", 1⟩, ⟨"b", 1⟩]

private def rule : Rule := {
  authority := "journal", profile := "consumer", name := ["ci", "release"], output := "out"
  originStore := "local", placements := #[
    ⟨"left", "builder-a", 81, 19, "ci", "local", #[⟨"a", 1⟩]⟩,
    ⟨"right", "builder-b", 82, 20, "ci", "local", #[⟨"b", 1⟩]⟩] }

private def selected (n : UInt64) : IO SelectedIntent := do
  let report : ReportMaterialization.AcceptedReport RemoteEvaluationWork.GrantCall ByteArray String :=
    ⟨⟨n, 0⟩, ⟨⟨⟨n, 0⟩, 3, ⟨4, none, "producer"⟩⟩, "input".toUTF8, rule.authority⟩,
      2, rule.name, ⟨"/nix/store/early.drv", #[(rule.output, some "/nix/store/result")]⟩⟩
  let bytes ← IO.ofExcept (renderEvidence (NamedPlacement.encodeOffer limits) #[rule] 3 0 report rule.output)
  return report.intent (fun _ _ => bytes) rule.output

-- The fixture stores synthetic bytes. Require the exact dispatch as well
-- as the bytes, just as a caller must for its domain-specific decoder.
private def decode (expected : Agent.Control.DispatchHandle) (payload : ByteArray)
    (h : Agent.Control.DispatchHandle) (bytes : ByteArray) : Option { found // found = h } :=
  if exact : expected = h then
    if payload == bytes then some ⟨expected, exact⟩ else none
  else none

-- This canonical version-two fixture describes a synthetic observation.
-- No live store or artifact is required for the issuer's historical check.
private def nativePayload (h : Agent.Control.DispatchHandle) : ByteArray :=
  let d := h.dispatch
  let result : Agent.NativeResult.Result :=
    ⟨"/nix/store/early.drv", "out", "local", "/nix/store", "/nix/store/result", "fixture", 7⟩
  let binding := Lean.Json.mkObj [("request", Lean.toJson h.key.request),
    ("generation", Lean.toJson h.key.generation), ("claimant", Lean.toJson d.claimant),
    ("operation", Lean.toJson d.operation), ("assignment", Lean.toJson d.assignment),
    ("descriptor", Lean.toJson d.descriptor)]
  (Lean.Json.mkObj [("binding", binding), ("version", Lean.toJson 2),
    ("result", Lean.toJson result),
    ("closureSha256", Lean.toJson (String.ofList (List.replicate 64 '0')))]).compress.toUTF8

private def claim (tx : Sql.Postgres.Transaction) (c : Identity.Config) (fleet : WarmPool.Postgres.Config)
    (item : SelectedIntent) (h : Agent.Control.DispatchHandle) : IO (IO Unit) := do
  let claimant := h.dispatch.claimant
  let pool ← Managed.reopen tx fleet claimant
  let some journal := pool.journal.managed | throw (IO.userError "missing launch journal")
  let gate ← Managed.openLedger tx fleet
  let original ← IO.ofExcept (Agent.WorkerInstance.parse "original")
  let replacement ← IO.ofExcept (Agent.WorkerInstance.parse "replacement")
  let occurrence : Agent.Recovery.ExecutionIdentity := ⟨"boundary", "original-claim"⟩
  let quiet : Agent.Recovery.Quiescence := ⟨occurrence, "whole-action-joined"⟩
  let recover := NamedDelivery.Postgres.Managed.readRetiredPlacement tx c fleet.wireHistory
    fleet.scope rule item h.key
  gate.reopen claimant original
  let .acquired ← pool.claimAt (fleet.route claimant) original h occurrence
    | throw (IO.userError "missing current actor claim")
  let readOnly : Sql.Postgres.Transaction := fun sql ro => do
    unless ro do throw (IO.userError "locked journal for an unfinished result")
    tx ("SET LOCAL ROLE placement_observer; " ++ sql) true
  check (← NamedDelivery.Postgres.Managed.readRetiredPlacement readOnly c fleet.wireHistory
    fleet.scope rule item h.key).isNone "disclosed an unfinished result"
  return do
    let .error (.userError "managed launch has not retired") ← recover.toBaseIO
      | throw (IO.userError "accepted unretired launch")
    let .claimed ← pool.journal.retire h
      | throw (IO.userError "missing claimed retirement")
    let .error (.userError "missing original drain evidence") ← recover.toBaseIO
      | throw (IO.userError "accepted undrained retirement")
    check (!(← journal.recordQuiet h {quiet with identity.occurrence := "crossed"}))
      "crossed occurrence supplied drain evidence"
    check (← journal.recordQuiet h quiet) "missing drain evidence"
    let historical := fun held => do
      let some seen ← recover | throw (IO.userError "missing original occurrence")
      check (seen.actor == original && seen.quiet == quiet && seen.result.index.val == 1 &&
        seen.result.grant.held == held && seen.result.evidence.encode == nativePayload h)
        "wrong original actor, occurrence or receipt"
    historical true
    check (← pool.store.release h.key 0) "missing original release"
    gate.reopen claimant replacement
    check ((← Managed.admitted tx fleet claimant) == some replacement) "replacement did not enter"
    historical false
    -- Damage protected state in the fixture only. The current gate must
    -- never supply a fallback for an unreadable original instance.
    let actorBytes := fun bytes => discard <| tx s!"UPDATE hydra_resource_reserved.launches
      SET instance = decode('{Sql.encodeBlob bytes}', 'hex') WHERE request_id = {h.key.request}
      AND generation = {h.key.generation} AND assignment = 0" false
    actorBytes (ByteArray.mk #[255])
    reject recover
    actorBytes original.text.toUTF8
    historical false
    let change := fun handle => discard <| tx s!"UPDATE hydra_resource_reserved.recoverable_requests
      SET success_reference = decode('{Sql.encodeBlob (nativePayload handle)}', 'hex')
      WHERE request_id = {h.key.request} AND generation = {h.key.generation}" false
    change {h with dispatch.operation := 81}
    let .error (.userError "invalid managed terminal evidence") ← recover.toBaseIO
      | throw (IO.userError "accepted receipt for the other operation")
    change h
    historical false

def main (args : List String) : IO Unit := do
  let [psql] := args | throw (IO.userError "expected psql")
  let tx := Sql.Postgres.transactionOn {cmd := psql}
  let fleet ← Managed.provision tx ⟨"", String.ofList (List.replicate 64 'c'), "warm",
    limits, String.ofList (List.replicate 64 'a'), #[20, 19]⟩
  let pool ← Managed.reopen tx fleet 19
  let some pin := pool.store.lineage | throw (IO.userError "missing ledger")
  let c : Identity.Config := ⟨pin, ← freshOrigin, fleet.pool, limits, #[], none, none⟩
  discard <| PostgresJobsetRunRegistry.openWith tx
  let registry ← PostgresRealizationRegistration.openWith tx firstRealization lastRealization
  provisionSource tx c
  provisionLedger tx tx c .managedWarm
  provisionCaller tx tx c .managedWarm
  provisionEnrollment tx tx c .managedWarm
  let schemas := "hydra_jobset_run_registry, hydra_realization_registration, hydra_resource_reserved,
    hydra_grant_proposals"
  discard <| tx s!"CREATE ROLE placement_observer NOLOGIN;
    GRANT USAGE ON SCHEMA {schemas} TO placement_observer;
    GRANT SELECT ON ALL TABLES IN SCHEMA {schemas} TO placement_observer" false
  let read := fun sql => tx ("SET LOCAL ROLE placement_observer; " ++ sql) true
  let observe := NamedRealizationConsumer.Postgres.ManagedObservation.observe read
  -- Compare only quiescent histories. Never combine point reads into an observation.
  let comparePoints := fun {item key} (o : Observation rule c.limits item key) => do
    for i in List.finRange rule.placements.size do
      let point ← ResourceReservedPostgres.Decision.read
        (Sql.Postgres.readOnlyTx "write during comparison" read) pin c.pool limits
        (o.inputs i).call .managedWarm
      check (decide (point = o.views i)) s!"changed comparison at {i.val}"
  let seen := observe c fleet.wireHistory fleet.scope rule
  let register : UInt64 → IO (SelectedIntent × Key) := fun n => do
    let item ← selected n
    let .registered key ← registry.ensure item | throw (IO.userError "missing child key")
    let .error (.userError err) ← (seen item key).toBaseIO
      | throw (IO.userError "expected fresh unenrolled child")
    check (err.contains "fresh unenrolled child") "lost fresh child diagnostic"
    discard <| Enrollment.retainRegistered tx c rule item key
    return (item, key)
  let (item, key) ← register 1
  let inspect := seen item key
  let fresh ← inspect
  comparePoints fresh
  let a := (fresh.inputs ⟨0, by decide⟩).call
  let b := (fresh.inputs ⟨1, by decide⟩).call
  let result := fun expected bytes =>
    readPlacementResult (Evidence := fun h => { found // found = h })
      (decode expected bytes) read c fleet.wireHistory fleet.scope rule
  let payload := nativePayload (b.handle 0)
  let recover := result (b.handle 0) payload item key
  let withheld := fun state => do
    let ⟨o, none⟩ ← recover | throw (IO.userError "premature result")
    check (decide (o.entry = state)) "lost decision without a result"
  let successful := fun held => do
    let ⟨o, some r⟩ ← recover | throw (IO.userError "missing successful result")
    check (r.index.val == 1 && r.grant.held == held && r.evidence.val == b.handle 0 &&
      (o.views ⟨0, by decide⟩).receipt == some (.recorded .rejected)) "crossed winner or lost refusal"
  let submit := fun (call : ResourceReservedPostgres.Decision.Call) =>
    pool.store.grant call.key call.operation call.request
  check (fresh.winner.isNone && decide (fresh.entry = .unknown) &&
    (Array.ofFn fresh.views).all (·.receipt.isNone)) "fabricated initial comparison"
  withheld .unknown
  let .grant (.recorded .rejected) ← submit a | throw (IO.userError "missing early refusal")
  let early ← inspect
  comparePoints early
  check (early.winner.isNone && decide (early.entry = .unknown) &&
    (early.views ⟨0, by decide⟩).receipt == some (.recorded .rejected)) "lost early refusal"
  withheld .unknown
  pool.store.reserve key
  let pending ← inspect
  comparePoints pending
  check (pending.winner.isNone && decide (pending.entry = .pending none)) "invented winner"
  withheld (.pending none)
  let .grant (.recorded (.granted 0)) ← submit b | throw (IO.userError "missing second grant")
  let live ← inspect
  comparePoints live
  let some (i, g) := live.winner | throw (IO.userError "missing winner")
  check (i.val == 1 && g.held && g.row.call == b && decide (live.entry = .pending (some 0)))
    "wrong assigned alternative"
  withheld (.pending (some 0))
  let settle ← claim tx c fleet item (b.handle 0)
  let .committed ← pool.store.resolve key b.request.claimant 0 (.succeeded payload)
    | throw (IO.userError "missing terminal decision")
  let decided ← inspect
  comparePoints decided
  check (decide (decided.entry = .terminal 0 .succeeded) && decided.winner.any (·.2.held))
    "terminal decision lost charge"
  successful true
  reject (result (a.handle 0) payload item key)
  reject (result ({b with operation := a.operation}.handle 0) payload item key)
  reject (result (b.handle 1) payload item key)
  reject (result (b.handle 0) "invalid".toUTF8 item key)
  reject (result (b.handle 0) payload {item with ordinal := 9} key)
  let retire := fun (call : ResourceReservedPostgres.Decision.Call) => do
    let dispatch : GrantRecovery.Dispatch UInt64 UInt64 String :=
      ⟨call.operation, call.request.claimant, 0, call.request.descriptor⟩
    check ((← pool.journal.retire ⟨call.key, dispatch⟩) == .unused && (← pool.store.release call.key 0))
      "missing unused settlement"
  settle
  successful false
  let historical ← inspect
  comparePoints historical
  let some (j, old) := historical.winner | throw (IO.userError "lost historical winner")
  check (j == i && !old.held && old.row.call == b && decide (historical.entry = decided.entry))
    "settlement changed attribution"
  reject (observe c fleet.scope fleet.wireHistory rule item key)
  reject (observe {c with origin := ← freshOrigin} fleet.wireHistory fleet.scope rule item key)
  reject (seen {item with ordinal := 8} key)
  reject (seen item ⟨key.request, 1⟩)
  let (other, next) ← register 2
  reject (seen other key)
  reject (seen item next)
  pool.store.reserve next
  let left := {a with key := next}
  let right := {b with key := next}
  let peer ← IO.asTask (prio := .dedicated) (submit right)
  let first ← submit left
  let second ← IO.ofExcept (← IO.wait peer)
  let winner ← match first, second with
    | .grant (.recorded (.granted 0)), .grant (.recorded .rejected) => pure left
    | .grant (.recorded .rejected), .grant (.recorded (.granted 0)) => pure right
    | _, _ => throw (IO.userError "expected one comparison to win")
  let .committed ← pool.store.resolve next winner.request.claimant 0 .failed
    | throw (IO.userError "missing failed assignment")
  let failed ← seen other next
  comparePoints failed
  check (decide (failed.entry = .terminal 0 .failed) &&
    failed.winner.any (fun pair => pair.2.row.call == winner)) "changed racing winner"
  let ⟨_, none⟩ ← result (winner.handle 0) payload other next
    | throw (IO.userError "exposed a result after failure")
  retire winner
  let .grant (.recorded .rejected) ← submit {winner with operation := 99}
    | throw (IO.userError "missing unrostered refusal")
  reject (seen other next)
  -- Supersede a held grant on an enrolled alternative. The original call
  -- for the replacement operation conflicts with its new predecessor stamp.
  let (replanned, replacement) ← register 4
  pool.store.reserve replacement
  let offers ← seen replanned replacement
  let prev := (offers.inputs ⟨0, by decide⟩).call
  let newer := callAt (offers.inputs ⟨1, by decide⟩).call 1
  let .grant (.recorded (.granted 0)) ← submit prev | throw (IO.userError "missing predecessor")
  let .grant (.recorded (.granted 1)) ← submit newer | throw (IO.userError "missing replacement")
  let replaced ← seen replanned replacement
  comparePoints replaced
  check (replaced.winner.any (fun pair => pair.2.row.call == newer && pair.2.held) &&
    (replaced.views ⟨0, by decide⟩).charged == some true &&
    (replaced.views ⟨1, by decide⟩).receipt == some .conflict &&
    (replaced.views ⟨1, by decide⟩).charged.isNone) "changed replacement comparison"
  check ((← pool.journal.retire (newer.handle 1)) == .unused && (← pool.store.release replacement 1))
    "missing replacement settlement"
  let settled ← seen replanned replacement
  comparePoints settled
  check (settled.winner.any (fun pair => !pair.2.held) &&
    (settled.views ⟨0, by decide⟩).charged == some true) "release dropped a superseded charge"
  retire prev
  -- Interpose a new winner between lookup and the final decision read.
  let (moving, child) ← register 3
  pool.store.reserve child
  let switched ← IO.mkRef false
  let right := {b with key := child}
  let interpose := fun sql => do
    let result ← read sql
    unless ← switched.get do
      switched.set true
      let .grant (.recorded (.granted 0)) ← submit right
        | throw (IO.userError "grant during lookup failed")
    return result
  let cut ← NamedRealizationConsumer.Postgres.ManagedObservation.observe interpose c
    fleet.wireHistory fleet.scope rule moving child
  check (← switched.get) "winner interposition did not run"
  check (cut.winner.any (fun pair => pair.1.val == 1 && pair.2.row.call == right))
    "decision did not use the final statement"
  comparePoints cut
  let .grant (.recorded (.granted 1)) ← pool.store.grant child 99 {a.request with expected := some 0}
    | throw (IO.userError "missing superseding grant")
  reject (seen moving child)
  reject (result (right.handle 0) payload moving child)

  -- Damage each independent source outside the protected writer protocol.
  let slots := "hydra_resource_reserved.slot_grants"
  let whereKey := s!"WHERE request_id = {key.request} AND generation = 0"
  let patch := fun change => discard (tx change false)
  patch s!"UPDATE {slots} SET charges = ARRAY[0,NULL]::bigint[] {whereKey} AND operation = 81"
  reject inspect
  patch s!"UPDATE {slots} SET charges = ARRAY[1,0]::bigint[] {whereKey} AND operation = 81"
  reject inspect
  let shifted := "'[0:1]={1,NULL}'::bigint[]"
  patch s!"UPDATE {slots} SET charges = {shifted} {whereKey} AND operation = 81"
  reject inspect
  patch s!"UPDATE {slots} SET charges = ARRAY[1,NULL]::bigint[] {whereKey} AND operation = 81"
  discard inspect
  patch s!"UPDATE {slots} SET charges = ARRAY[1,1]::bigint[] {whereKey} AND operation = 82"
  reject inspect
  patch s!"UPDATE {slots} SET charges = ARRAY[NULL,1]::bigint[] {whereKey} AND operation = 82"
  discard inspect
  let grants := "hydra_resource_reserved.recoverable_grants"
  patch s!"UPDATE {grants} SET claimant = 20 {whereKey} AND operation = 81"
  reject inspect
  patch s!"UPDATE {grants} SET claimant = 19 {whereKey} AND operation = 81"
  discard inspect
  let requests := "hydra_resource_reserved.recoverable_requests"
  -- A winning pointer need not satisfy a foreign key. It must still
  -- identify an assignment, not an absent row or an enrolled refusal.
  for invalid in [99, 81] do
    patch s!"UPDATE {requests} SET winning_operation = {invalid} {whereKey}"
    reject inspect
  patch s!"UPDATE {requests} SET winning_operation = 82 {whereKey}"
  comparePoints (← inspect)
  -- Simulate a history that violates terminal immutability between
  -- the grouped decision and the independent receipt recovery.
  let regressions ← IO.mkRef 0
  let regress := fun sql => do
    let response ← read sql
    if sql.contains "WITH expected(idx, operation, evidence, charges, decision)" then
      regressions.modify (· + 1)
      patch s!"UPDATE {requests} SET state = 'failed', success_reference = NULL {whereKey}"
    return response
  let .error (.userError "missing successful placement receipt") ←
      (readPlacementResult (Evidence := fun h => { found // found = h })
        (decode (b.handle 0) payload) regress c fleet.wireHistory fleet.scope rule item key).toBaseIO
    | throw (IO.userError "lost a confirmed success without rejecting the receipt read")
  check ((← regressions.get) == 1) "expected exactly one decision/receipt interposition"
  patch s!"UPDATE {requests} SET state = 'succeeded',
    success_reference = decode('{Sql.encodeBlob payload}', 'hex') {whereKey}"
  successful false
  let enrolled := "hydra_resource_reserved.proposal_enrollment"
  patch s!"INSERT INTO {enrolled} SELECT scope, request_id, generation, 99, evidence
    FROM {enrolled} {whereKey} AND operation = 81"
  reject inspect
  reject recover
  IO.println "checked read-only grouped placement decisions"
