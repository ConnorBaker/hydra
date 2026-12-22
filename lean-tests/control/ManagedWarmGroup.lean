import HydraQueuePostgres.RegistrationAdmission.ManagedWarm
import HydraPlacement.Snapshot
import HydraElasticityPostgres.Managed
import HydraQueueNix.NamedPlacement.Offer
import HydraQueue.NamedEvaluationMaterialization.Codec
import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import HydraQueuePostgresLaws.NamedRealizationConsumer
import HydraQueuePostgresLaws.RegistrationAdmission

open Hydra Hydra.Completion Hydra.Controller Hydra.Controller.DurableQueue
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

private def reject (op : IO α) : IO Unit := do
  let .error _ ← op.toBaseIO | throw (IO.userError "accepted inconsistent decision")

private def check (ok : Bool) (reason : String) : IO Unit :=
  unless ok do throw (IO.userError reason)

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
  let read := fun sql => tx sql true
  let observe := NamedRealizationConsumer.Postgres.ManagedObservation.observe read
  let seen := observe c fleet.wireHistory fleet.scope rule
  let register : UInt64 → IO (SelectedIntent × Key) := fun n => do
    let item ← selected n
    let .registered key ← registry.ensure item | throw (IO.userError "missing child key")
    reject (seen item key)
    discard <| Enrollment.retainRegistered tx c rule item key
    return (item, key)
  let (item, key) ← register 1
  let inspect := seen item key
  let fresh ← inspect
  let a := (fresh.inputs ⟨0, by decide⟩).call
  let b := (fresh.inputs ⟨1, by decide⟩).call
  let roster := scope tx tx c .managedWarm
  let guarded := PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger tx roster) roster
  let journal ← PostgresGrantProposalJournal.recoverWith guarded (PostgresAdmission.journalName roster)
  let gate ← Managed.openLedger tx fleet
  let original ← IO.ofExcept (Agent.WorkerInstance.parse "original")
  let replacement ← IO.ofExcept (Agent.WorkerInstance.parse "replacement")
  let sends ← IO.mkRef (#[] : Array Agent.Control.DispatchHandle)
  let owner (id : UInt64) : NamedRealizationConsumer.Postgres.ManagedWarm.Owner := {
    writer := tx, pool := fleet.pool, limits, store := pool.store, claimant := id, scope := fleet.scope
    supports := fun _ => true
    challenge := do return (← Managed.admitted tx fleet id) == some original
    verify := fun row => check (row.call.request.claimant == id) "wrong claimant"
    transport := ⟨fun _ h _ => do
      sends.modify (·.push h)
      return .error (.unobserved (IO.userError "cut at worker"))⟩
    accept := fun _ _ => false }
  let lane : PostgresAdmission.ManagedWarm.Lane := {
    rule, verifyPolicy := pin.verify
    authenticate item _ := do
      check (item == (← selected item.origin.attempt.invocation)) "wrong selection" }
  let g : PostgresAdmission.ManagedWarm.Group := {
    writer := tx, config := c, history := fleet.wireHistory, scope := fleet.scope
    claimants := #[19, 20], owners := #[owner 19, owner 20], lanes := #[lane]
    attach guarded := do
      let opened ← Managed.reopen guarded fleet 19
      return (opened.store, opened.capacity) }
  reject (g.verify 8)
  HeldRound.Postgres.Cursor.provision tx pin fleet.pool limits
    #[.realization firstRealization lastRealization #[19, 20]] .managedWarm
  g.verify 8
  reject ({g with owners := g.owners.reverse}.verify 8)
  let pass := fun (candidate : PostgresAdmission.ManagedWarm.Group) =>
    candidate.admit 8 (fun s => pure s.plan) fun events => do
      for ev in events do
        match ev with
        | .pendingReadFailed e | .candidateReadFailed e | .authorizationFailed _ e => throw e
        | _ => pure ()
  pass g
  check ((← journal.pending).isEmpty && (← inspect).winner.isNone) "cold grant"
  gate.reopen 20 original
  check (!(← g.eligible a) && (← g.eligible b)) "wrong offered claimant"
  reject ({g with lanes := #[{lane with authenticate := fun _ _ => throw (IO.userError "crossed transfer")}]}.eligible b)
  let interrupted := {g with attach := fun guarded => do
    let (store, capacity) ← g.attach guarded
    return ({store with reserve := fun k => do
      store.reserve k
      gate.reopen 20 replacement}, capacity)}
  pass interrupted
  check ((← journal.pending) == #[b] && (← inspect).winner.isNone) "lost pending proposal"
  gate.reopen 19 original
  pass g
  check ((← journal.pending) == #[b] && (← inspect).winner.isNone) "rerouted pending proposal"
  gate.reopen 20 original
  let lost := {g with attach := fun guarded => do
    let (store, capacity) ← g.attach guarded
    return ({store with grant := fun k op req => do
      discard <| store.grant k op req
      throw (IO.userError "lost grant reply")}, capacity)}
  pass lost
  check ((← journal.pending) == #[b] && (← inspect).winner.isSome) "missing durable response"
  gate.reopen 20 replacement
  pass g
  let some (i, win) := (← inspect).winner | throw (IO.userError "missing retry grant")
  check (i.val == 1 && win.row.call == b && win.held && (← journal.pending).isEmpty)
    "lost original operation"
  let (second, other) ← register 2
  for _ in [:2] do pass g
  let some (j, next) := (← seen second other).winner | throw (IO.userError "missing second grant")
  check (j.val == 0 && next.held) "wrong second claimant"
  reject (g.visitPage 8)
  check ((← sends.get) == #[dispatch next.row.call 0]) "failed hold hid its peer or crossed a route"
  gate.reopen 20 original
  sends.set #[]
  reject (g.visitPage 8)
  let all ← sends.get
  check (all.size == 2 && all.contains (dispatch b 0) && all.contains (dispatch next.row.call 0))
    "shared held cursor omitted a winner"

  -- The endpoint is a fixture. The launch permission, actor, occurrence,
  -- grant and comparison all come from the protected writer.
  let worker ← Managed.reopen tx fleet 20
  let route := fleet.route 20
  let h := dispatch b 0
  let occurrence : Agent.Recovery.ExecutionIdentity := ⟨"group", "held"⟩
  let .acquired ← worker.claimAt route original h.key h.dispatch occurrence
    | throw (IO.userError "missing grouped launch permission")
  let serving ← IO.mkRef (original, occurrence)
  let answering := fun (id : UInt64) => {owner id with
    verify := fun row => do
      check (row.call.request.claimant == id) "crossed claimant"
      if id == 20 then
        let (actor, identity) ← serving.get
        let actual := dispatch row.call row.assignment
        check (← worker.readLaunchableAt route actor actual.key actual.dispatch identity).isSome
          "unconfirmed held launch"
    transport := ⟨fun _ target command => do
      sends.modify (·.push target)
      match command with
      | .bind => return .ok (.binding .bound)
      | .observe => return .ok (.observation (some ⟨.active, none⟩))
      | _ => return .error (.unobserved (IO.userError "unexpected command"))⟩}
  let active := {g with owners := #[answering 19, answering 20]}
  sends.set #[]
  active.visitPage 8
  let actual ← sends.get
  check (actual.size == 4 && (actual.filter (· == h)).size == 2 &&
    (actual.filter (· == dispatch next.row.call 0)).size == 2) "changed active dispatch"
  let checked := active.checkedOwner (answering 20)
  let client ← checked.connect pin win.row h
  sends.set #[]
  let denied := fun target => do
    let .error (.unobserved _) ← client.send target .observe
      | throw (IO.userError "changed dispatch reached the listener")
    check (← sends.get).isEmpty "unexpected transport after refusal"
  denied {h with dispatch.operation := a.operation}
  serving.set (replacement, occurrence)
  denied h
  serving.set (original, {occurrence with occurrence := "other"})
  denied h
  serving.set (original, occurrence)
  let .ok (.observation (some ⟨.active, none⟩)) ← client.send h .observe
    | throw (IO.userError "lost exact worker observation")
  check ((← sends.get) == #[h]) "replayed another dispatch"

  -- Cold grouped reservations: release both prior holds and close both gates,
  -- then verify disabled refusal, concurrent cold admission across distinct
  -- per-worker limits, dormant deferral without transport, and partial wake-up.
  let closeIdle (who : UInt64) := do
    let d ← gate.observe who
    check (← gate.closeIdle who d.generation) s!"failed to close idle claimant {who}"
  let settleHeld (target : Agent.Control.DispatchHandle) (claimant : UInt64)
      (receipt := "ok".toUTF8) := do
    let w ← Managed.reopen tx fleet claimant
    match ← w.journal.read target.key target.dispatch with
    | .unrecorded => discard <| w.journal.retire target.key target.dispatch
    | .claimed | .retiredClaimed =>
      discard <| w.journal.retire target.key target.dispatch
      let some m := w.journal.managed | throw (IO.userError "missing managed journal")
      let some perm ← m.read target.key target.dispatch | throw (IO.userError "missing managed claim")
      if perm.quiescence.isNone then
        check (← m.recordQuiet target.key target.dispatch ⟨perm.identity, "whole-action-joined"⟩)
          "failed to record quiescence"
    | _ => pure ()
    discard <| pool.store.resolve target.key claimant target.dispatch.assignment (.succeeded receipt)
    discard <| pool.store.release target.key target.dispatch.assignment
  let verifySettled (who : UInt64) (target : Agent.Control.DispatchHandle)
      (item : SelectedIntent) (key : Key) (expectedIdx : Nat) (receipt : ByteArray) := do
    settleHeld target who receipt
    let decode : (t : Agent.Control.DispatchHandle) → ByteArray → Option ByteArray :=
      fun t b => if t == target && b == receipt then some b else none
    let ⟨_, some decoded⟩ ← readPlacementResult decode read c fleet.wireHistory fleet.scope rule item key
      | throw (IO.userError "readPlacementResult missed settled assignment 1")
    check (decoded.index.val == expectedIdx && decoded.grant.row.assignment == 1 &&
      decoded.evidence == receipt) "wrong decoded assignment 1 result"
  settleHeld h 20
  settleHeld (dispatch next.row.call 0) 19
  closeIdle 19
  closeIdle 20

  let (third, key3) ← register 3
  let (fourth, key4) ← register 4
  let seen3 := seen third key3
  let seen4 := seen fourth key4
  let c3a := ((← seen3).inputs ⟨0, by decide⟩).call
  let c3b := ((← seen3).inputs ⟨1, by decide⟩).call
  -- With both gates closed and no cold admission, neither alternative is eligible.
  check (!(← g.eligible c3a) && !(← g.eligible c3b)) "live group admitted closed workers"

  -- Disabled claimant is refused even in cold mode; dormant claimants are admitted.
  let disabled : IO.Ref (Array UInt64) ← IO.mkRef #[19]
  let coldGroup : PostgresAdmission.ManagedWarm.Group := {
    g with
    owners := #[answering 19, answering 20]
    admissible := some fun id => do return !(← disabled.get).contains id
    deferCold := some fun id => do
      return !(← disabled.get).contains id && (← Managed.admitted tx fleet id).isNone }
  check (!(← coldGroup.eligible c3a) && (← coldGroup.eligible c3b)) "cold disabled claimant admitted"
  disabled.set #[]
  -- Admit both cold invocations concurrently across distinct per-worker limits (a=1, b=1).
  pass coldGroup
  pass coldGroup
  let some (w3i, w3) := (← seen3).winner | throw (IO.userError "missing first cold grouped grant")
  let some (w4i, w4) := (← seen4).winner | throw (IO.userError "missing second cold grouped grant")
  check (w3.held && w4.held && w3i != w4i) "expected concurrent cold grants on distinct workers"
  -- Visiting while both winners are dormant defers cleanly with zero transport calls.
  sends.set #[]
  coldGroup.visitPage 8
  check (← sends.get).isEmpty "dormant cold grant reached worker transport"
  -- Opening only claimant 19 wakes and visits its grant while still deferring dormant claimant 20.
  gate.reopen 19 original
  let liveGrant := if w3.row.call.request.claimant == 19 then w3.row.call else w4.row.call
  sends.set #[]
  coldGroup.visitPage 8
  let woke ← sends.get
  check (woke.size == 2 && woke.all (· == dispatch liveGrant 0))
    "partial wake-up did not visit solely the admitted worker"

  -- Item #3: Spot no-show -> unused retirement & On-Demand replanning (assignment 1)!
  -- Claimant 20 holds a cold unlaunched grant (assignment 0) from the burst above.
  let (spotItem, spotKey, spotWin) :=
    if w3.row.call.request.claimant == 20 then (third, key3, w3) else (fourth, key4, w4)
  -- Release claimant 19's prior hold so On-Demand (claimant 19) has free capacity for fallback.
  let (odKey, odCall) :=
    if w3.row.call.request.claimant == 19 then (key3, w3.row.call) else (key4, w4.row.call)
  settleHeld (dispatch odCall 0) 19
  closeIdle 19
  let openPool (who : UInt64) := do
    let p ← Managed.reopen tx fleet who
    return (p.journal, p.store)
  -- Disabled fallback refuses to grant replacement (only retires unused); here fallback 19 is admissible!
  let replanned ← PostgresAdmission.ManagedWarm.Replan.retireAndReplanConditional
    tx c fleet.wireHistory fleet.scope rule spotItem spotKey 20 (some 19) (fun _ => pure true) openPool
  check (replanned == .replanned 19 81 1) s!"expected replanned to claimant 19 op 81 assignment 1, got {repr replanned}"
  -- Late Spot Pod trying to claim retired-unused assignment 0 MUST be refused!
  gate.reopen 20 original
  let spotPool ← Managed.reopen tx fleet 20
  let lateSpot ← spotPool.claimAt (fleet.route 20) original spotKey
    ⟨spotWin.row.call.operation, 20, 0, spotWin.row.call.request.descriptor⟩ ⟨"group", "late-spot"⟩
  check (lateSpot == .refused) s!"late Spot claim on retired-unused assignment 0 was not refused: {repr lateSpot}"
  -- Spot worker 20 is no longer charged (scaler can drain to 0), while On-Demand 19 IS charged!
  check (!(← gate.observe 20).charged && (← gate.observe 19).charged) "wrong charges after replan"
  -- Wake On-Demand 19, verify coldGroup dispatches assignment 1, claim, settle, and readPlacementResult!
  gate.reopen 19 original
  let obsAfterReplan ← seen spotItem spotKey
  let some (winIdx1, winGrant1) := obsAfterReplan.winner | throw (IO.userError "missing replacement winner")
  check (winIdx1.val == 0 && winGrant1.row.assignment == 1 && winGrant1.held &&
    winGrant1.row.call.request.claimant == 19) "unexpected replacement observation"
  -- Claim assignment 1 on On-Demand 19, then verify replan refuses an already-claimed grant!
  let odPool ← Managed.reopen tx fleet 19
  let h1 := dispatch winGrant1.row.call 1
  let .acquired ← odPool.claimAt (fleet.route 19) original h1.key h1.dispatch ⟨"group", "od-repl"⟩
    | throw (IO.userError "failed to claim replacement assignment 1")
  let claimedRes ← PostgresAdmission.ManagedWarm.Replan.retireAndReplanConditional
    tx c fleet.wireHistory fleet.scope rule spotItem spotKey 19 (some 20) (fun _ => pure true) openPool
  check (claimedRes == .claimed) s!"replan touched already-claimed assignment 1: {repr claimedRes}"
  verifySettled 19 h1 spotItem spotKey 0 "repl-assignment-1".toUTF8
  IO.println "Spot no-show retired unused, fenced late Spot claim, replanned assignment 1 onto On-Demand, and settled"

  -- Item #5A: Charged worker Pod loss before durable join -> external Pod-loss
  -- retirement unblocks activationGuard, releases held capacity, and replans assignment 1!
  let vanishedPod ← IO.ofExcept (Agent.WorkerInstance.parse "vanished-spot-pod-uid")
  let freshPod ← IO.ofExcept (Agent.WorkerInstance.parse "fresh-replacement-pod-uid")
  closeIdle 19
  closeIdle 20
  gate.reopen 19 vanishedPod
  let (fifth, key5) ← register 5
  let seen5 := seen fifth key5
  -- Schedule fifth onto claimant 19 (only 19 is open; 20 is disabled for this pass)
  disabled.set #[20]
  pass coldGroup
  disabled.set #[]
  let some (w5i, w5) := (← seen5).winner | throw (IO.userError "missing fifth grant")
  check (w5i.val == 0 && w5.row.assignment == 0 && w5.held && w5.row.call.request.claimant == 19)
    "expected fifth grant on claimant 19"
  let h5 := dispatch w5.row.call 0
  let p19 ← Managed.reopen tx fleet 19
  let .acquired ← p19.claimAt (fleet.route 19) vanishedPod h5.key h5.dispatch ⟨"group", "lost-pod-occ"⟩
    | throw (IO.userError "vanishedPod failed to claim fifth grant")
  -- Close gate while vanishedPod still holds unquieted claim; freshPod MUST be blocked by activationGuard!
  reject (gate.reopen 19 freshPod)
  let openPoolInst (who : UInt64) := do
    let p ← Managed.reopen tx fleet who
    return (p.journal, p.store, p.readInstance)
  -- Wrong actor attestation MUST fail closed (.wrongActor)!
  let wrongRes ← PostgresAdmission.ManagedWarm.Replan.retireClaimedAndReplan
    tx c fleet.wireHistory fleet.scope rule fifth key5 19 freshPod "pod-terminated:wrong"
    (some 20) (fun _ => pure true) openPoolInst
  check (wrongRes == .wrongActor) s!"expected wrongActor, got {repr wrongRes}"
  -- Exact vanishedPod attestation fences retired-claimed, records quiet_evidence, releases slot,
  -- unblocks activationGuard, and replans assignment 1 onto fallback claimant 20!
  let lostReplanned ← PostgresAdmission.ManagedWarm.Replan.retireClaimedAndReplan
    tx c fleet.wireHistory fleet.scope rule fifth key5 19 vanishedPod
    s!"pod-terminated:{vanishedPod.text}" (some 20) (fun _ => pure true) openPoolInst
  check (lostReplanned == .replanned 20 82 1)
    s!"expected replanned to claimant 20 op 82 assignment 1, got {repr lostReplanned}"
  -- Now activationGuard is UNBLOCKED for claimant 19!
  gate.reopen 19 freshPod
  check ((← Managed.admitted tx fleet 19) == some freshPod) "freshPod not admitted after external vanished-Pod retirement"
  check (!(← gate.observe 19).charged && (← gate.observe 20).charged)
    "wrong charges after claimed-loss replan"
  -- Fallback claimant 20 wakes, claims assignment 1, settles, and decodes cleanly!
  gate.reopen 20 original
  let obs5 ← seen fifth key5
  let some (w5bi, w5b) := obs5.winner | throw (IO.userError "missing fallback winner for fifth")
  check (w5bi.val == 1 && w5b.row.assignment == 1 && w5b.held && w5b.row.call.request.claimant == 20)
    "unexpected fallback observation for fifth"
  let h5b := dispatch w5b.row.call 1
  let p20 ← Managed.reopen tx fleet 20
  let .acquired ← p20.claimAt (fleet.route 20) original h5b.key h5b.dispatch ⟨"group", "fallback-5"⟩
    | throw (IO.userError "fallback 20 failed to claim assignment 1")
  verifySettled 20 h5b fifth key5 1 "lost-pod-recovered-assignment-1".toUTF8
  IO.println "Vanished claimed Pod retired with external quiescence, unblocked activationGuard, replanned assignment 1 onto fallback, and settled"

  -- H11: conditional unused retirement (--if-unclaimed, --require-replacement)
  -- and post-join replanning (replanQuiesced).
  closeIdle 19
  closeIdle 20
  gate.reopen 19 original
  gate.reopen 20 original
  let (sixth, key6) ← register 6
  let (seventh, key7) ← register 7
  pass coldGroup
  pass coldGroup
  let some (_, w6) := (← seen sixth key6).winner | throw (IO.userError "missing sixth grant")
  let some (_, w7) := (← seen seventh key7).winner | throw (IO.userError "missing seventh grant")
  check (w6.held && w7.held && w6.row.call.request.claimant != w7.row.call.request.claimant)
    "expected sixth and seventh held on distinct claimants"
  let c6 := w6.row.call.request.claimant
  let c7 := w7.row.call.request.claimant
  -- 1. --require-replacement against occupied fallback returns .fallbackOccupied with zero mutations.
  let occRes ← PostgresAdmission.ManagedWarm.Replan.retireAndReplanConditional
    tx c fleet.wireHistory fleet.scope rule sixth key6 c6 (some c7) (fun _ => pure true) openPool
    (ifUnclaimed := true) (requireReplacement := true)
  check (occRes == .fallbackOccupied) s!"expected fallbackOccupied, got {repr occRes}"
  let some (_, w6After) := (← seen sixth key6).winner | throw (IO.userError "sixth lost winner")
  check (w6After.held && w6After.row.assignment == 0 && w6After.row.call.request.claimant == c6)
    "fallbackOccupied mutated original hold"
  let l6Count ← tx s!"SELECT count(*) FROM hydra_resource_reserved.launches WHERE request_id = {key6.request} AND generation = {key6.generation}" true
  check (l6Count == "0") "fallbackOccupied unexpectedly wrote launches row"
  -- 2. --if-unclaimed when worker already claimed returns .claimed WITHOUT fencing launches.state.
  let h6 := dispatch w6.row.call 0
  let p6 ← Managed.reopen tx fleet c6
  let .acquired ← p6.claimAt (fleet.route c6) original h6.key h6.dispatch ⟨"group", "h11-claim"⟩
    | throw (IO.userError "failed to claim sixth grant")
  let ifUnclaimedRes ← PostgresAdmission.ManagedWarm.Replan.retireAndReplanConditional
    tx c fleet.wireHistory fleet.scope rule sixth key6 c6 (some c7) (fun _ => pure true) openPool
    (ifUnclaimed := true) (requireReplacement := false)
  check (ifUnclaimedRes == .claimed) s!"expected claimed from ifUnclaimed, got {repr ifUnclaimedRes}"
  let l6State ← tx s!"SELECT state FROM hydra_resource_reserved.launches WHERE request_id = {key6.request} AND generation = {key6.generation} AND assignment = 0" true
  check (l6State == "claimed") s!"ifUnclaimed fenced launch row to {l6State}"
  -- 3. Post-join state: retired-claimed + whole-action-joined + held = false + request pending.
  -- replanQuiesced grants replacement assignment 1 onto free fallback!
  discard <| p6.journal.retire h6.key h6.dispatch
  let some m6 := p6.journal.managed | throw (IO.userError "missing managed journal for h11")
  let some perm6 ← m6.read h6.key h6.dispatch | throw (IO.userError "missing claim for h11")
  check (← m6.recordQuiet h6.key h6.dispatch ⟨perm6.identity, "whole-action-joined"⟩)
    "failed to record whole-action-joined for h11"
  check (← p6.store.release h6.key 0) "failed to release quieted h11 slot"
  -- Free c7 first so fallback has capacity.
  settleHeld (dispatch w7.row.call 0) c7
  closeIdle c7
  gate.reopen c7 original
  let rqRes ← PostgresAdmission.ManagedWarm.Replan.replanQuiesced
    tx c fleet.wireHistory fleet.scope rule sixth key6 c6 c7 (fun _ => pure true) openPool
  match rqRes with
  | .replanned who _ assign =>
    check (who == c7 && assign == 1) s!"unexpected replanQuiesced target: {who}@{assign}"
  | other => throw (IO.userError s!"expected replanned from replanQuiesced, got {repr other}")
  IO.println "H11 conditional unused retirement (--if-unclaimed, --require-replacement) and post-join replanQuiesced verified"
