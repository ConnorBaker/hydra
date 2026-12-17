import HydraQueuePostgres.RegistrationAdmission.ManagedWarm.Group
import HydraPlacement.Snapshot
import HydraElasticityPostgres.Managed
import HydraQueueNix.NamedPlacement.Offer
import HydraQueue.NamedEvaluationMaterialization.Codec
import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.Result
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration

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
  let c : Identity.Config := ⟨pin, ← freshOrigin, fleet.pool, limits, #[], none⟩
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
  let g : PostgresAdmission.ManagedWarm.Group := {
    writer := tx, config := c, history := fleet.wireHistory, scope := fleet.scope, rule
    owners := #[owner 19, owner 20]
    verifyPolicy := pin.verify
    authenticate item _ := do
      check (item == (← selected item.origin.attempt.invocation)) "wrong selection"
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
  reject ({g with authenticate := fun _ _ => throw (IO.userError "crossed transfer")}.eligible b)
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
