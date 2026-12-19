import HydraQueue.Directory.ExecutorDirectory
import HydraDirectoryPostgres.ExecutorDirectory
import HydraElasticityPostgres.Managed
import HydraEvaluation.IetsJournal.Reader
import HydraNixExecution.LaunchScope
import HydraQueue.NamedEvaluationMaterialization.Successor.Selection
import HydraQueueNix.DurableQueue.RealizationEligibility
import HydraQueueNix.NamedPlacement.Offer
import HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
import HydraQueuePostgres.RegistrationAdmission.ManagedWarm
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import HydraSqlPostgres.Service
import HydraPlacement.Snapshot
import HydraQueueLaws.Directory.ExecutorDirectory
import HydraQueueNixLaws.DurableQueue.RealizationEligibility
import HydraQueuePostgresLaws.NamedRealizationConsumer
import HydraQueuePostgresLaws.NamedRealizationConsumer.ManagedWarm
import HydraQueuePostgresLaws.RegistrationAdmission
import HydraQueuePostgresLaws.RegistrationAdmission.ManagedWarm

open Lean (Json toJson)
open Hydra Hydra.Agent Hydra.Completion Hydra.Controller Hydra.Controller.DurableQueue
open Hydra.Controller.WarmPool.Postgres
open PostgresAdmission.Identity
open PostgresAdmission.ManagedWarm (Target)
open NamedRealizationConsumer.Postgres.ManagedWarm (role Owner runPage)

private abbrev Call := Hydra.GrantProposal.Call UInt64 UInt64 String

private def check (ok : Bool) (reason : String) : IO Unit :=
  unless ok do throw (IO.userError reason)

private def reject (op : IO α) : IO Unit := do
  let .error _ ← op.toBaseIO | throw (IO.userError "accepted crossed enrollment or cursor")

private def rendezvous (mine other : IO.Ref Bool) : IO Unit := do
  mine.set true
  for _ in [:500] do
    if ← other.get then return
    IO.sleep 20
  throw (IO.userError "second scheduler did not reach the final slot")

private def eligibility (p : RealizationEligibility.Policy) : RegistrationAdmission.Eligibility :=
  ⟨p.forOffers 0, p.allows 0, none⟩

private structure Metadata where
  drv : String := "/nix/store/11111111111111111111111111111111-selected.drv"
  output : String := "/nix/store/00000000000000000000000000000000-expected"
  first : String := "first"
  second : String := "second"
  phase : Option System.FilePath := none

-- Keep the original registration attempt while the replacement supplies
-- the first selected answer and its charged evaluator descriptor.
open Hydra.Evaluator NamedEvaluationMaterialization Checkpoint RemoteEvaluationWork in
private def successor (metadata : Metadata) : IO RealizationHandoff.SelectedIntent := do
  let profile : Profiles.Profile := {key := "consumer", source := "release.nix"}
  let producer := fun (number : UInt64) (journal : Char) (token : UInt8) =>
    IO.ofExcept (Descriptor.create ⟨7, number⟩
      (JournalAuthority.marker ++ String.ofList (List.replicate 64 journal))
      profile.key (profile.binding "iets") ⟨Array.replicate 32 token⟩ true)
  let old ← producer 0 'a' 1
  let next ← producer 1 'b' 2
  let charged := fun (work : Descriptor) =>
    IO.ofExcept (ResourceReservation.Binding.encode ⟨work.encode, #[⟨"cpu", 1⟩]⟩)
  let original : Checkpoint.Grant := ⟨⟨⟨7, 0⟩, 3, ⟨4, none, ← charged old⟩⟩, 0, old.authority⟩
  let replacement : GrantCall := ⟨⟨7, 0⟩, 11, ⟨4, some 0, ← charged next⟩⟩
  let rule : Rule := {
    authority := old.authority, profile := old.profile, name := ["selected"], output := "out"
    originStore := "local", placements := #[{
      id := "local", worker := "worker", operation := 3, claimant := 19, profile := "fixture",
      targetStore := "local", demand := #[⟨"cpu", 1⟩] }] }
  let line := fun (text : String) => IO.ofExcept (IetsJournal.decodeReport text.toUTF8)
  let prior ← line r#"{"attrPath":["prior"],"fatal":false,"error":"skipped"}"#
  let answer ← line (Json.mkObj [("attrPath", toJson rule.name), ("drvPath", toJson metadata.drv),
    ("outputs", Json.mkObj [("out", toJson metadata.output)])]).compress
  let retained : Page := ⟨old.attempt, old.source, 0, #[⟨0, prior⟩], none⟩
  let compared := {retained with attempt := next.attempt, source := next.source}
  let suffix : Page := ⟨next.attempt, next.source, 1, #[⟨1, answer⟩], none⟩
  let result ← IO.ofExcept (SuccessorSelection.propose IetsJournal.decodeReport
    (NamedPlacement.encodeOffer #[⟨"cpu", 2⟩]) "scope".toUTF8 rule original replacement retained compared suffix)
  let item := result.registered
  let some text := String.fromUTF8? item.evidence | throw (IO.userError "invalid citation")
  let json ← IO.ofExcept (Json.parse text)
  let reference ← IO.ofExcept (json.getObjVal? "headlessReport")
  check (item.origin.attempt == old.attempt && result.producer.origin.attempt == next.attempt &&
    (← IO.ofExcept (reference.getObjValAs? String "attempt")) == "1" &&
    (← IO.ofExcept (reference.getObjValAs? String "operation")) == toString replacement.operation &&
    (← IO.ofExcept (json.getObjVal? "firstEvaluation")) ==
      toJson (replacement.request.claimant, replacement.request.descriptor, answer.2))
    "missing replacement producer under the original parent"
  return item

private def exercise (tx : Hydra.Sql.Postgres.Transaction) (nix nixStore : System.FilePath)
    (strict : Bool) (metadata : Metadata := {}) (progress : Bool := false) : IO Unit := do
  let fleet ← Managed.provision tx ⟨"", String.ofList (List.replicate 64 'c'), "warm",
    #[⟨"cpu", 2⟩], String.ofList (List.replicate 64 'a'), #[19]⟩
  let pool ← Managed.reopen tx fleet 19
  let some pin := pool.store.lineage | throw (IO.userError "missing ledger")
  let setup := Json.mkObj [("realizationEligibility", Json.mkObj [
    ("metadataOrigin", "source"), ("systems", toJson #["other", "fixture-system", "other"])])]
  let installed ← IO.ofExcept (RealizationEligibility.provisionManaged setup "worker" 19 "fixture")
  check installed.isSome "missing setup policy"
  let c : PostgresAdmission.Identity.Config :=
    ⟨pin, ← freshOrigin, fleet.pool, fleet.limits, #[], if strict then installed else none, none⟩
  discard <| PostgresJobsetRunRegistry.openWith tx
  let registry ← PostgresRealizationRegistration.openWith tx firstRealization lastRealization
  provisionSource tx c
  reject (provisionLedger tx tx c)
  reject (provisionLedger tx tx c .managed)
  provisionLedger tx tx c .managedWarm
  reject (provisionCaller tx tx c)
  provisionCaller tx tx c .managedWarm
  provisionEnrollment tx tx c .managedWarm
  let held : HeldRound.Postgres.Cursor.Scope := ⟨role 19, pin, fleet.pool, fleet.limits, .managedWarm⟩
  HeldRound.Postgres.Cursor.provision tx pin fleet.pool fleet.limits #[held.role] .managedWarm
  reject (HeldRound.Postgres.Cursor.observe tx { held with mode := .ordinary })
  reject (PostgresRegistration.Cursor.observe tx (scope tx tx c))
  let work ← IO.ofExcept (LaunchDescriptor.encode
    ⟨"fixture", metadata.drv, "out", some metadata.output, some "/nix/store",
      some "local", some "local"⟩)
  let demand : Array ResourceReservation.Charge := #[⟨"cpu", 1⟩]
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨work, demand⟩)
  let evidence := (Json.mkObj [("placements", toJson #[Json.mkObj [
    ("id", "local"), ("worker", "worker"), ("claimant", "19"), ("operation", "3"),
    ("descriptor", toJson work), ("demand", toJson demand)]])]).compress.toUTF8
  let call (i : UInt64) : Call := ⟨⟨firstRealization + i, 0⟩, 3, ⟨19, none, descriptor⟩⟩
  let plain (i : Nat) : RealizationHandoff.SelectedIntent :=
    ⟨⟨⟨1, 0⟩, [toString i], "out"⟩, i, evidence⟩
  -- The real cache case replays a cited successor, then tries the same
  -- derivation under a plain registration during the outage.
  let firstIntent ← if metadata.phase.isSome then successor metadata else pure (plain 0)
  let enroll := fun (i : Nat) => do
    let intent := if i == 0 then firstIntent else plain i
    let .registered key ← registry.ensure intent | throw (IO.userError "missing registration")
    let saved ← PostgresRealizationRegistration.byKeyUsing (tx · true) key
    check (decide (saved = some intent)) "retained registration changed"
    let proposal := call i.toUInt64
    check (key == proposal.key) "registration allocation changed"
    let item : PostgresAdmission.Expected := ⟨.realization intent, "local", "worker"⟩
    reject (retainUsing .managedWarm tx tx c proposal {item with id := "other"})
    reject (retainUsing .managedWarm tx tx c {proposal with key.generation := 1} item)
    retainUsing .managedWarm tx tx c proposal item
  for i in [:(if strict then 1 else 3)] do enroll i
  let scaler ← Managed.openLedger tx fleet
  let actor ← IO.ofExcept (WorkerInstance.parse "initial-host-start")
  let id : ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩
  ExecutorDirectory.Postgres.provision tx id
  let directory ← ExecutorDirectory.Postgres.openWith tx id
  let address : ExecutorDirectory.Address := ⟨"127.0.0.1", 20070⟩
  check (← directory.update id (.realization 19) 0 (.register actor address)) "missing directory entry"
  let launch : LaunchScope.Scope :=
    ⟨"fixture", ⟨"unused", "local"⟩, ⟨"unused", "local"⟩, "/nix/store", #[]⟩
  let supports := fun scope work => decide (LaunchScope.acceptsRoute scope work)
  let target : Target := {
    worker := "worker", claimant := 19, supports := supports launch
    available := do
      let some live ← Managed.admitted tx fleet 19 | return fun _ => false
      return (← directory.read).routes id fun r entry =>
        decide (r = .realization 19 ∧ entry.route = address ∧ entry.worker = live)
    attach := fun guarded => do
      let opened ← Managed.reopen guarded fleet 19
      return (opened.store, opened.capacity) }
  let observe := fun (events : Array (AdmissionLoop.Observation UInt64 UInt64 String)) => do
    for event in events do
      match event with
      | .pendingReadFailed e | .candidateReadFailed e | .authorizationFailed _ e => throw e
      | _ => pure ()
  check (!(← target.available) (call 0)) "registration alone opened admission"
  let roster := scope tx tx c .managedWarm
  let guarded := PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger tx roster) roster
  let journal ← PostgresGrantProposalJournal.recoverWith guarded (PostgresAdmission.journalName roster)
  if progress then
    let cursor := PostgresRegistration.Cursor.observe (PostgresAdmission.Identity.ledger tx roster) roster
    let marker := fun (after cut : UInt64) => do
      let some saved := (← cursor).after | throw (IO.userError "missing registration cursor")
      let p ← IO.ofExcept (PostgresRegistration.Cursor.decode roster saved)
      check (p.nextSource == 0 && p.after == #[(call after).key.request] &&
        p.through == some #[(call cut).key.request]) "changed registration anchor or cut"
      return saved
    let pass := fun (route : Target) (width : Nat) (wanted : Array String) => do
      let plan := fun (s : Scheduler.Snapshot) => do
        check (s.requests.map (·.id) == wanted) "unexpected offers on registration page"
        return s.plan
      let .stopped ← PostgresAdmission.ManagedWarm.runOnce tx tx c route width "progress" plan observe
        | throw (IO.userError "incomplete admission pass")
    -- With the worker closed, the first two rows have no offers. Append
    -- beyond the pinned third row before a fresh runner reads the suffix.
    pass target 2 #[]
    let old ← cursor
    let first ← marker 1 2
    enroll 3
    pass target 2 #[]
    check (!(← old.advance first)) "stale revision rewound registration progress"
    discard <| marker 2 2
    check ((← journal.pending).isEmpty && (← pool.store.held).isEmpty)
      "closed worker received a proposal or grant"
    -- Keep the earlier rows ineligible even though the worker now serves
    -- the late registration. Recheck the actual route at authorization.
    scaler.reopen 19 actor
    let late := {target with available := do
      let ready ← target.available
      return fun x => ready x && x.key == (call 3).key}
    pass late 4 #[Planning.requestId (call 3).key]
    discard <| marker 3 3
    let x := call 3
    let heldBefore ← pool.store.held
    check (heldBefore.size == 1 && (← pool.store.lookupGrantReceipt x.key x.operation x.request) ==
      some (.recorded (.granted 0))) "missing late grant"
    pass late 4 #[]
    for i in [:3] do
      check ((← pool.store.authority (call i.toUInt64).key) == .unknown) "reserved an ineligible generation"
    check ((← journal.pending).isEmpty && (← pool.store.held) == heldBefore &&
      (← pool.capacity) == #[⟨"cpu", 2, 1⟩]) "replay changed the late charge"
    IO.println "managed admission reached a late registration after the closed suffix"
    return
  let parse := fun json => RealizationEligibility.readManagedWarm json
    ⟨19, "127.0.0.1", 20070, none⟩ "worker" "fixture" nix nixStore
  let fields := fun (systems : Array String) =>
    Json.mkObj [("systems", toJson systems), ("metadataStore", "metadata")]
  let configured := fun value => parse (Json.mkObj [("realizationEligibility", value)])
  check (← IO.ofExcept ((parse (Json.mkObj [])).map Option.isNone)) "changed route-only default"
  for value in [Json.null, fields #[], fields #[" "], Json.mkObj [("systems", toJson #["system"])],
      (fields #["system"]).setObjVal! "metadataOrigin" Json.null,
      (fields #["system"]).setObjVal! "metadataOrigin" " ",
      (fields #["system"]).setObjVal! "claimant" "20"] do
    check (!(configured value).isOk) "accepted malformed admission policy"
  let some supported ← IO.ofExcept (configured (fields #["fixture-system"]))
    | throw (IO.userError "missing managed admission policy")
  let some blocked ← IO.ofExcept (configured (fields #["another-system"]))
    | throw (IO.userError "missing managed admission policy")
  let selected ← IO.ofExcept (supported.policy.select (call 0))
  check (selected.source.store == "metadata" && selected.scope.origin.store == "local" &&
    selected.scope.target.store == "local") "metadata changed the worker route"
  -- A cold route admits planning without contacting any worker. The same
  -- descriptor fits the route in both cases, but its system is decisive.
  let cold := {target with available := pure fun _ => true}
  let empty := fun (s : Scheduler.Snapshot) => do
    check s.requests.isEmpty "unsupported work reached planning"
    return s.plan
  let bound := fun (origin locator : String) (systems : Array String) => do
    let some m ← IO.ofExcept (configured (((fields systems).setObjVal! "metadataOrigin" origin)
      |>.setObjVal! "metadataStore" locator)) | throw (IO.userError "missing bound policy")
    return m.eligibility
  let systems := #["fixture-system", "other"]
  let expected ← bound "source" metadata.first systems
  check (decide (expected.policy = installed)) "systems were not canonicalized"
  let run := fun (t : Target) (policy : Option RegistrationAdmission.Eligibility) =>
    PostgresAdmission.ManagedWarm.runOnce tx tx {c with policy := policy.bind (·.policy)}
      t 1 "policy" (fun s => pure s.plan) observe policy
  if strict then
    -- Every comparison starts with the same untouched ledger. Neither
    -- legacy scheduler variant knows the installed registration scope.
    reject (run cold none)
    reject (run cold (some supported.eligibility))
    reject (run cold (some (← bound "other" "first" systems)))
    reject (run cold (some (← bound "source" "first" #["fixture-system"])))
    reject (PostgresAdmission.ManagedWarm.runOnce tx tx c cold 1 "omitted" empty observe)
    check ((← PostgresRegistration.Cursor.observe tx roster).after.isNone &&
      (← journal.pending).isEmpty && (← pool.store.authority (call 0).key) == .unknown)
      "crossed admission changed a fresh ledger"
    -- Lose the acknowledgement of a committed grant. A different locator
    -- for the same origin can recover the receipt even during an outage.
    let lost := {cold with attach := fun guarded => do
      let (store, loads) ← cold.attach guarded
      return ({store with grant := fun key op req => do
        discard <| store.grant key op req
        throw (IO.userError "lost grant reply")}, loads)}
    discard <| run lost (some expected)
    let heldBefore ← pool.store.held
    check (heldBefore.size == 1 && (← journal.pending) == #[call 0]) "missing committed proposal"
    let rotated ← bound "source" metadata.second systems
    let durable := tx "SELECT row_to_json(g)::text FROM hydra_resource_reserved.recoverable_grants g" true
    let original ← durable
    let granted := fun (x : Call) => do
      return (← pool.store.lookupGrantReceipt x.key x.operation x.request) == some (.recorded (.granted 0))
    match metadata.phase with
    | none =>
      let fail := fun (_ : Call) => throw (IO.userError "unexpected metadata read on recovery")
      discard <| run cold (some {rotated with offers := pure fail, allows := fail})
    | some phase =>
      IO.FS.writeFile phase "replay"
      discard <| run cold (some rotated)
    check ((← journal.pending).isEmpty && (← pool.store.held) == heldBefore &&
      (← (cold.port tx tx c 1).check (call 0)) && (← granted (call 0)) &&
      (← durable) == original && (← pool.capacity) == #[⟨"cpu", 2, 1⟩])
      "metadata change affected historical grant"
    if let some phase := metadata.phase then
      let saved ← PostgresRealizationRegistration.byKeyUsing (tx · true) (call 0).key
      check (decide (saved = some firstIntent)) "recovery changed the successor citation"
      -- A new intent for the same derivation needs its own authorization.
      IO.FS.writeFile phase "withheld"
      enroll 1
      discard <| PostgresAdmission.ManagedWarm.runOnce tx tx c cold 2 "withheld" empty observe
        (some rotated)
      check ((← journal.pending).isEmpty && (← pool.store.authority (call 1).key) == .unknown &&
        (← durable) == original && (← pool.capacity) == #[⟨"cpu", 2, 1⟩])
        "fresh work admitted without metadata"
      IO.FS.writeFile phase "restored"
      discard <| PostgresAdmission.ManagedWarm.runOnce tx tx c cold 2 "restored" (fun s => pure s.plan)
        observe (some rotated)
      check ((← journal.pending).isEmpty && (← pool.store.held).size == 2 &&
        (← granted (call 0)) && (← granted (call 1)) && (← pool.capacity) == #[⟨"cpu", 2, 2⟩])
        "fresh work did not recover through the replacement locator"
    IO.println "managed admission preserved the installed policy and historical grant"
    return
  reject (run cold (some expected))
  discard <| PostgresAdmission.ManagedWarm.runOnce tx tx c cold 3 "unsupported" empty observe
    (some blocked.eligibility)
  check (cold.accepts (call 0) && (← journal.pending).isEmpty && (← pool.store.held).isEmpty &&
    (← pool.store.authority (call 0).key) == .unknown) "unsupported offer was prepared or reserved"
  let outage ← IO.mkRef false
  let failed ← IO.mkRef 0
  let transient := supported.policy.withResolver fun launch source => do
    if ← outage.get then
      failed.modify (· + 1)
      throw (IO.userError "metadata unavailable")
    supported.policy.resolve launch source
  discard <| PostgresAdmission.ManagedWarm.runOnce tx tx c cold 3 "lost" (fun s => do
    if !s.requests.isEmpty then
      check (s.requests.size == 3) "incomplete cold snapshot"
      outage.set true
    return s.plan) observe (some (eligibility transient))
  check ((← failed.get) > 0 && (← journal.pending).isEmpty && (← pool.store.held).isEmpty &&
    (← pool.store.authority (call 0).key) == .unknown) "submission reused captured eligibility"
  scaler.reopen 19 actor
  check ((← target.available) (call 0)) "missing active worker"
  check (!(← ({target with worker := "other"}.port tx tx c 1).check (call 0))) "accepted a crossed worker"
  let crossed := [{launch with profile := "other"}, {launch with origin.store := "other"},
    {launch with target.store := "other"}, {launch with storeDir := "/other/store"}]
  for route in crossed do
    let denied := {target with supports := supports route}
    check (!denied.accepts (call 0) && !(← (denied.port tx tx c 1).check (call 0)))
      "admission accepted a crossed profile or store"
  let (_, original) ← IO.ofExcept (LaunchDescriptor.NamedCapacity.interpret descriptor)
  let missing ← IO.ofExcept (LaunchDescriptor.encode {original with originStore := none})
  let omitted ← IO.ofExcept (ResourceReservation.Binding.encode ⟨missing, demand⟩)
  check (!target.accepts {call 0 with request.descriptor := omitted}) "admission supplied a missing origin"
  -- Replace the active actor after reserve. The retained directory now
  -- names a different actor, so no grant can follow that observation.
  let changed ← IO.ofExcept (WorkerInstance.parse "different-host-start")
  let interrupted := {target with attach := fun guarded => do
    let (store, loads) ← target.attach guarded
    return ({store with reserve := fun key => do
      store.reserve key
      scaler.reopen 19 changed}, loads)}
  discard <| PostgresAdmission.ManagedWarm.runOnce tx tx c interrupted 1 "first" (fun s => pure s.plan) observe
  check ((← journal.pending) == #[call 0] && (← pool.store.held).isEmpty &&
    !(← target.available) (call 0)) "grant survived route change or lost preparation"
  scaler.reopen 19 actor
  -- The saved proposal must pass fresh checks even after its route returns.
  discard <| PostgresAdmission.ManagedWarm.runOnce tx tx c target 2 "retry" empty observe
    (some blocked.eligibility)
  check ((← journal.pending) == #[call 0] && (← pool.store.held).isEmpty)
    "an incompatible pending proposal obtained a grant"
  -- The saved proposal now passes authorization, but the metadata
  -- store disappears after reserve and before the final grant check.
  outage.set false
  let beforeReserve ← failed.get
  let losing := {target with attach := fun guarded => do
    let (store, loads) ← target.attach guarded
    return ({store with reserve := fun key => do
      store.reserve key
      outage.set true}, loads)}
  discard <| PostgresAdmission.ManagedWarm.runOnce tx tx c losing 1 "after-reserve" empty observe
    (some (eligibility transient))
  check ((← failed.get) > beforeReserve && (← journal.pending) == #[call 0] &&
    (← pool.store.held).isEmpty) "grant survived metadata loss after reserve"
  -- Recover only from the pending journal while considering the next page.
  discard <| PostgresAdmission.ManagedWarm.runOnce tx tx c target 2 "replacement" (fun s => do
    check (s.requests.size == 2) "missing registration suffix"
    return .ok ⟨s.id, #[]⟩) observe (some supported.eligibility)
  check ((← pool.store.held).size == 1 && (← journal.pending).isEmpty) "missing recovered grant"
  -- Metadata is still unavailable. New admissions stop, but the original
  -- visitor port still checks the held winner without consulting the reader.
  let before ← failed.get
  discard <| PostgresAdmission.ManagedWarm.runOnce tx tx c target 3 "held" empty observe
    (some (eligibility transient))
  check ((← failed.get) > before && (← (target.port tx tx c 3).check (call 0)) &&
    (← pool.store.held).size == 1) "metadata outage suppressed a held visit"
  -- Both planners see the same remaining unit. Hold their distinct
  -- authorized proposals immediately before the underlying grant.
  let race := fun (reverse : Bool) (mine other prepared peer : IO.Ref Bool) => do
    let results ← IO.mkRef (#[] : Array (Call × ReservedGrant.Result))
    let contender := {target with attach := fun guarded => do
      let (store, loads) ← target.attach guarded
      return ({store with grant := fun key op req => do
        rendezvous mine other
        let result ← store.grant key op req
        results.modify (·.push (⟨key, op, req⟩, result))
        return result}, loads)}
    let plan := fun (s : Scheduler.Snapshot) => do
      if !(← mine.get) then
        rendezvous prepared peer
        check (s.resources == #[⟨"cpu", 2, 1⟩] && s.requests.size == 2) "changed final-slot snapshot"
      return {s with requests := if reverse then s.requests.reverse else s.requests}.plan
    let .stopped ← PostgresAdmission.ManagedWarm.runOnce tx tx c contender 3 (toString reverse) plan observe
      | throw (IO.userError "scheduler cancelled")
    let #[result] ← results.get | throw (IO.userError "expected exactly one grant attempt")
    return result
  let a ← IO.mkRef false
  let b ← IO.mkRef false
  let p ← IO.mkRef false
  let q ← IO.mkRef false
  let left ← IO.asTask (prio := .dedicated) (race false a b p q)
  let right ← IO.asTask (prio := .dedicated) (race true b a q p)
  let (one, firstReply) ← IO.ofExcept (← IO.wait left)
  let (two, secondReply) ← IO.ofExcept (← IO.wait right)
  check (one == call 1 && two == call 2) "schedulers did not compete on distinct requests"
  let (winner, loser) ← match firstReply, secondReply with
    | .grant (.recorded (.granted 0)), .reservationRefused => pure (one, two)
    | .reservationRefused, .grant (.recorded (.granted 0)) => pure (two, one)
    | _, _ => throw (IO.userError "expected one grant and one capacity refusal")
  check ((← pool.store.lookupGrantReceipt loser.key loser.operation loser.request).isNone &&
    (← pool.store.held).size == 2) "incorrect final slot"
  let (rows, _) ← ResourceReservedPostgres.HeldPage.read tx pin fleet.pool fleet.limits
    firstRealization lastRealization none 3 .managedWarm
  let [first, second] := rows | throw (IO.userError "expected two held rows")
  check (first.call == call 0 && second.call == winner)
    "winner changed original proposal"
  let visits ← IO.mkRef #[]
  let challenges ← IO.mkRef 0
  let sends ← IO.mkRef 0
  let owner : Owner := {
    writer := tx, pool := fleet.pool, limits := fleet.limits, store := pool.store
    claimant := 19, supports := target.supports, scope := fleet.scope
    verify := fun row => visits.modify (·.push row.call.key)
    challenge := do challenges.modify (· + 1); return false
    transport := ⟨fun _ _ _ => do
      sends.modify (· + 1)
      return .error (.unobserved (IO.userError "unexpected send"))⟩
    accept := fun _ _ => false }
  for route in crossed do
    let .error err ← (NamedRealizationConsumer.Postgres.ManagedWarm.runOnce
        {owner with supports := supports route} 2).toBaseIO
      | throw (IO.userError "held visitor accepted a crossed profile or store")
    check (err.toString.contains "unsupported managed warm work" && (← visits.get).isEmpty)
      "held visitor skipped the shared policy"
  let stale ← HeldRound.Postgres.Cursor.observe tx held
  for row in [first, second, first] do
    reject (runPage owner 1)
    let some marker := (← HeldRound.Postgres.Cursor.observe tx held).after
      | throw (IO.userError "absent managed marker")
    let cursor ← IO.ofExcept (HeldRound.Postgres.Cursor.decode held marker)
    check (cursor.position == row.position && !(← stale.advance marker)) "lost durable position"
  check ((← visits.get) == #[first.call.key, second.call.key, first.call.key] &&
    (← pool.store.held).size == 2) "changed held order or charges on failed challenge"
  -- Run the next scheduler after this one observed its marker and
  -- submitted its visit, but before this one can compare. Every reader
  -- sees the same page until the innermost scheduler wins.
  let replies ← IO.mkRef #[]
  let traced : Hydra.Sql.Postgres.Transaction := fun sql read => do
    let reply ← tx sql read
    if !read && (reply == "advanced" || reply == "lost") then replies.modify (·.push reply)
    return reply
  let compareAfter := fun (other : IO Unit) => do
    let verify := fun row => owner.verify row *> other
    let .error cause ← (runPage { owner with writer := traced, verify } 1).toBaseIO
      | throw (IO.userError "failed route accepted")
    check (cause.toString.contains "unavailable observations") "cursor comparison did not finish"
  let rec contend : Nat → IO Unit
    | 0 => compareAfter (pure ())
    | depth + 1 => compareAfter (contend depth)
  let revision := tx "SELECT revision::text FROM hydra_resource_reserved.held_cursor" true
  visits.set #[]
  contend 3
  check ((← replies.get) == #["advanced", "lost", "lost", "lost"] && (← revision) == "4" &&
    (← visits.get) == Array.replicate 4 second.call.key) "overlapping readers counted as fresh advances"
  for (row, next) in [(first, "5"), (second, "6"), (first, "7"), (second, "8")] do
    visits.set #[]
    replies.set #[]
    contend 1
    check ((← replies.get) == #["advanced", "lost"] && (← revision) == next &&
      (← visits.get) == #[row.call.key, row.call.key]) "fresh comparison missed competing winner"
  -- The same error can interrupt a save before the write or after commit.
  -- Reopen against the protected writer before deciding which row is next.
  let readHead := do
    let statement ← IO.ofExcept (HeldRound.Postgres.Cursor.statement held)
    IO.ofExcept (HeldRound.Postgres.Cursor.snapshot held (← tx statement true))
  let original ← HeldRound.Postgres.Cursor.observe tx held
  let source ← HeldRound.Postgres.Cursor.openSource tx held 1
  let (#[candidate], some token) ← source.read original.after
    | throw (IO.userError "missing first page after wrap")
  let bound := second.call.key.request
  check (candidate.call == first.call && candidate.assignment == first.assignment &&
    original.after == some (HeldRound.Postgres.Cursor.token held second.position bound) &&
    token == HeldRound.Postgres.Cursor.token held first.position bound &&
    (← readHead) == (8, original.after)) "unexpected head before interruption"
  let update ← IO.ofExcept (HeldRound.Postgres.Cursor.update held 8 original.after token)
  let interrupted := fun (commit : Bool) => do
    let drop : Hydra.Sql.Postgres.Transaction := fun sql read => do
      if read then return ← tx sql true
      check (sql == update) "attempted a different cursor comparison after restart"
      if commit then check ((← tx sql false) == "advanced") "cursor comparison did not commit"
      throw (IO.userError "interrupted marker comparison")
    let reopened ← Managed.reopen tx fleet 19
    let .error cause ← (runPage {owner with writer := drop, store := reopened.store} 1).toBaseIO
      | throw (IO.userError "lost marker reply reported success")
    check (cause.toString.contains "interrupted marker comparison") "wrong marker interruption"
  visits.set #[]
  interrupted false
  check ((← readHead) == (8, original.after) && (← visits.get) == #[first.call.key])
    "suppressed save consumed the page"
  interrupted true
  check ((← readHead) == (9, some token) && (← visits.get) == #[first.call.key, first.call.key])
    "committed save did not retain the retried page"
  reject (HeldRound.Postgres.Cursor.openSource tx {held with role := role 20} 1)
  reject (HeldRound.Postgres.Cursor.openSource tx {held with pool := "other"} 1)
  reject (HeldRound.Postgres.Cursor.openSource tx {held with mode := .ordinary} 1)
  let reopened ← Managed.reopen tx fleet 19
  reject (runPage {owner with store := reopened.store} 1)
  check ((← readHead) == (10, original.after) && !(← original.advance token) &&
    (← visits.get) == #[first.call.key, first.call.key, second.call.key] &&
    (← challenges.get) == 18 && (← sends.get) == 0)
    "lost durable suffix or accepted a stale comparison after marker repetition"
  let (final, _) ← ResourceReservedPostgres.HeldPage.read tx pin fleet.pool fleet.limits
    firstRealization lastRealization none 3 .managedWarm
  check (final == rows)
    "failed challenges sent commands or changed the held grants"
  -- Keep both grants held throughout. Each challenge succeeds, but a
  -- later command can lose its route or reach a replacement instance.
  let move := fun revision change => do
    check (← directory.update id (.realization 19) revision change) "lost directory update"
  let routeCase := fun (challenge bind observe : IO Unit) (expected : Array Control.Command) => do
    let commands ← IO.mkRef #[]
    let probes ← IO.mkRef 0
    let checks ← IO.mkRef #[]
    let verify := fun (row : ResourceReservedPostgres.HeldPage.Row) => do
      let ready := (← target.available) row.call
      checks.modify (·.push ready)
      check ready "unconfirmed managed warm directory route"
    let transport : WorkerDispatch.ScopedTransport := ⟨fun scope handle cmd => do
      commands.modify (·.push cmd)
      if scope != fleet.scope || handle != ⟨first.call.key, first.call.operation, 19,
          first.assignment, first.call.request.descriptor⟩ then
        return .error (.unobserved (IO.userError "crossed dispatch"))
      match cmd with
      | .bind =>
        if let .error e ← bind.toBaseIO then return .error (.unobserved e)
        return .ok (.binding .bound)
      | .observe =>
        if let .error e ← observe.toBaseIO then return .error (.unobserved e)
        return .ok (.observation (some ⟨.pending, none⟩))
      | _ => return .error (.unobserved (IO.userError "unexpected worker command"))⟩
    let guarded := {owner with verify, transport, challenge := do
      probes.modify (· + 1)
      challenge
      return true }
    let .error err ← (NamedRealizationConsumer.Postgres.ManagedWarm.runOnce guarded 2).toBaseIO
      | throw (IO.userError "visited a withheld route")
    check (err.toString.contains "unconfirmed managed warm worker command" && (← probes.get) == 1 &&
      (← commands.get) == expected &&
      (← checks.get) == (Array.replicate (expected.size + 1) true).push false)
      "expected a fresh route check at each command"
    let (retained, _) ← ResourceReservedPostgres.HeldPage.read tx pin fleet.pool fleet.limits
      firstRealization lastRealization none 3 .managedWarm
    check (retained == rows) "a route change altered the held assignments"
  -- Only the gate changes after the initial check. Bind cannot proceed.
  routeCase (scaler.reopen 19 changed) (pure ()) (pure ()) #[]
  scaler.reopen 19 actor
  -- Draining after Bind blocks Observe.
  routeCase (pure ()) (move 1 .drain) (pure ()) #[.bind]
  move 2 (.register actor address)
  -- Replace both gate and registration at the same address. Observe
  -- still passes. Draining during its reply blocks the pending Start.
  routeCase (pure ()) (do
    scaler.reopen 19 changed
    move 3 (.register changed address)) (move 4 .drain) #[.bind, .observe]
  IO.println "managed admission: one final slot, durable held suffix and wrap"

def main : List String → IO Unit
  | ["progress", psql, profile] =>
    exercise ((Hydra.Sql.Postgres.ServiceTarget.mk "fixture" profile).connection psql).transaction
      "" "" false (progress := true)
  | ["metadata", psql, profile, nix, nixStore, drv, output, first, second, phase] =>
    exercise ((Hydra.Sql.Postgres.ServiceTarget.mk "fixture" profile).connection psql).transaction
      nix nixStore true ⟨drv, output, first, second, some phase⟩
  | [psql, profile, strict, nix, nixStore] => do
    let tx := fun file => ((Hydra.Sql.Postgres.ServiceTarget.mk "fixture" file).connection psql).transaction
    exercise (tx strict) nix nixStore true
    exercise (tx profile) nix nixStore false
  | _ => throw (IO.userError "expected progress, metadata or two admission service files")
