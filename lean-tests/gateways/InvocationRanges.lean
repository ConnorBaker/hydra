import HydraWeb.Jobsets.Remote
import HydraQueue.NamedEvaluationConsumer
import HydraWeb.Jobsets.EvaluationAdmission
import HydraEvaluation.IetsInventoryProfile
import HydraEvaluation.IetsJournal.Reader
import HydraRegistryRpc.JobsetRunRegistry.Grpc
import HydraRegistrySQLite.JobsetRunRegistry
import HydraEvaluationSQLite.Journal
import HydraRegistryRpcLaws.JobsetRunRegistry.Grpc
import HydraWebGatewayLaws.Jobsets.Remote
import HydraTestSupport.Assertions

open Hydra.Controller Hydra.Controller.JobsetRunRegistry Lean Std.Async Std.Net
open Hydra.TestSupport (require)

-- A private constructor alone still permits the constructor tactic to
-- combine unrelated bounds with a previously accepted manifest.
example (accepted : Allocation) (_bound : Nat) (_bytes : ByteArray) : Allocation := by
  fail_if_success constructor <;> assumption
  exact accepted

example (accepted : Allocation) : ∃ owner plan, Allocation.reserve owner plan = .ok accepted :=
  accepted.exists_reserve

private def maximum := 9223372036854775807
private def ranges : Array InvocationRange := #[
  ⟨"east", maximum - 2, maximum - 1⟩, ⟨"west", maximum, maximum⟩]
private def scope := "project".toUTF8
private def key := "build".toUTF8
private def input := "original input".toUTF8

private def refused (action : IO α) (message : String) : IO Unit := do
  require (!(← action.toBaseIO).isOk) message

private def port : IO UInt16 := do
  let socket ← TCP.Socket.Server.mk
  try
    socket.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    return (← socket.getSockName).port
  finally
    socket.close

private def withListener (sqlite directory service : System.FilePath) (policy : Option AdmissionPolicy) (owner : String)
    (manifest : Array InvocationRange) (check : UInt16 → JobsetRunRegistry.Grpc.ByteRegistry → IO α)
    (probe := scope) : IO α := do
  let config := directory / s!"{owner}.json"
  let database := directory / s!"{owner}.sqlite"
  let settings := Json.mkObj [("authority", toJson owner), ("backend", toJson "sqlite"),
    ("database", toJson database), ("executable", toJson sqlite), ("invocationRanges", toJson manifest)]
  let settings := policy.elim settings fun p => settings.setObjVal! "admissionPolicy" (toJson p)
  IO.FS.writeFile config settings.compress
  let allocation ← IO.ofExcept (Allocation.reserve owner manifest)
  let authority ← match policy with
    | none => pure owner.toUTF8
    | some p => do
      let assigned ← IO.ofExcept (Assignment.qualified allocation p)
      if !(← database.pathExists) then
        refused (SQLiteJobsetRunRegistry.recoverAssigned sqlite database assigned)
          "listener implicitly provisioned a lost history"
        discard (IO.Process.run {cmd := service.toString, args := #["--initialize", config.toString]})
      pure assigned.binding
  let listener ← port
  let child ← IO.Process.spawn { cmd := service.toString, args := #[config.toString, s!"127.0.0.1:{listener}"] }
  try
    let registry := JobsetRunRegistry.Grpc.client authority (pure ⟨"127.0.0.1", listener, 2000⟩)
    for _ in [:100] do
      if (← child.tryWait).isSome then throw (IO.userError "registry exited before readiness")
      if (← (registry.lookup probe key).toBaseIO).isOk then return ← check listener registry
      IO.sleep 40
    throw (IO.userError "registry listener was unavailable")
  finally
    if (← child.tryWait).isNone then child.kill
    discard child.wait

private def withRegistry (sqlite directory service : System.FilePath) (owner : String)
    (manifest : Array InvocationRange) (check : JobsetRunRegistry.Grpc.ByteRegistry → IO α) : IO α :=
  withListener sqlite directory service none owner manifest fun _ => check

private def checkManifest : IO Unit := do
  let opened ← IO.ofExcept (Allocation.reserve "west" ranges.reverse)
  require (opened.binding == (toJson ("west", ranges)).compress.toUTF8)
    "reordering changed canonical allocation bytes"
  -- Invalid bounds still participate in the earlier overlap diagnostic.
  for (last, expected) in [(3, "duplicate registry authorities or overlapping invocation ranges"),
      (1, "expected a registry authority and positive ordered signed 64-bit invocation bounds")] do
    let .error message := Allocation.reserve "east" #[⟨"west", 3, 2⟩, ⟨"east", 1, last⟩]
      | throw (IO.userError "accepted inverted range")
    require (message == expected) "changed malformed range error precedence"
  for bad in [#[], #[⟨"east", 0, 1⟩], #[⟨"east", 3, 2⟩], #[⟨"east", 1, maximum + 1⟩],
      #[⟨"west", 1, 3⟩], #[⟨"east", 1, 2⟩, ⟨"east", 3, 4⟩],
      #[⟨"east", 1, 2⟩, ⟨"west", 2, 4⟩],
      #[⟨"east", 1, 1⟩, ⟨"west", 2, 5⟩, ⟨"north", 3, 4⟩]] do
    require (!(Allocation.reserve "east" bad).isOk) "accepted an invalid invocation range assignment"

private def checkScopeOwners (sqlite directory service : System.FilePath) : IO Unit := do
  IO.FS.createDirAll directory
  let plan : Array InvocationRange := #[⟨"east", 101, 110⟩, ⟨"west", 201, 210⟩]
  let route := Json.mkObj [("authority", toJson "east"), ("invocationRanges", toJson plan),
    ("host", toJson "127.0.0.1"), ("port", toJson 50080)]
  let parse := Lean.fromJson? (α := Hydra.Web.Jobsets.EvaluationAdmission.RegistryRoute)
  for legacy in [route, route.setObjVal! "timeoutMs" .null] do
    let parsed ← IO.ofExcept (parse legacy)
    require (parsed.timeoutMs.isNone && parsed.scopeOwners.isNone) "changed legacy optional settings"
  require (!(parse (route.setObjVal! "scopeOwner" .null)).isOk) "silently ignored misspelled scopeOwners"
  let manifest := toJson (#[⟨"tools", "second", "west"⟩, ⟨"app", "first", "east"⟩] : Array ScopeOwner)
  let owners ← IO.ofExcept (ScopeOwners.check "east" plan manifest)
  let many := toJson (#[⟨"z", "first", "east"⟩, ⟨"tools", "second", "west"⟩,
    ⟨"app", "last", "east"⟩] : Array ScopeOwner)
  let configured ← IO.ofExcept (ScopeOwners.check "east" plan many)
  require (configured.probe == (toJson ("app", "last")).compress.toUTF8 && configured.allows configured.probe &&
    !configured.allows "[\"app\", \"last\"]".toUTF8) "changed canonical first probe or normalized raw bytes"
  let plain : AdmissionPolicy := ⟨String.ofList (List.replicate 64 'a'), Json.mkObj [("slots", toJson 1)]⟩
  let policy := {plain with quota := ScopeOwners.bind (some owners) plain.quota}
  require ((← IO.ofExcept plain.encode) == (toJson plain).compress.toUTF8) "legacy policy encoding changed"
  require ((← IO.ofExcept policy.encode) != (toJson policy).compress.toUTF8)
    "legacy listener could advertise a partitioned registration authority"
  let a := (toJson ("app", "first")).compress.toUTF8
  let b := (toJson ("tools", "second")).compress.toUTF8
  let serve := fun owner ranges probe =>
    withListener sqlite directory service (some policy) owner ranges (probe := probe)
  serve "east" plan a fun _ east => serve "west" plan.reverse b fun _ west => do
    let .accepted first ← east.ensure a key input input | throw (IO.userError "missing east registration")
    -- The wrong listener receives its own correct authority on every RPC.
    let unknown := (toJson ("tools", "first")).compress.toUTF8
    for foreign in [a, ByteArray.empty, "[\"tools\", \"second\"]".toUTF8, unknown] do
      refused (west.ensure foreign key input input) "registered an unowned scope"
      refused (west.ensure foreign key (input.push 1) input) "returned a conflict for an unowned scope"
      refused (west.lookup foreign key) "looked up an unowned scope"
      refused (west.latest foreign) "reported latest for an unowned scope"
      refused (west.inventory foreign) "inventoried an unowned scope"
      refused (west.page foreign 0 1) "paged an unowned scope"
    let .accepted second ← west.ensure b key input input | throw (IO.userError "missing west registration")
    require (first.attempt == ⟨101, 0⟩ && second.attempt == ⟨201, 0⟩) "refusal consumed a registration"
    for (client, owned) in [(west, b), (east, a)] do
      require ((← client.lookup owned key).isSome && (← client.latest owned).isSome &&
        (← client.inventory owned).size == 1 && (← client.page owned 0 1).size == 1)
        "lost an owned registration"
  IO.println "two provisioned listeners enforced exact scope ownership on all five operations"

private def checkPin (sqlite directory : System.FilePath) : IO Unit := do
  let database := directory / "pin.sqlite"
  let old ← SQLiteJobsetRunRegistry.openRegistry sqlite database
  let plan : Array InvocationRange := #[⟨"one", 1, 2⟩, ⟨"two", 3, 4⟩]
  let first ← IO.ofExcept (Allocation.reserve "one" plan)
  let second ← IO.ofExcept (Allocation.reserve "two" plan)
  let selectOwner := SQLiteJobsetRunRegistry.openWithRange sqlite database
  let a ← IO.asTask (prio := .dedicated) (selectOwner first)
  let b ← IO.asTask (prio := .dedicated) (selectOwner second)
  let left ← IO.wait a
  let right ← IO.wait b
  require (left.isOk != right.isOk) "different owners both claimed one empty registry"
  let winner := if left.isOk then "one" else "two"
  let registry ← selectOwner (← IO.ofExcept (Allocation.reserve winner plan.reverse))
  let changed := if left.isOk then plan.set! 1 ⟨"two", 5, 6⟩ else plan.set! 0 ⟨"one", 7, 8⟩
  refused (selectOwner (← IO.ofExcept (Allocation.reserve winner changed))) "changed another owner's range"
  refused (old.ensure scope key input input) "stale unpartitioned writer bypassed the assignment"
  refused (SQLiteJobsetRunRegistry.openRegistry sqlite database) "omitting the assignment reopened the registry"
  refused (SQLiteJobsetRunRegistry.openAttachedRegistry sqlite database winner.toUTF8) "attached an unrelated gateway"
  refused (IO.Process.run { cmd := sqlite.toString, args := #["-batch", "-bail", "-init", "/dev/null",
    database.toString, "INSERT INTO hydra_jobset_runs(scope,trigger,submission,binding) VALUES(X'',X'',X'',X'');"] })
    "legacy SQL allocated outside the configured protocol"
  let .accepted firstRun ← registry.ensure scope key input input
    | throw (IO.userError "pinned registry lost its first key")
  require (firstRun.attempt.invocation.toNat == (if left.isOk then first.first else second.first))
    "failed claims changed the allocation"
  let queue ← SQLiteJobsetRunRegistry.openReader sqlite database
  require ((← queue.inventory scope).size == 1) "scheduler could not read the registration"
  refused (queue.ensure scope key input input) "scheduler reader acquired write authority"
  let legacy := directory / "ordinary.sqlite"
  let unpartitioned ← SQLiteJobsetRunRegistry.openRegistry sqlite legacy
  let .accepted _ ← unpartitioned.ensure scope key input input | throw (IO.userError "legacy registration failed")
  refused (SQLiteJobsetRunRegistry.openWithRange sqlite legacy first) "silently migrated an existing registration"

open Hydra.Web.Jobsets Hydra.Evaluator

private def profile : Profiles.Profile := { key := "shared", source := "/jobs.nix" }

private def register (registry : JobsetRunRegistry.Grpc.ByteRegistry) (name : Scope)
    (producer : ProducerBinding) : IO DurableReceipt := do
  let job : Jobset := {
    project := name.1, name := name.2, source := profile.source,
    selections := #[⟨["job"], "out"⟩] }
  let service ← openDurable #[job] registry fun _ => pure producer
  let .accepted run false ← service.register name "build" false
    | throw (IO.userError "expected a fresh scoped registration")
  require (run.scope == name && run.binding.producer == producer) "registration changed the chosen producer"
  return run

private def withPolicy (sqlite directory service : System.FilePath) (policy : AdmissionPolicy)
    (authority owner : String) (manifest : Array InvocationRange)
    (check : JobsetRunRegistry.Grpc.ByteRegistry → IO α) : IO α :=
  withListener sqlite directory service (some policy) owner manifest fun listener _ => do
    let route : EvaluationAdmission.RegistryRoute := ⟨owner, manifest, "127.0.0.1", listener.toNat, some 2000, none⟩
    let unqualified := JobsetRunRegistry.Grpc.client owner.toUTF8 (pure ⟨"127.0.0.1", listener, 2000⟩)
    refused (unqualified.ensure scope key input input) "unqualified client accepted"
    let fresh := directory / "fresh.sqlite"
    discard (SQLiteJobsetRunRegistry.openRegistry sqlite fresh)
    refused (route.open sqlite fresh ⟨"shared", 1⟩ #[authority]) "fresh ledger recovered the old registry"
    let db := directory / "admission.sqlite"
    refused (route.open sqlite db ⟨"shared", 2⟩ #[authority]) "changed quota recovered the registry"
    let (client, _) ← route.open sqlite db ⟨"shared", 1⟩ #[authority]
    check client

-- Keep a single policy and one protected evaluator across both registry restarts.
-- Copy the east allocator before its first registration to test the continuity premise.
private def checkLaunch (sqlite directory service : System.FilePath) (exe : String)
    (id : JournalAuthority.Id) (ep : Hydra.Evaluator.Grpc.Endpoint) : IO Unit := do
  let plan : Array InvocationRange := #[⟨"east", 101, 110⟩, ⟨"west", 201, 210⟩]
  let db := directory / "admission.sqlite"
  discard (SQLiteJobsetRunRegistry.openRegistry sqlite db)
  let openPool := EvaluationAdmission.openIndependent sqlite db plan ⟨"shared", 1⟩ #[id.val] false
  let (pool, policy) ← openPool
  let serve := withPolicy sqlite directory service policy id.val
  let producer := fun token => ({
    profile := profile.key, journalSource := profile.binding exe,
    authority := some id.val, operation := some ⟨Array.replicate 32 token⟩ } : ProducerBinding)
  let fresh ← serve "east" plan fun east => serve "west" plan.reverse fun west => do
    discard <| IO.Process.run {
      cmd := sqlite.toString, cwd := some directory,
      args := #["east.sqlite", "VACUUM INTO 'copy.sqlite';"] }
    let a ← register east ("app", "first") (producer 1)
    let b ← register west ("tools", "second") (producer 2)
    require (a.attempt == ⟨101, 0⟩ && b.attempt == ⟨201, 0⟩ && a.triggerId == b.triggerId)
      "scoped triggers did not reach independent owner ranges"
    for run in [a, b] do
      let reserved ← pool.forRun id.val ep run
      let .ok (.admission .admitted) ← reserved.openJournal
        | throw (IO.userError "reserved evaluator did not admit a fresh attempt")
      reserved.checkOpen
      for poll in [:100] do
        if ← reserved.observeTerminal then break
        if poll == 99 then throw (IO.userError "missing terminal observation for the reserved slot")
        IO.sleep 25
      let .ok observed ← Hydra.Evaluator.Grpc.readPageAtAuthority ep id run.attempt 0 1
        | throw (IO.userError "missing qualified page")
      let .page page := observed.value | throw (IO.userError "missing registered attempt")
      require (page.attempt == run.attempt && page.source == run.binding.producer.reportSource &&
        page.terminal == some ⟨0, IetsJournal.encodeTerminal .completed⟩)
        "launch changed the operation, profile, attempt or terminal outcome"
    return [("east", a), ("west", b)]
  refused (EvaluationAdmission.openSQLite sqlite db (some (⟨"shared", 1⟩, #[id.val])))
    "independent gateway silently reverted to local allocation"
  let (reopened, _) ← openPool
  for (owner, run) in fresh do
    withPolicy sqlite directory service policy id.val owner plan fun registry => do
      let restored ← openDurable #[] registry fun _ => throw (IO.userError "replay resolved a new producer")
      let .accepted prior true ← restored.register run.scope run.triggerId false
        | throw (IO.userError "replacement registry did not replay the trigger")
      require (prior == run) "replay changed the scoped receipt"
      let .conflict ← restored.register run.scope run.triggerId true
        | throw (IO.userError "changed force replayed the receipt")
      let replay ← reopened.forRun id.val ep prior
      let .ok .observed ← replay.openJournal
        | throw (IO.userError "terminal replay attempted another Start")
      refused (reopened.forRun "different" ep prior) "wrong authority recovered the same producer"
  -- An independently writable copy can assign the same launch parameters
  -- to a different scope. A matching grant and terminal alone cannot tell.
  let east ← IO.ofExcept (Allocation.reserve "east" plan)
  let qualified ← IO.ofExcept (Assignment.qualified east policy)
  let copy ← SQLiteJobsetRunRegistry.recoverAssigned sqlite (directory / "copy.sqlite") qualified
  let other ← register copy ("fork", "third") (producer 1)
  require (other.attempt == ⟨101, 0⟩) "fork control did not repeat the first attempt"
  let .ok .observed ← (← reopened.forRun id.val ep other).openJournal
    | throw (IO.userError "fork control did not alias the original terminal")
  let drift := ByteArray.mk (Array.replicate 32 3)
  let request : Profiles.Request := ⟨other.attempt, profile.key⟩
  let changed ← reopened.producer id.val ep request (profile.binding exe) drift
  refused changed.checkOpen "a different operation recovered the original grant"
  let .error (.status status) ← Hydra.Evaluator.Grpc.Start.startAtAuthorityOn ep id request
      (profile.binding exe) drift | throw (IO.userError "Start accepted a different operation")
  require (status.code == .failedPrecondition) "unexpected Start refusal for changed operation"

-- Two independent histories assign the same triggers in opposite order.
-- Only the first history is allowed to issue a grant.
open Hydra.Completion RemoteEvaluationWork in
private def checkUnanswered (sqlite directory : System.FilePath) (config changed : NamedQueue.Config)
    (job : Jobset) (producer : ProducerBinding) (id : JournalAuthority.Id)
    (ep : Hydra.Evaluator.Grpc.Endpoint) : IO Unit := do
  let plan : Array InvocationRange := #[⟨"scheduler", 321, 322⟩]
  let allocation ← IO.ofExcept (Allocation.reserve "scheduler" plan)
  let openRegistry := SQLiteJobsetRunRegistry.openWithRange sqlite (directory / "lost.sqlite") allocation
  let original ← openRegistry
  let address := (job.project, job.name)
  let service : JobsetRunRegistry.Grpc.ByteRegistry → IO DurableService := fun registry => do
    return NamedQueue.enroll config (← openDurable #[job] registry fun _ => pure producer)
  let lost := "lost scheduled acceptance"
  let hidden ← service {original with ensure := fun s t request binding => do
    let .accepted _ ← original.ensure s t request binding
      | throw (IO.userError "missing fresh commit")
    throw (IO.userError lost)}
  let .error error ← (hidden.register address "original" false).toBaseIO
    | throw (IO.userError "unexpected receipt")
  require (error.toString == lost) "failure before Ensure committed"
  let observer ← service (← openRegistry)
  let some run ← observer.lookup address "original" | throw (IO.userError "missing hidden acceptance")
  let .accepted later false ← observer.register address "later" false
    | throw (IO.userError "missing successor")
  let some latest ← observer.latest address | throw (IO.userError "missing latest")
  let some next ← observer.lookup address "later" | throw (IO.userError "missing successor lookup")
  require (next == latest) "latest disagreed with the successor lookup"
  require (run.attempt == ⟨321, 0⟩ && later.attempt == ⟨322, 0⟩ && latest == later &&
    run.binding == later.binding) "expected a later invocation of the same work"
  let mirror ← SQLiteJobsetRunRegistry.openWithRange sqlite (directory / "mirror.sqlite") allocation
  let reversed ← service mirror
  let .accepted _ false ← reversed.register address "later" false
    | throw (IO.userError "missing reverse permutation")
  let .accepted crossed false ← reversed.register address "original" false
    | throw (IO.userError "missing crossed registration")
  let encoded := (toJson address).compress.toUTF8
  let some a ← original.lookup encoded "original".toUTF8 | throw (IO.userError "lost first row")
  let some sibling ← original.lookup encoded "later".toUTF8 | throw (IO.userError "lost successor row")
  let some b ← mirror.lookup encoded "original".toUTF8 | throw (IO.userError "lost crossed row")
  require (crossed.attempt == later.attempt && a.attempt == run.attempt &&
    b.attempt == later.attempt && a.request == b.request && a.binding == b.binding &&
    sibling.attempt == b.attempt && sibling.request == b.request && sibling.binding == b.binding)
    "expected only the invocation to differ"
  let recover := fun (registry : JobsetRunRegistry.Grpc.ByteRegistry) (cfg : NamedQueue.Config)
      (receipt : DurableReceipt) => do
    let #[_, (authority, op, request)] ← NamedQueue.registeredOffers registry cfg receipt
      | throw (IO.userError "missing retained offers")
    require (authority == id.val && op == 17) "changed registered offer"
    return (⟨⟨receipt.attempt.invocation, receipt.attempt.number⟩, op, request⟩ : GrantCall)
  let openStore := ResourceReservedSQLite.openStore sqlite (directory / "lost-ledger.sqlite")
    config.pool config.resourceLimits
  let route := Endpoint.grpcProtected id 7 ep
  let store ← openStore
  let call ← recover original config run
  store.authority.reserve call.key
  let .grant (.recorded (.granted 0)) ← store.authority.grant call.key call.operation call.request
    | throw (IO.userError "missing original grant")
  NamedEvaluationConsumer.advance Hydra.Evaluator.IetsInventoryProfile.executionDecoder
    store route call 0 (fun _ => pure false)
  let reopened ← openRegistry
  let replacement := NamedQueue.enroll changed (← openDurable #[] reopened fun _ =>
    throw (IO.userError "hidden acceptance was resolved afresh"))
  let .accepted replay true ← replacement.register address "original" false
    | throw (IO.userError "lost the original registration behind its successor")
  require (replay == run) "exhausted replay followed a successor"
  let .error mismatch ← (NamedQueue.registeredOffers mirror changed replay).toBaseIO
    | throw (IO.userError "crossed invocation supplied the enrollment")
  require (mismatch.toString == "scheduled registration does not match this trigger")
    "unexpected crossed enrollment failure"
  let ledger ← openStore
  let successor ← recover reopened changed latest
  let .error .unconfirmedGrant ← NamedCapacity.begin ledger route successor
    | throw (IO.userError "expected no grant for the successor")
  let .ok .existing ← NamedCapacity.begin ledger route (← recover reopened changed replay)
    | throw (IO.userError "retry did not resume the original journal")
  let .ok page ← Hydra.Evaluator.Grpc.readPageAtAuthority ep id later.attempt 0 1
    | throw (IO.userError "successor journal unreadable")
  let .unknown := page.value | throw (IO.userError "retry consumed the successor")
  IO.println "Hidden acceptance recovered its original Start and excluded the successor"

open Hydra.Completion RemoteEvaluationWork in
private def checkScheduled (other : JournalAuthority.Id) (stale : Hydra.Evaluator.Grpc.Endpoint)
    (sqlite directory _service : System.FilePath) (exe : String)
    (id : JournalAuthority.Id) (ep : Hydra.Evaluator.Grpc.Endpoint) : IO Unit := do
  let plan : Array InvocationRange := #[⟨"scheduler", 301, 301⟩]
  let allocation ← IO.ofExcept (Allocation.reserve "scheduler" plan)
  let openRegistry := SQLiteJobsetRunRegistry.openWithRange sqlite (directory / "scheduled.sqlite") allocation
  let registry ← openRegistry
  require (other.val != id.val) "the evaluators share a journal identity"
  let alternative := fun authority worker op =>
    (⟨⟨worker, op, 7, #[⟨"cpu", 1⟩]⟩, authority⟩ : EvaluationEnrollment.Alternative)
  let config : NamedQueue.Config := {
    ledger := directory / "ledger.sqlite", pool := "queue", resourceLimits := #[⟨"cpu", 1⟩]
    evaluation := .alternatives (alternative other.val "first" 11) #[alternative id.val "second" 17] }
  let candidate := fun (n : UInt8) => ({
    profile := profile.key, journalSource := profile.binding exe,
    operation := some ⟨Array.replicate 32 n⟩ } : ProducerBinding)
  let job : Jobset := ⟨"project", "scheduled", true, profile.source, #[], #[⟨["job"], "out"⟩]⟩
  -- Both lookups must miss before either candidate can reach Ensure.
  let left ← IO.Promise.new (α := Unit)
  let right ← IO.Promise.new (α := Unit)
  let race := fun handle (here peer : IO.Promise Unit) token => IO.asTask (prio := .dedicated) do
    try
      let service := NamedQueue.enroll config (← openDurable #[job] handle fun _ => do
        here.resolve ()
        IO.wait peer.result!
        pure (candidate token))
      service.register ("project", "scheduled") "build" false
    finally
      here.resolve ()
  let second ← openRegistry
  let a ← race registry left right 42
  let b ← race second right left 43
  let .ok (.accepted run x) ← IO.wait a | throw (IO.userError "first scheduled trigger failed")
  let .ok (.accepted peer y) ← IO.wait b | throw (IO.userError "second scheduled trigger failed")
  let producer := candidate (if x then 43 else 42)
  require (x != y && run == peer && run.binding.producer == producer)
    "racing caller lost the winner's operation"
  let #[_, (authority, op, request)] ← NamedQueue.registeredOffers registry config run
    | throw (IO.userError "missing registered alternatives")
  require (authority == id.val && op == 17 && run.attempt == ⟨301, 0⟩) "wrong scheduled offer"
  let openLedger := ResourceReservedSQLite.openStore sqlite config.ledger config.pool config.resourceLimits
  let store ← openLedger
  let key : Key := ⟨run.attempt.invocation, run.attempt.number⟩
  let call : GrantCall := ⟨key, op, request⟩
  store.authority.reserve key
  let .grant (.recorded (.granted 0)) ← store.authority.grant key op request
    | throw (IO.userError "missing named grant")
  let .error .wrongEndpoint ← NamedCapacity.begin store (Endpoint.grpcProtected other 7 ep) call
    | throw (IO.userError "an unselected journal could start the scheduled attempt")
  let .error (.start (.status status)) ← NamedCapacity.begin store (Endpoint.grpcProtected id 7 stale) call
    | throw (IO.userError "stale evaluator address accepted the selected grant")
  require (status.code == .failedPrecondition && status.message == "wrong evaluator authority")
    "Start failed for a different reason"
  for (journal, endpoint) in [(other, stale), (id, ep)] do
    let .ok page ← Hydra.Evaluator.Grpc.readPageAtAuthority endpoint journal run.attempt 0 1
      | throw (IO.userError "failed to inspect a journal after refusal")
    let .unknown := page.value | throw (IO.userError "refused Start consumed an attempt")
  let route := Endpoint.grpcProtected id 7 ep
  NamedEvaluationConsumer.advance Hydra.Evaluator.IetsInventoryProfile.executionDecoder
    store route call 0 (fun _ => pure false)
  let reopened ← openRegistry
  let changed := {config with evaluation := .alternatives (alternative other.val "new" 99) #[]}
  let restored := NamedQueue.enroll changed (← openDurable #[] reopened fun _ =>
    throw (IO.userError "replay resolved a new producer"))
  let .accepted replay true ← restored.register run.scope run.triggerId false
    | throw (IO.userError "lost scheduled registration after exhaustion")
  require (run == replay) "retry changed the scheduled receipt"
  let ledger ← openLedger
  let .ok .existing ← NamedCapacity.begin ledger route call
    | throw (IO.userError "missing scheduled Start replay")
  let assignment := NamedQueue.readAssignment reopened changed ledger.authority (fun _ _ _ _ => pure #[])
  let routes : Array RemoteEvaluator := #[⟨id.val, ep.host, ep.port.toNat, some exe⟩]
  for _ in [:100] do
    let some (grant, _, .ok (session, .ok status)) ← RemoteEvaluator.inspect routes assignment replay
      | throw (IO.userError "could not observe the scheduled grant")
    require (grant == ⟨id.val, op, 0⟩ && session.receipt == run && session.source == producer.reportSource)
      "inspection changed the journal, assignment or registered inputs"
    if let .sealed ⟨0, .succeeded⟩ := status then
      checkUnanswered sqlite directory config changed job (candidate 44) id ep
      IO.println "Scheduled grant, protected Start replay and sealed observation agreed."
      return
    IO.sleep 25
  throw (IO.userError "scheduled evaluation did not seal")

private def checkEvaluator (check : System.FilePath → System.FilePath → System.FilePath → String →
    JournalAuthority.Id → Hydra.Evaluator.Grpc.Endpoint → IO Unit)
    (sqlite directory service evaluator : System.FilePath) (exe : String) : IO Unit := do
  IO.FS.createDirAll directory
  let db := directory / "journal.sqlite"
  let id ← JournalAuthority.SQLite.provision sqlite db
  let config := directory / "evaluator.json"
  IO.FS.writeFile config (Json.mkObj [("journal", toJson db), ("sqlite", toJson sqlite),
    ("iets", toJson exe), ("profiles", toJson #[profile]), ("prelaunchAuthority", toJson id.val)]).compress
  let listener ← port
  let ep : Hydra.Evaluator.Grpc.Endpoint := ⟨"127.0.0.1", listener, 5000⟩
  let child ← IO.Process.spawn { cmd := evaluator.toString, args := #[config.toString, s!"127.0.0.1:{listener}"] }
  try
    for _ in [:100] do
      if (← child.tryWait).isSome then throw (IO.userError "evaluator exited before readiness")
      if (← Hydra.Evaluator.Grpc.readPageAtAuthority ep id ⟨101, 0⟩ 0 1).isOk then
        return ← check sqlite directory service exe id ep
      IO.sleep 40
    throw (IO.userError "protected evaluator listener was unavailable")
  finally
    if (← child.tryWait).isNone then child.kill
    discard child.wait

def main (args : List String) : IO Unit := do
  let [sqlite, directory, service, evaluator, exe] := args
    | throw (IO.userError "expected SQLITE DIRECTORY TRIGGER_REGISTRY EVALUATOR EMPTY_PRODUCER")
  IO.FS.createDirAll directory
  let directory ← IO.FS.realPath directory
  checkManifest
  checkScopeOwners sqlite (directory / "owners") service
  checkEvaluator (fun sql dir registry path other stale => do
    checkLaunch sql dir registry path other stale
    checkEvaluator (checkScheduled other stale) sqlite (directory / "scheduled") service evaluator exe)
    sqlite (directory / "launch") service evaluator exe
  IO.println "scoped grants, protected evaluator replay and copied writer alias checked"
  checkPin sqlite directory
  let journal ← Hydra.Evaluator.SQLiteJournal.openJournal sqlite (directory / "shared.sqlite")
  let serve := withRegistry sqlite directory service
  serve "east" ranges fun east => serve "west" ranges.reverse fun west => do
    for (owner, expected, source) in [(east, maximum - 2, "east"), (west, maximum, "west")] do
      let .accepted run ← owner.ensure scope key input source.toUTF8
        | throw (IO.userError "independent registry refused the same local trigger")
      require (run.attempt == ⟨expected.toUInt64, 0⟩) "listener ignored its assigned interval"
      let .created ← journal.begin run.attempt source.toUTF8
        | throw (IO.userError "independent invocations collided in a shared evaluator journal")
    let .accepted last ← east.ensure scope (key.push 1) input input
      | throw (IO.userError "lost the last key in an inclusive interval")
    require (last.attempt.invocation.toNat == maximum - 1) "wrong last key"
  for (authority, expected) in [("west", maximum), ("east", maximum - 2)] do
    serve authority ranges fun restarted => do
      let .exhausted ← restarted.ensure scope (key.push 2) input input
        | throw (IO.userError "exhausted registry escaped its range")
      let .replayed prior ← restarted.ensure scope key input "changed".toUTF8
        | throw (IO.userError "exhaustion hid the committed receipt")
      require (prior.attempt.invocation.toNat == expected && prior.binding == authority.toUTF8)
        "restart changed the journal key or source"
      let .conflict ← restarted.ensure scope key (input.push 1) input
        | throw (IO.userError "exhaustion hid a conflicting request")
  IO.println "independent registry ranges, shared journal, pinned restart and exhaustion passed"
