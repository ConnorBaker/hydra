import HydraDeliveryFiles.NamedDelivery.Command
import HydraDeliveryNix.NamedDelivery.Publication.Managed
import HydraDeliveryPostgres.NamedDelivery.Journal.Handoff
import HydraDeliveryNix.Store.NamedReceipt.Receiver
import HydraDeliveryRpc.NamedDelivery.Grpc
import HydraDirectoryPostgres.ExecutorDirectory
import HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
import HydraSqlPostgres.Service
import HydraWorkerFilesystem.ExecutionBoundary
import HydraQueuePostgres.NamedRealizationConsumer
import HydraNixExecution.LaunchScope
import HydraNixExecution.NativeResult
import HydraWorkerRecoveryPostgres.Evidence
import HydraWorkerRpc.WorkerDispatch.Grpc
import HydraQueuePostgres.RegistrationAdmission
import HydraQueuePostgres.NamedEvaluationConsumer
import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import HydraQueuePostgres.NamedEvaluationMaterialization.Roster
import HydraQueuePostgres.NamedEvaluationMaterialization.Successor
import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Selection
import HydraWeb.Jobsets.Remote
import HydraWeb.Jobsets.Durable
import HydraElasticityPostgres.Managed
import HydraQueueNix.NamedPlacement.Offer
import HydraEvaluation.IetsJournal.Reader
import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraEvaluation.IetsInventoryProfile
import HydraEvaluation.ManagedIets.Descriptor
import HydraAdmission.RemoteEvaluationWork.Quiescence
import HydraEvaluationSQLite.Journal
import HydraEvaluationSQLite.JournalAuthority
import HydraQueuePostgres.RegistrationPage
import HydraQueuePostgres.HeldRound
import HydraAdmissionPostgres.GrantProposalJournal
import HydraCompletionPostgres.ResourceReserved
import HydraQueue.DurableQueue.Capacity.Observation
import HydraQueue.DurableQueue.EnrollmentPlacements
import HydraQueue.DurableQueue.RequestRange
import HydraQueuePostgres.Enrollment
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import HydraWorkerRpcLaws.WorkerDispatch.Grpc
import HydraDeliveryFilesLaws.NamedDelivery.Command
import HydraDeliveryPostgresLaws.NamedDelivery.Journal
import HydraQueuePostgresLaws.Enrollment
import HydraQueuePostgresLaws.JointRealizationConsumer
import HydraQueuePostgresLaws.NamedEvaluationConsumer
import HydraQueuePostgresLaws.NamedEvaluationMaterialization
import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor
import HydraQueuePostgresLaws.NamedRealizationConsumer
import HydraQueuePostgresLaws.RegistrationAdmission
import HydraWebGatewayLaws.Jobsets.Remote

/- A fixed PostgreSQL writer holds the caller journal and reservation pool.
Two separate registration histories deliberately allocate the same keys.
A protected evaluator reports one job before sealing. The optional guest also executes the child. -/

open Hydra.Completion Hydra.Controller Hydra.Controller.DurableQueue
open Hydra.Completion.ResourceReservation (Binding Limit)
open Lean (Json toJson)

private abbrev Call := Hydra.GrantProposal.Call UInt64 UInt64 String
private abbrev Frame := LiveAdmission.Inventory UInt64 UInt64 String
private def limits : Array Limit := #[⟨"io", 1⟩, ⟨"cpu", 3⟩]

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def enrollment (cpu : Nat) (first : Bool) : Json :=
  let demand := if first then #[("io", 1), ("cpu", cpu)] else #[("cpu", cpu)]
  Json.mkObj [("placements", toJson #[Json.mkObj [
    ("id", toJson (if first then "build" else "test")), ("worker", toJson "worker"),
    ("claimant", toJson (19 : UInt64)), ("operation", toJson (73 : UInt64)),
    ("descriptor", toJson (if first then "compile" else "check")),
    ("demand", toJson (demand.map fun (n, k) => Json.mkObj [("name", toJson n), ("units", toJson k)]))]])]

private def tokenBytes := Array.replicate 32 (7 : UInt8)

private def producer (authority : String) : ByteArray :=
  (Json.mkObj [
    ("producer", Json.mkObj [("profile", toJson "jobs"), ("authority", toJson authority),
      ("journalSource", toJson ("config".toUTF8.data.map UInt8.toNat)), ("operation", toJson (tokenBytes.map UInt8.toNat))]),
    ("evaluationPlacement", toJson (EvaluationEnrollment.Placement.mk "eval" 3 4 #[⟨"cpu", 1⟩]))]).compress.toUTF8

private def source (transaction : Hydra.Sql.Postgres.Transaction) (seed changed : Bool) : IO Frame := do
  let runs ← PostgresJobsetRunRegistry.openWith transaction
  let registry ← PostgresRealizationRegistration.openWith transaction firstRealization lastRealization
  let scope := "project".toUTF8
  let token := "push".toUTF8
  let input := (if changed then "another revision" else "original revision").toUTF8
  let binding := producer (if changed then "foreign" else "local")
  if seed then
    let .accepted _ ← runs.ensure scope token input binding | throw (IO.userError "missing run")
  let some run ← runs.lookup scope token | throw (IO.userError "missing retained run")
  check (run.request == input && run.binding == binding && run.attempt.invocation == 1 &&
    run.attempt.number == 0) "changed invocation"
  let intent (first : Bool) : RealizationHandoff.SelectedIntent :=
    let name := if first then (if changed then "foreign" else "build") else "test"
    let cpu := if first then 1 else if changed then 1 else 2
    ⟨⟨run.attempt, [name], "out"⟩, if first then 0 else 1, (enrollment cpu first).compress.toUTF8⟩
  if seed then
    for item in [intent true, intent false] do
      let .registered _ ← registry.ensure item | throw (IO.userError "registration failed")
  let rows := (← registry.observe).qsort (fun x y => x.2.request < y.2.request)
  check (decide (rows = #[(intent true, ⟨firstRealization, 0⟩), (intent false, ⟨firstRealization + 1, 0⟩)]))
    "registration history changed"
  let work ← LiveAdmission.realizations registry fun i =>
    placements (.named limits) i.evidence (intent := some i)
  return ⟨"named", work⟩

private def call (first : Bool) : IO Call := do
  let work := if first then "compile" else "check"
  let demand := if first then #[⟨"cpu", 1⟩, ⟨"io", 1⟩] else #[⟨"cpu", 2⟩]
  let descriptor ← IO.ofExcept (Binding.encode ⟨work, demand⟩)
  return ⟨⟨if first then firstRealization else firstRealization + 1, 0⟩, 73, ⟨19, none, descriptor⟩⟩

private def enrolled (frame : Frame) (c : Call) : Bool :=
  frame.work.any (fun w => w.key == c.key && hasExactOffer w.placements c)

-- The fixed connections stand in for protected readers. Source and ledger
-- observations here are synthetic. Neither database names nor equal offer
-- bytes authenticate an otherwise replaceable registration history.
private def pointReads (original other : Hydra.Sql.Postgres.Transaction) (first : Call) : IO Unit := do
  let origin : RegistrationOrigin := ⟨"runs", "selections"⟩
  let authorization : RegistrationAuthorization := ⟨origin, some "route"⟩
  let guard : RegistrationBinding := ⟨authorization, true, pure ⟨origin, some "route"⟩, pure authorization⟩
  let read := fun sql => original sql true
  let foreignRead := fun sql => other sql true
  let intent : RealizationHandoff.SelectedIntent :=
    ⟨⟨⟨1, 0⟩, ["build"], "out"⟩, 0, (enrollment 1 true).compress.toUTF8⟩
  let item := PostgresEnrollment.Entry.realization intent
  let accepts := PostgresEnrollment.check read guard limits
  check (← accepts item "build" "worker" first) "missing selection"
  check (!(← accepts item "build" "other" first) && !(← accepts item "other" "worker" first) &&
    !(← accepts item "build" "worker" { first with operation := 74 }) &&
    !(← accepts item "build" "worker" { first with request.claimant := 20 }) &&
    !(← accepts item "build" "worker" { first with key.generation := 1 }) &&
    !(← accepts (.realization { intent with ordinal := 1 }) "build" "worker" first))
    "wrong worker, alternative, operation, claimant, generation or ordinal"
  let foreignGuard := { guard with observe := pure ⟨⟨"foreign", "other"⟩, some "route"⟩ }
  check (!(← PostgresEnrollment.check foreignRead foreignGuard limits item "build" "worker" first))
    "equal grant hid a different selected job"
  let rejects := fun (b : RegistrationBinding) => do
    let result ← (PostgresEnrollment.check read b limits item "build" "worker" first).toBaseIO
    check (!result.isOk) "did not recheck startup pair"
  rejects foreignGuard
  rejects { guard with authorize := pure { authorization with activation := some "different" } }
  let attempt : Hydra.Evaluator.Journal.Attempt := ⟨1, 0⟩
  let entry := PostgresEnrollment.Entry.evaluation "project".toUTF8 "original revision".toUTF8
    (producer "local") attempt
  let work ← IO.ofExcept (RemoteEvaluationWork.Descriptor.create attempt "local" "jobs"
    "config".toUTF8 ⟨tokenBytes⟩)
  let descriptor ← IO.ofExcept (Binding.encode ⟨work.encode, #[⟨"cpu", 1⟩]⟩)
  let evaluation : Call := ⟨⟨1, 0⟩, 3, ⟨4, none, descriptor⟩⟩
  check (← accepts entry "eval" "eval" evaluation) "missing producer"
  let otherScope := PostgresEnrollment.Entry.evaluation "other".toUTF8 "original revision".toUTF8
    (producer "local") attempt
  check (!(← accepts otherScope "eval" "eval" evaluation)) "changed evaluation scope"
  let crossed ← IO.ofExcept (RemoteEvaluationWork.Descriptor.create attempt "foreign" "jobs"
    "config".toUTF8 ⟨tokenBytes⟩)
  let wrong ← IO.ofExcept (Binding.encode ⟨crossed.encode, #[⟨"cpu", 1⟩]⟩)
  check (!(← accepts entry "eval" "eval" { evaluation with request.descriptor := wrong }) &&
    !(← accepts entry "eval" "eval" { evaluation with key.generation := 1 }))
    "changed producer or generation"

private def rejectPage (action : IO α) : IO Unit := do
  let .error _ ← action.toBaseIO | throw (IO.userError "invalid registration page accepted")

-- The caller supplies the history checks. The cursor here is a fixture
-- input, independent of any deployed PostgreSQL cursor persistence.
private def pages (tx : Hydra.Sql.Postgres.Transaction) (seed : Bool) (first second : Call) : IO Unit := do
  let invalid : RegistrationSource := ⟨pure (some 0), fun _ _ => pure #[]⟩
  rejectPage (invalid.turn 0 0)
  for rows in [#[1, 2], #[2, 2], #[3, 2], #[2, 3, 4], #[firstRealization]] do
    check ((boundedRegistrations id 1 lastEvaluation 1 3 2 rows).toOption.isNone) "invalid page bounds"
  let origin : RegistrationOrigin := ⟨"runs", "selections"⟩
  let auth : RegistrationAuthorization := ⟨origin, some "route"⟩
  let guard : RegistrationBinding := ⟨auth, true, pure ⟨origin, auth.activation⟩, pure auth⟩
  let runs ← PostgresJobsetRunRegistry.openWith tx
  let add (scope : String) := do
    let .accepted _ ← runs.ensure scope.toUTF8 "next".toUTF8 "request".toUTF8 (producer "local")
      | throw (IO.userError "expected a fresh registration")
  if seed then
    add "side"
    add "project"
  let calls ← IO.mkRef 0
  let read := fun sql => do
    calls.modify (· + 1)
    tx sql true
  let reader := PostgresRegistration.reader read
  let scopes := #["side", "project", "empty"]
  let visit (binding : RegistrationBinding) (p : PagePosition) := do
    calls.set 0
    PostgresRegistration.page read binding limits scopes 16 (pure {
      after := some (toJson p).compress
      advance := fun _ => throw (IO.userError "unexpected cursor comparison") })
  let initial : PagePosition := ⟨0, #[0, 0, 0, 0], none⟩
  let empty ← visit guard initial
  check (empty.work.isEmpty && (← calls.get) == 1) "missing empty turn"
  let project ← visit guard (empty.position.advance 0)
  check (project.work.map (·.key.request) == #[1, 3] && (← calls.get) == 2 &&
    project.position.through == some #[0, 3, 0, 0]) "mixed evaluation scopes"
  for row in project.work do
    let .evaluation := row.kind | throw (IO.userError "changed evaluation kind")
    let attempt : Hydra.Evaluator.Journal.Attempt := ⟨row.key.request, 0⟩
    let work ← IO.ofExcept (RemoteEvaluationWork.Descriptor.create attempt "local" "jobs"
      "config".toUTF8 ⟨tokenBytes⟩)
    let descriptor ← IO.ofExcept (Binding.encode ⟨work.encode, #[⟨"cpu", 1⟩]⟩)
    let expected : Call := ⟨⟨row.key.request, 0⟩, 3, ⟨4, none, descriptor⟩⟩
    check (row.key == expected.key && PostgresEnrollment.matchesOffer row.placements "eval" "eval" expected)
      "wrong evaluation attempt or offer"
  let side ← visit guard (project.position.advance 1)
  check (side.work.map (·.key.request) == #[2]) "lost neighboring source"
  let selected ← visit guard (side.position.advance 2)
  check (enrolled ⟨"selected", selected.work⟩ first && enrolled ⟨"selected", selected.work⟩ second)
    "lost selected realization offers"
  for row in selected.work do
    let .realization := row.kind | throw (IO.userError "changed realization kind")
  let partialTurn := selected.position.advance firstRealization
  let suffix ← visit guard (partialTurn.advance 0)
  check (suffix.work.map (·.key.request) == #[3] && (← calls.get) == 1)
    "failed to resume bounded evaluation suffix"
  let remaining ← visit guard ((suffix.position.advance 3).advance 2)
  check (remaining.work.map (·.key) == #[second.key] && (← calls.get) == 1)
    "failed to resume bounded realization suffix"
  let legacy ← visit guard ⟨1, #[0, 1, 0, 0], none⟩
  check (legacy.work.map (·.key.request) == #[3] && (← calls.get) == 2) "lost legacy suffix"
  rejectPage (visit guard ⟨1, #[0, 4, 0, 0], none⟩)
  rejectPage (visit guard ⟨1, #[0, 3, 0, 0], some #[0, 4, 0, 0]⟩)
  rejectPage (visit {guard with authorize := pure {auth with activation := none}} initial)
  rejectPage (visit {guard with observe := pure ⟨origin, none⟩} (partialTurn.advance 0))
  let #[(trigger, run)] ← reader.evaluationPage "project".toUTF8 0 1 16
    | throw (IO.userError "ignored invocation cut")
  let some point ← runs.lookup "project".toUTF8 trigger | throw (IO.userError "missing trigger")
  check (point.attempt == run.attempt && point.request == run.request && point.binding == run.binding &&
    run.attempt.invocation == 1) "page disagrees with trigger lookup"
  let #[(intent, key)] ← reader.realizationPage 0 firstRealization 16
    | throw (IO.userError "ignored realization cut")
  let atKey ← PostgresRealizationRegistration.byKeyUsing read key
  check (key == first.key && decide (atKey = some intent)) "page disagrees with selection lookup"
  if !seed then
    -- Later malformed evidence must stay outside the retained SQL cut.
    let raw ← tx s!"SELECT encode(name, 'hex') FROM hydra_realization_registration.bindings
      WHERE request_id = {firstRealization + 1}" true
    let some bytes := Hydra.Sql.decodeBlob raw | throw (IO.userError "invalid saved selection")
    discard <| tx s!"UPDATE hydra_realization_registration.bindings SET name = decode('ff','hex')
      WHERE request_id = {firstRealization + 1}" false
    let early ← visit guard ⟨3, #[0, 0, 0, 0], some #[0, 0, 0, firstRealization]⟩
    check (early.work.map (·.key) == #[first.key]) "late corruption affected an earlier page"
    rejectPage (visit guard ⟨3, #[0, 0, 0, 0], none⟩)
    discard <| tx s!"UPDATE hydra_realization_registration.bindings SET name = decode('{Hydra.Sql.encodeBlob bytes}', 'hex')
      WHERE request_id = {firstRealization + 1}" false

private def registrationTurns (tx source : Hydra.Sql.Postgres.Transaction) (pin : LedgerLineage)
    (seed : Bool) : IO Unit := do
  let origin : RegistrationOrigin := ⟨"runs", "selections"⟩
  let binding (pair : RegistrationOrigin) (activation : String) (pinned : Bool) : RegistrationBinding :=
    ⟨⟨pair, some activation⟩, pinned, pure ⟨pair, some activation⟩, pure ⟨pair, some activation⟩⟩
  let guard := binding origin "route" true
  let s : PostgresRegistration.Cursor.Scope :=
    ⟨pin, "pool", limits, #["side", "project", "empty"], guard, .ordinary, none, none⟩
  let read := fun sql => source sql true
  let observe := PostgresRegistration.Cursor.observe tx
  let page := fun writer => PostgresRegistration.Cursor.page writer s read 1
  let persisted := fun p => (toJson (p : PagePosition)).compress
  let expected := persisted ⟨0, #[0, 1, 2, firstRealization],
    some #[0, 3, 2, firstRealization + 1]⟩
  let held : HeldRound.Postgres.Cursor.Scope :=
    ⟨.realization firstRealization lastRealization #[19], pin, "pool", limits, .ordinary⟩
  if seed then
    HeldRound.Postgres.Cursor.provision tx pin "pool" limits #[held.role]
    rejectPage (observe s)
    PostgresRegistration.Cursor.provision tx s
  rejectPage (PostgresRegistration.Cursor.provision tx s)
  for crossed in [{s with scopes := #["side", "other", "empty"]}, {s with pool := "other"},
      {s with limits := #[⟨"cpu", 3⟩]}, {s with binding := binding origin "foreign" true},
      {s with binding := binding origin "route" false},
      {s with binding := binding {origin with evaluation := "different"} "route" true},
      {s with binding := binding {origin with realization := "other"} "route" true}] do
    rejectPage (observe crossed)
    let stored := PostgresRegistration.Cursor.envelope crossed expected
    rejectPage (IO.ofExcept (PostgresRegistration.Cursor.unpack s stored))
  let hold ← HeldRound.Postgres.Cursor.observe tx held
  check hold.after.isNone "registration marker crossed into held stream"
  rejectPage (hold.advance expected)
  let original ← observe s
  let position : ResourceReservedPostgres.HeldPage.Position := ⟨⟨firstRealization, 0⟩, 73⟩
  rejectPage (original.advance (HeldRound.Postgres.Cursor.token held position firstRealization))
  for invalid in [⟨4, #[0, 1, 2, firstRealization], some #[0, 3, 2, firstRealization]⟩,
      ⟨0, #[0], some #[0]⟩, ⟨0, #[0, 0, 0, 0], none⟩,
      ⟨0, #[0, 1, 2, 1], some #[0, 3, 2, 2]⟩,
      ⟨0, #[0, 1, 2, firstRealization + 1], some #[0, 3, 2, firstRealization]⟩,
      ⟨0, #[0, 0, 0, 0], some #[0, firstRealization, 0, 0]⟩] do
    rejectPage (original.advance (persisted invalid))
  let next := fun (turn : RegistrationPage) =>
    persisted (turn.position.advance ((turn.work.back?.map (·.key.request)).getD 0))
  if seed then
    let empty ← page tx
    check (empty.work.isEmpty && empty.cursor.after.isNone) "expected empty initial source"
    let race := empty.cursor.advance (next empty)
    let left ← IO.asTask (prio := .dedicated) race
    let right ← IO.asTask (prio := .dedicated) race
    let wins := [(← IO.wait left).toOption, (← IO.wait right).toOption]
    check (wins.contains (some true) && wins.contains (some false)) "registration CAS race"
    for _ in [:3] do
      let turn ← page tx
      check (← turn.cursor.advance (next turn)) "failed to advance source"
    let atA ← page tx
    check (atA.cursor.after == some expected) "unexpected first rotation"
    for _ in [:7] do
      let turn ← page tx
      check (← turn.cursor.advance (next turn)) "failed rotation"
    let lost : Hydra.Sql.Postgres.Transaction := fun sql ro => do
      let result ← tx sql ro
      if !ro then throw (IO.userError "lost registration CAS reply")
      return result
    let finalTurn ← page lost
    rejectPage (finalTurn.cursor.advance (next finalTurn))
    check (!(← atA.cursor.advance (next atA))) "stale cursor won after ABA"
  let reordered ← observe {s with scopes := s.scopes.reverse, limits := limits.reverse}
  check (reordered.after == some expected) "changed saved registration marker"
  let sameWidth := {s with scopes := #["project", "side", "elsewhere"]}
  rejectPage (observe sameWidth)
  let query ← IO.ofExcept (PostgresCursor.statement s.cursor)
  let (revision, marker) ← IO.ofExcept (PostgresCursor.snapshot s.cursor (← tx query true))
  check (revision == 12 && marker == some (PostgresRegistration.Cursor.envelope s expected))
    "lost wrapped marker or registration revision"
  if !seed then
    let empty ← page tx
    check (← empty.cursor.advance (next empty)) "empty turn did not rotate"
    let suffix ← page tx
    check (suffix.work.map (·.key.request) == #[3]) "failed to resume evaluation suffix"
    let changed := {s with binding := {guard with observe := pure ⟨origin, none⟩}}
    rejectPage ((← observe changed).advance (next suffix))
    let foreignMarker := PostgresRegistration.Cursor.envelope sameWidth expected
    discard <| tx s!"UPDATE {pin.domain}.registration_cursor
      SET marker = decode('{Hydra.Sql.encodeBlob foreignMarker.toUTF8}', 'hex')" false
    rejectPage (observe s)
    rejectPage (suffix.cursor.advance (next suffix))
    discard <| tx s!"DELETE FROM {pin.domain}.registration_cursor" false
    rejectPage (suffix.cursor.advance (next suffix))
    rejectPage (page tx)
    rejectPage (PostgresRegistration.Cursor.provision tx s)

-- The alternate registry database also hosts this test's separate named
-- ledger. Its unrelated selection reproduces the same grant offer.
open PostgresAdmission.Enrollment in
private def admissionTurn (ledger source : Hydra.Sql.Postgres.Transaction) (seed : Bool) (first : Call) : IO Unit := do
  let store ← ResourceReservedPostgres.openWith ledger "paged" limits
  let some pin := store.authority.lineage | throw (IO.userError "missing named ledger")
  let origin : RegistrationOrigin := ⟨"original-runs", "original-intents"⟩
  let guard : RegistrationBinding :=
    ⟨⟨origin, some "route"⟩, true, pure ⟨origin, some "route"⟩, pure ⟨origin, some "route"⟩⟩
  let s : PostgresRegistration.Cursor.Scope := ⟨pin, "paged", limits, #[], guard, .ordinary, none, none⟩
  let intent : RealizationHandoff.SelectedIntent :=
    ⟨⟨⟨1, 0⟩, ["build"], "out"⟩, 0, (enrollment 1 true).compress.toUTF8⟩
  let original : PostgresAdmission.Expected := ⟨.realization intent, "build", "worker"⟩
  let other : PostgresAdmission.Expected :=
    ⟨.realization {intent with origin.name := ["foreign"]}, "build", "worker"⟩
  let foreignRead := fun sql => ledger sql true
  let plan := fun (snapshot : Hydra.Scheduler.Snapshot) => pure snapshot.plan
  let attempt := fun writer read => PostgresAdmission.Enrollment.runOnce writer s read 1
    "named-pass" plan (fun _ => pure ())
  let raw := fun sql => source sql true
  let run := fun writer read => do
    let .stopped ← attempt writer read | throw (IO.userError "interrupted registration pass")
  if seed then
    PostgresRegistration.Cursor.provision ledger s
    rejectPage (attempt ledger raw)
    PostgresAdmission.provision ledger s
    let stale ← PostgresGrantProposalJournal.recoverWith (PostgresAdmission.ledger ledger s)
      (PostgresAdmission.journalName s)
    rejectPage (attempt ledger raw)
    PostgresAdmission.Enrollment.provision ledger s
    rejectPage stale.pending
    check (← recover ledger s first).isNone "unexpected retained enrollment"
    rejectPage (retain ledger s foreignRead first original)
    rejectPage (retain ledger s raw first {original with worker := "changed"})
    check (← recover ledger s first).isNone "wrong registration was retained"
    let lost : Hydra.Sql.Postgres.Transaction := fun sql ro => do
      let reply ← ledger sql ro
      if sql.contains ".proposal_enrollment (scope," then
        throw (IO.userError "lost enrollment reply")
      return reply
    rejectPage (retain lost s raw first original)
  check (decide ((← recover ledger s first) = some original)) "lost original enrollment"
  retain ledger s raw first original
  for broken in ["", "ff", Hydra.Sql.encodeBlob "{}".toUTF8] do
    let damaged : Hydra.Sql.Postgres.Transaction := fun sql ro => do
      let answer ← ledger sql ro
      if sql.contains "SELECT encode(evidence,'hex')" then return broken
      return answer
    rejectPage (recover damaged s first)
  check (← (PostgresAdmission.port ledger s foreignRead 1 (fun _ => some other)).check first)
    "alternative source did not reproduce original grant"
  rejectPage (retain ledger s foreignRead first other)
  rejectPage (recover ledger s {first with request.claimant := 2})
  rejectPage (recover ledger s {first with request.descriptor := "changed"})
  rejectPage (PostgresAdmission.runOnce ledger s foreignRead 1 (fun _ => some other)
    "named-pass" plan (fun _ => pure ()))
  let journal ← PostgresGrantProposalJournal.recoverWith (PostgresAdmission.Enrollment.ledger ledger s)
    (PostgresAdmission.journalName s)
  let producerAttempt : Hydra.Evaluator.Journal.Attempt := ⟨1, 0⟩
  let work ← IO.ofExcept (RemoteEvaluationWork.Descriptor.create producerAttempt "local" "jobs"
    "config".toUTF8 ⟨tokenBytes⟩)
  let descriptor ← IO.ofExcept (Binding.encode ⟨work.encode, #[⟨"cpu", 1⟩]⟩)
  let evaluation : Call := ⟨⟨1, 0⟩, 3, ⟨4, none, descriptor⟩⟩
  let entry := PostgresEnrollment.Entry.evaluation "project".toUTF8 "original revision".toUTF8
    (producer "local") producerAttempt
  let evalItem : PostgresAdmission.Expected := ⟨entry, "eval", "eval"⟩
  check (decide ((PostgresAdmission.Enrollment.decode s evaluation
    (PostgresAdmission.Enrollment.encode s evaluation evalItem)).toOption = some evalItem))
    "evaluation evidence codec changed the original run"
  let serves := fun (scope : PostgresRegistration.Cursor.Scope) =>
    (PostgresAdmission.port ledger scope raw 1 (fun _ => some ⟨entry, "eval", "eval"⟩)).check evaluation
  check (!(← serves s) && (← serves {s with scopes := #["project"]})) "resumed a jobset outside the roster"
  let receipt := store.authority.lookupGrantReceipt first.key first.operation first.request
  let pending := do
    check (decide ((← journal.pending) = #[first])) "missing independent pending proposal"
  let resumed := do
    let page ← PostgresRegistration.Cursor.page ledger s raw 1
    check (page.work.map (·.key.request) == #[firstRealization + 1]) "lost next fresh registration"
  if seed then
    let crossed ← IO.mkRef false
    let grants ← IO.mkRef 0
    let interrupt : Hydra.Sql.Postgres.Transaction := fun sql ro => do
      if sql.contains "DO $grant$" then grants.modify (· + 1)
      let result ← ledger sql ro
      if sql.contains "DO $$ DECLARE applied boolean; BEGIN" then
        crossed.set true
      return result
    let checked ← IO.mkRef false
    run interrupt fun sql => do
      unless ← crossed.get do return ← raw sql
      let result ← ledger sql true
      if sql.contains s!"WHERE request_id = {first.key.request};" && !result.isEmpty then
        checked.set true
      return result
    check (← checked.get) "missing post-reservation selection lookup"
    check ((← crossed.get) && (← grants.get) == 0 && (← receipt).isNone)
      "replaced registration reached the named grant"
    pending
    resumed
    return
  pending
  resumed
  run ledger foreignRead
  check (← receipt).isNone "replaced original enrollment after restart"
  pending
  -- Replace the ledger authorization after both checks but just before
  -- sending the grant. The statement itself must refuse the replacement.
  let changed ← IO.mkRef false
  let replace : Hydra.Sql.Postgres.Transaction := fun sql ro => do
    unless sql.contains "DO $grant$" do return ← ledger sql ro
    let saved ← ledger s!"SELECT encode(binding,'hex') FROM {pin.domain}.registration_cursor" true
    let some bytes := Hydra.Sql.decodeBlob saved | throw (IO.userError "missing original binding")
    discard <| ledger s!"UPDATE {pin.domain}.registration_cursor SET binding = decode('ff','hex')" false
    changed.set true
    try ledger sql ro
    finally
      discard <| ledger s!"UPDATE {pin.domain}.registration_cursor
        SET binding = decode('{Hydra.Sql.encodeBlob bytes}', 'hex')" false
  run replace raw
  check ((← changed.get) && (← receipt).isNone) "unauthorized grant committed"
  pending
  -- Pause inside the grant transaction after it acquires the roster
  -- lock. Sequence state is visible to the competing session before commit.
  let signal := s!"{pin.domain}.grant_barrier"
  discard <| ledger s!"CREATE SEQUENCE {signal}" false
  let rendezvous := s!"DO $barrier$ BEGIN
      PERFORM nextval('{signal}');
      FOR i IN 1..500 LOOP
        EXIT WHEN (SELECT last_value FROM {signal}) = 2;
        PERFORM pg_sleep(0.02);
      END LOOP;
      IF (SELECT last_value FROM {signal}) <> 2 THEN RAISE EXCEPTION 'barrier timeout'; END IF;
    END $barrier$; DO $grant$"
  let lost : Hydra.Sql.Postgres.Transaction := fun sql ro => do
    unless sql.contains "DO $grant$" do return ← ledger sql ro
    discard <| ledger (sql.replace "DO $grant$" rendezvous) ro
    throw (IO.userError "lost grant reply")
  let actor ← IO.asTask (prio := .dedicated) (run lost raw)
  let mut ready := false
  for _ in [:200] do
    if (← ledger s!"SELECT is_called FROM {signal}" true) == "t" then
      ready := true
      break
    IO.sleep 20
  check ready "grant comparison did not reach barrier"
  let switched ← ledger s!"WITH available AS (
      SELECT id FROM {pin.domain}.registration_cursor FOR UPDATE SKIP LOCKED),
    changed AS (
      UPDATE {pin.domain}.registration_cursor c SET binding = decode('ff','hex')
      FROM available a WHERE a.id = c.id RETURNING c.id)
    SELECT count(*) FROM changed" false
  discard <| ledger s!"SELECT nextval('{signal}')" false
  IO.ofExcept (← IO.wait actor)
  check (switched == "0") "submission did not retain its registration scope lock"
  check ((← receipt) == some (.recorded (.granted 0))) "missing committed grant"
  pending
  run ledger raw
  check ((← journal.pending).isEmpty && (← store.capacity).map (·.held) == #[1, 1])
    "retry failed to settle exactly one recorded grant"
  let evidence := s!"{pin.domain}.proposal_enrollment"
  for sql in [s!"UPDATE {evidence} SET evidence = decode('ff','hex')",
      s!"DELETE FROM {evidence}", s!"TRUNCATE {evidence}"] do
    rejectPage (ledger sql false)
  -- A pre-existing preparation from outside this scheduler cannot
  -- acquire fresh evidence from the current page.
  let second ← call false
  let next : PostgresAdmission.Expected :=
    ⟨.realization ⟨⟨⟨1, 0⟩, ["test"], "out"⟩, 1, (enrollment 2 false).compress.toUTF8⟩,
      "test", "worker"⟩
  check (← (PostgresAdmission.port ledger s raw 1 (fun _ => some next)).check second)
    "second grant did not match original source"
  discard <| journal.prepare second
  rejectPage (retain ledger s raw second next)
  check (← recover ledger s second).isNone "reseeded missing evidence for a prepared call"
  run ledger raw
  check ((← store.authority.lookupGrantReceipt second.key second.operation second.request).isNone &&
      decide ((← journal.pending) = #[second])) "issued an unenrolled pending call"
  discard <| ledger "UPDATE hydra_grant_proposals.scopes SET name = decode('ff','hex')" false
  rejectPage journal.pending
  rejectPage (attempt ledger raw)
  check ((← ledger "SELECT count(*) FROM hydra_grant_proposals.scopes" true) == "1")
    "silently created an unprepared caller scope"

-- The two source databases have different registrations at the same
-- key. Store the expected pair and ledger pin in the third database.
open PostgresAdmission.Identity in
private def fixedIdentity (config source alternate : Hydra.Sql.Postgres.Transaction)
    (seed : Bool) (served : String := "consumer") (quota := limits) : IO PostgresAdmission.Identity.Config := do
  let store ← ResourceReservedPostgres.openWith alternate "paired" quota
  let some pin := store.authority.lineage | throw (IO.userError "missing named authority")
  if seed then
    let roles ← freshOrigin
    discard <| config s!"CREATE TABLE public.fixture_pins(value text NOT NULL);
      INSERT INTO public.fixture_pins VALUES ('{pin.identity}:{roles.evaluation}:{roles.realization}')" false
  let [id, evaluation, realization] ← (·.splitOn ":") <$> config "SELECT value FROM public.fixture_pins" true
    | throw (IO.userError "missing fixture pins")
  check (pin.identity == id) "changed independent ledger"
  let c : Config := ⟨pin, ⟨evaluation, realization⟩, "paired", quota, #[served], none, none⟩
  if seed then
    for tx in [source, alternate] do
      discard <| PostgresJobsetRunRegistry.openWith tx
      discard <| PostgresRealizationRegistration.openWith tx firstRealization lastRealization
    -- An empty inventory alone cannot authorize a used allocator.
    let change := "UPDATE hydra_realization_registration.allocator SET next_request = first_request"
    discard <| source (change ++ " + 1") false
    rejectPage (provisionSource source c)
    discard <| source change false
    rejectPage (provisionSource source {c with origin.realization := evaluation})
    rejectPage (provisionLedger source alternate c)
    provisionSource source c
    let other := {c with origin := ← freshOrigin}
    provisionSource alternate other
    rejectPage (provisionLedger alternate alternate c)
    provisionLedger source alternate c
    rejectPage ((scope alternate alternate other).binding.verify)
    rejectPage (provisionLedger alternate alternate other)
    rejectPage (provisionEnrollment source alternate c)
    provisionCaller source alternate c
    provisionEnrollment source alternate c
    rejectPage (provisionEnrollment source alternate c)
    let reader := PostgresRegistration.reader (read source c)
    check ((← reader.lastRequest).isNone && (← reader.latestInvocation "project".toUTF8).isNone)
      "fresh bound source not empty"
  return c

open PostgresAdmission.Identity in
private def fixedTurn (source ledger : Hydra.Sql.Postgres.Transaction) (seed : Bool)
    (c : Config) (first : Call) : IO Unit := do
  let expected : PostgresAdmission.Expected :=
    ⟨.realization ⟨⟨⟨1, 0⟩, ["foreign"], "out"⟩, 0, (enrollment 1 true).compress.toUTF8⟩, "build", "worker"⟩
  let attempt := fun tx writer => runOnce tx writer c 1 "fixed" (fun frame => pure frame.plan) (fun _ => pure ())
  let s := scope source ledger c
  s.binding.verify
  check (s.binding.expected.activation.isNone && !s.binding.pinned) "invented a worker activation"
  for wrong in [{c with origin := ⟨c.origin.realization, c.origin.evaluation⟩},
      {c with origin.evaluation := ""}, {c with origin.realization := c.origin.evaluation},
      {c with pin.identity := c.origin.evaluation.take 32 |>.toString}] do
    rejectPage ((scope source ledger wrong).binding.verify)
    rejectPage (read source wrong "SELECT 'unexpected'")
  rejectPage ((scope source ledger {c with scopes := #["other"]}).binding.verify)
  rejectPage (attempt ledger ledger)
  rejectPage (attempt source source)
  rejectPage (PostgresAdmission.Enrollment.runOnce ledger s (source · true) 1 "unchecked"
    (fun frame => pure frame.plan) (fun _ => pure ()))
  let active := PostgresRegistration.reader (read source c)
  check ((← active.latestInvocation "project".toUTF8) == some 1) "lost bound invocation"
  check ((← active.evaluationPage "project".toUTF8 0 1 1).size == 1) "lost bound run"
  let crossed := PostgresRegistration.reader (read ledger c)
  rejectPage crossed.lastRequest
  rejectPage (crossed.latestInvocation "missing".toUTF8)
  rejectPage (crossed.evaluationPage "missing".toUTF8 0 1 1)
  rejectPage (crossed.realizationPage firstRealization firstRealization 1)
  let store ← ResourceReservedPostgres.openWith ledger "paired" limits
  let receipt := store.authority.lookupGrantReceipt first.key first.operation first.request
  if seed then
    retain source ledger c first expected
    check (← receipt).isNone "enrollment granted work"
    let reserved ← IO.mkRef false
    let rejected ← IO.mkRef false
    let writer : Hydra.Sql.Postgres.Transaction := fun sql ro => do
      let reply ← ledger sql ro
      if sql.contains "DO $$ DECLARE applied boolean; BEGIN" then reserved.set true
      return reply
    let switched : Hydra.Sql.Postgres.Transaction := fun sql ro => do
      unless (← reserved.get) && sql.contains s!"WHERE request_id = {first.key.request};" do
        return ← source sql ro
      try ledger sql ro
      catch e =>
        if e.toString.contains "missing or changed registration source" then rejected.set true
        throw e
    let .stopped ← attempt switched writer | throw (IO.userError "unexpected interrupted admission")
    check ((← rejected.get) && (← receipt).isNone) "post-reservation read used a foreign source"
    return
  check (decide ((← recover source ledger c first) = some expected)) "changed enrollment on restart"
  check (← (port source ledger c 1).check first) "lost enrolled registration"
  let .stopped ← attempt source ledger | throw (IO.userError "fixed scheduler interrupted")
  check ((← receipt) == some (.recorded (.granted 0))) "missing bound grant"

namespace Delivery

open Hydra.Evaluator RemoteEvaluationWork Std.Async Std.Net
open PostgresAdmission.Identity

private def profile (dir : System.FilePath) : Profiles.Profile :=
  {key := "consumer", source := (dir / "release.nix").toString}

private def serve (seed : Bool) (sqlite directory evaluator : System.FilePath) (exe : String)
    (checkRoute : JournalAuthority.Id → Hydra.Evaluator.Grpc.Endpoint → IO Unit)
    (sourceDirectory : Option System.FilePath := none) : IO Unit := do
  IO.FS.createDirAll directory
  let db := directory / "evaluation.sqlite"
  let id ← if seed then JournalAuthority.SQLite.provision sqlite db else do
    IO.ofExcept (JournalAuthority.parse (← IO.FS.readFile (directory / "authority")))
  let config := directory / "evaluation.json"
  IO.FS.writeFile config (Json.mkObj [("journal", toJson db), ("sqlite", toJson sqlite),
    ("iets", toJson exe), ("profiles", toJson #[profile (sourceDirectory.getD directory)]), ("prelaunchAuthority", toJson id.val)]).compress
  let socket ← TCP.Socket.Server.mk
  let listener ← try
    socket.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    pure (← socket.getSockName).port
  finally
    socket.close
  let endpoint : Hydra.Evaluator.Grpc.Endpoint := ⟨"127.0.0.1", listener, 5000⟩
  let child ← IO.Process.spawn {cmd := evaluator.toString, args := #[config.toString, s!"127.0.0.1:{listener}"]}
  try
    for _ in [:100] do
      if (← child.tryWait).isSome then throw (IO.userError "evaluator exited before readiness")
      if (← Hydra.Evaluator.Grpc.readPageAtAuthority endpoint id ⟨101, 0⟩ 0 1).isOk then
        if seed then IO.FS.writeFile (directory / "authority") id.val
        return ← checkRoute id endpoint
      IO.sleep 40
    throw (IO.userError "protected evaluator listener was unavailable")
  finally
    if (← child.tryWait).isNone then child.kill
    discard child.wait

private def enrolledCall (source ledger : Hydra.Sql.Postgres.Transaction) (c : Config) (id : JournalAuthority.Id)
    (profile : Profiles.Profile) (exe : String) : IO Call := do
  let work ← IO.ofExcept (Descriptor.create ⟨2, 0⟩ id.val profile.key (profile.binding exe) ⟨tokenBytes⟩ true)
  let demand : Array ResourceReservation.Charge := #[⟨"cpu", 1⟩]
  let descriptor ← IO.ofExcept (Binding.encode ⟨work.encode, demand⟩)
  let offer : Call := ⟨⟨2, 0⟩, 3, ⟨4, none, descriptor⟩⟩
  let binding := (Json.mkObj [("placements", toJson #[Json.mkObj [
    ("worker", toJson "eval"), ("id", toJson "eval"), ("operation", toJson offer.operation),
    ("claimant", toJson offer.request.claimant), ("descriptor", toJson work.encode),
    ("demand", toJson #[Json.mkObj [("name", toJson "cpu"), ("units", toJson 1)]])]])]).compress.toUTF8
  let registry ← PostgresJobsetRunRegistry.openWith source
  let register := fun (name : String) => do
    let .accepted run ← registry.ensure "consumer".toUTF8 name.toUTF8 name.toUTF8 binding
      | throw (IO.userError "missing evaluator registration")
    return (⟨.evaluation "consumer".toUTF8 run.request run.binding run.attempt, "eval", "eval"⟩ :
      PostgresAdmission.Expected)
  let original ← register "original"
  let other ← register "crossed"
  let crossed := {offer with key.request := 3}
  check (PostgresEnrollment.matchesOffer (← other.entry.offers limits) "eval" "eval" crossed)
    "malformed headless placement did not reproduce the exact offer"
  rejectPage (retain source ledger c crossed other)
  let store ← ResourceReservedPostgres.openWith ledger c.pool c.limits
  let wrong ← IO.mkRef false
  let read := fun sql => do
    wrong.set true
    source sql true
  check (!(← PostgresEnrollment.check read (scope source ledger c).binding limits
    other.entry "eval" "eval" crossed) && !(← wrong.get)) "crossed attempt reached registry"
  retain source ledger c offer original
  let .stopped ← runOnce source ledger c 2 "evaluation" (fun frame => pure frame.plan) (fun _ => pure ())
    | throw (IO.userError "failed evaluator admission")
  check ((← store.authority.lookupGrantReceipt offer.key offer.operation offer.request) ==
    some (.recorded (.granted 0)) && (← store.authority.dispatch crossed.key).isNone)
    "unexpected evaluator grant"
  return offer

-- Use a separate registered generation so the ordinary successful evaluation
-- and its child replay stay covered. The protected journal supplies the join.
open NamedEvaluationConsumer.Postgres in
private def failurePolicy (source ledger : Hydra.Sql.Postgres.Transaction) (c : Config)
    (sqlite directory : System.FilePath) (exe : String) {id : JournalAuthority.Id}
    (endpoint : Protected Hydra.Evaluator.Grpc.Start.Error id) (accepted : Option FailureRule)
    (malformed := false) : IO Unit := do
  let p := { profile directory with bindingDescriptor := some ManagedIets.profileDescriptor }
  let inputs := p.binding exe
  let token ← IO.getRandomBytes 32
  let placement : EvaluationEnrollment.Placement := ⟨"eval", 3, 4, #[⟨"cpu", 1⟩]⟩
  let base := [
    ("producer", Json.mkObj [("profile", toJson p.key), ("authority", toJson id.val),
      ("journalSource", toJson (inputs.data.map UInt8.toNat)), ("operation", toJson (token.data.map UInt8.toNat))]),
    ("evaluationPlacement", toJson placement)]
  let binding := (Json.mkObj (base ++ if malformed then [("evaluationFailurePolicy", .null)]
    else accepted.toList.map FailureRule.field)).compress.toUTF8
  let registry ← PostgresJobsetRunRegistry.openWith source
  let scope := "consumer".toUTF8
  let label := (if malformed then "malformed policy" else
    match accepted with | none => "legacy failure" | some .oneShot => "one-shot failure" | some .abstain => "abstain").toUTF8
  let .accepted run ← registry.ensure scope label label binding
    | throw (IO.userError "missing failure registration")
  let entry := PostgresEnrollment.Entry.evaluation scope run.request run.binding run.attempt
  let #[choice] ← entry.offers c.limits | throw (IO.userError "missing exact failure placement")
  let offer : Call := ⟨⟨run.attempt.invocation, run.attempt.number⟩, choice.operation,
    ⟨choice.claimant, none, choice.descriptor⟩⟩
  let work ← IO.ofExcept (PostgresEnrollment.evaluationWork offer)
  check (work.profileBinding.toUTF8 == inputs && work.operation == token && work.authority == id.val)
    "crossed managed failure binding"
  retain source ledger c offer ⟨entry, choice.id, choice.worker⟩
  let store ← ResourceReservedPostgres.openWith ledger c.pool c.limits
  let receipt := store.authority.lookupGrantReceipt offer.key offer.operation offer.request
  for _ in [:4] do
    if (← receipt).isSome then break
    let .stopped ← runOnce source ledger c 8 "evaluation" (fun frame => pure frame.plan) (fun _ => pure ())
      | throw (IO.userError "failed admission for failure control")
  let some (.recorded (.granted 0)) ← receipt
    | throw (IO.userError s!"missing failure control grant for {offer.key.request}")
  let journal := (← SQLiteJournal.openProtected sqlite (directory / "evaluation.sqlite") id).store
  let .created ← journal.begin work.attempt work.source | throw (IO.userError "failure fixture did not begin")
  let outcome := IetsJournal.TerminalOutcome.commandFailed 2 "same diagnostic"
  let some bytes := IetsJournal.encodeJoined work.attempt work.source
      "hydra-iets-0123456789abcdef0123456789abcdef.service" (IetsJournal.encodeTerminal outcome)
    | throw (IO.userError "could not encode the fixture join")
  let .sealed ← journal.seal work.attempt ⟨0, bytes⟩ | throw (IO.userError "could not seal fixture failure")
  let route := { endpoint with start := fun _ _ _ => throw (IO.userError "sealed failure reached Start") }
  let capacity ← store.capacity
  let seen ← IO.mkRef (0 : Nat)
  let compare := fun (permit : Bool) (evidence : Seal) => do
    check (decide (evidence.call = offer) && evidence.assignment == 0 && evidence.descriptor == work &&
      evidence.terminal.reportCount == 0 && evidence.terminal.outcome == outcome && evidence.joined.isSome)
      "crossed one-shot failure evidence"
    seen.modify (· + 1)
    if permit then evidence.quiescent false else pure false
  let visit := fun tx mode permit => do
    let store ← ResourceReservedPostgres.reopen ledger c.pool c.limits c.pin.identity
    visitWithPolicy tx ledger c #[.bound route] IetsInventoryProfile.executionDecoder
      (compare permit) store ⟨offer, 0⟩ mode
  let assertPending := fun (message : String) => do
    check ((← store.authority.authority offer.key) == .pending (some 0) &&
      (← store.authority.held).contains (offer.key, 0) && (← store.capacity) == capacity) message
  let mode : PolicyMode := if accepted.isSome || malformed then .retained else .legacy
  rejectPage (visit ledger mode false)
  if malformed then
    rejectPage (visit source .legacy true)
    rejectPage (visit source .retained true)
  else
    rejectPage (visit source (if accepted.isSome then .legacy else .retained) true)
  check ((← seen.get) == 0) "incorrect policy source or mode reached the failure observation"
  assertPending "a refused policy read changed the pending assignment"
  if !malformed then
    visit source mode false
    check ((← seen.get) == 1) "the valid policy read did not reach the exact failure observation"
    assertPending "unconfirmed quiescence changed the pending decision or released the charge"
    if accepted == some .abstain then
      let other := (Json.mkObj (base ++ [FailureRule.field .oneShot])).compress.toUTF8
      let .replayed replay ← registry.ensure scope label label other
        | throw (IO.userError "changed candidate did not recover the original policy")
      check (replay.attempt == work.attempt && replay.binding == binding) "retry changed accepted policy"
      let rewrite := fun (body : ByteArray) => do
        discard <| source s!"UPDATE hydra_jobset_run_registry.runs
          SET binding = decode('{Hydra.Sql.encodeBlob body}', 'hex') WHERE invocation = {offer.key.request}" false
      rewrite other
      try
        rejectPage (visit source .retained true)
        check ((← seen.get) == 1) "changed policy bytes reached the evaluator"
        assertPending "changed policy bytes replaced the original decision"
      finally rewrite binding
    visit source mode true
    visit source mode true
    check ((← seen.get) == 3) "the restarted visitor did not read the exact seal twice"
    if accepted != some .abstain then
      check ((← store.authority.authority offer.key) == .terminal 0 .failed &&
          !(← store.authority.held).contains (offer.key, 0))
        "one-shot policy did not settle the exact failure once"
      return
  assertPending "the declined or invalid policy changed the pending decision or released the charge"
  -- End the fixture's own outstanding generations before the unrelated queue checks.
  let .committed ← store.authority.resolve offer.key offer.request.claimant 0 .cancelled
    | throw (IO.userError "could not cancel the fixture-only policy case")
  check (← store.authority.release offer.key 0) "could not release the cancelled fixture case"

private def rule (id : JournalAuthority.Id) : NamedEvaluationMaterialization.Rule :=
  { authority := id.val, profile := "consumer", name := ["early"], output := "out"
    originStore := "local", placements := #[{
      id := "early", worker := "builder", operation := 81, claimant := 19, profile := "ci",
      targetStore := "local", demand := #[⟨"cpu", 1⟩] }] }

open NamedEvaluationMaterialization.Postgres.Early in
private def publish (source ledger : Hydra.Sql.Postgres.Transaction) (c : Config) (id : JournalAuthority.Id)
    (endpoint : Protected Hydra.Evaluator.Grpc.Start.Error id)
    (grant : NamedEvaluationMaterialization.Checkpoint.Grant) : IO (RealizationHandoff.SelectedIntent × Call) := do
  let r := rule id
  let render := NamedPlacement.encodeOffer c.limits
  let serve := fun tx writer => deliver tx writer c r render grant endpoint
  let work ← IO.ofExcept grant.work
  let verifyOpen := do
    let .ok page ← Remote.pollFresh (IetsJournal.reader endpoint.reader.reader)
      work.attempt work.source 0 none 1 | throw (IO.userError "failed protected report read")
    check (page.terminal.isNone && page.reports.size == 1) "expected a report before seal"
    return page
  for _ in [:100] do
    if (← verifyOpen.toBaseIO).isOk then break
    IO.sleep 20
  let page ← verifyOpen
  let #[row] := page.reports | throw (IO.userError "missing first report")
  check (!(classify grant r render {page with source := "different".toUTF8}).isOk &&
    !(classify grant r render {page with reports := #[{row with ordinal := 1}]}).isOk)
    "crossed source or ordinal classified"
  rejectPage (deliver source ledger c {r with output := "changed"} render grant endpoint)
  rejectPage (deliver source ledger c r render {grant with call.operation := 99} endpoint)
  rejectPage (deliver source ledger c r render {grant with assignment := 1} endpoint)
  let before ← cursor source ledger c r grant
  check (before.next == 0 && before.terminal.isNone) "unexpected prior progress"
  let switch : Hydra.Sql.Postgres.Transaction := fun sql ro =>
    if sql.contains "register_intent(" then ledger sql ro else source sql ro
  rejectPage (serve switch ledger)
  let childKey : Key := ⟨firstRealization + 2, 0⟩
  let find := fun (tx : Hydra.Sql.Postgres.Transaction) => PostgresRealizationRegistration.byKeyUsing (tx · true) childKey
  check ((← find ledger).isNone && (← find source).isNone) "crossed writer registered a child"
  let drop := fun (tx : Hydra.Sql.Postgres.Transaction) (matchText : String) sql ro => do
    let answer ← tx sql ro
    if sql.contains matchText then throw (IO.userError "lost database acknowledgement")
    return answer
  rejectPage (serve (drop source "register_intent(") ledger)
  let some original ← find source | throw (IO.userError "child did not commit before interruption")
  check (decide (original = (← IO.ofExcept (classify grant r render page))) &&
    original.ordinal == 0 && original.origin.attempt == work.attempt &&
    original.origin.name == ["early"] && original.origin.selection == "out" &&
    (← cursor source ledger c r grant).next == 0) "changed citation or advanced without receipt"
  let changed := {row with report := (row.report.1, row.report.2 ++ " ")}
  let changedPage := {page with reports := #[changed]}
  let altered ← IO.ofExcept (classify grant r render changedPage)
  check (decide (altered ≠ original)) "lost the original report bytes"
  let .conflict ← PostgresRealizationRegistration.ensureUsing source altered
    | throw (IO.userError "different first row replaced committed child")
  rejectPage (serve source (drop ledger "DO $append$"))
  let after ← cursor source ledger c r grant
  check (after.next == 1 && after.terminal.isNone) "lost committed first report"
  check (← retained source ledger c r grant changedPage).isNone "readback accepted another first row"
  let (item, call) ← serve source ledger
  check (decide (item = original) && call.key == childKey && call.operation == 81 &&
    call.request.claimant == 19) "replay changed child enrollment"
  let store ← ResourceReservedPostgres.openWith ledger c.pool c.limits
  let receipt := store.authority.lookupGrantReceipt childKey call.operation call.request
  for _ in [:8] do
    let .stopped ← runOnce source ledger c 8 "early" (fun frame => pure frame.plan) (fun _ => pure ())
      | throw (IO.userError "interrupted child admission")
    if (← receipt).isSome then break
  check ((← receipt) == some (.recorded (.granted 0)) &&
    (← store.authority.held).contains (grant.call.key, 0)) "missing concurrent parent and child grant"
  discard <| verifyOpen
  return (item, call)

private structure Tools where
  nix : String
  nixStore : String
  runner : String
  system : String
  scheduler : Option String
  replay : Option (String × String)
  delayed : Option Hydra.Sql.Postgres.Transaction

private def policy (tools : Tools) : NamedRealizationConsumer.Postgres.Execution.Policy where
  prepare h := do
    let scope : Hydra.Agent.LaunchScope.Scope :=
      ⟨"ci", ⟨tools.nixStore, "local"⟩, ⟨tools.nixStore, "local"⟩, "/nix/store", #[tools.system]⟩
    let ⟨_, launch⟩ ← IO.ofExcept (Hydra.Agent.LaunchScope.resolve scope h.dispatch.descriptor)
    discard <| launch.prepare tools.nix
  accepts h bytes := (Hydra.Agent.NativeResult.read h bytes).isSome

-- Read the independent authorities before teardown. This is diagnostic
-- only. Even a retained claim cannot turn an unsuccessful command into
-- a successful scheduler pass.
open NamedRealizationConsumer.Postgres.Execution in
private def inspectDispatch (j : Job) (rpc : WorkerDispatch.ScopedTransport)
    (h : Hydra.Agent.Control.DispatchHandle) : IO Unit := do
  let report := fun (label : String) (read : IO String) => do
    match ← read.toBaseIO with
    | .ok detail => IO.eprintln s!"{label} {detail}"
    | .error e => IO.eprintln s!"{label} unavailable ({e})"
  report "named origin" do
    let v ← original j
    return s!"{repr v.entry}, charged {repr v.charged}"
  report "managed slot" do
    let dst ← IO.ofExcept (NamedRealizationConsumer.Postgres.project j.target j.call)
    let input ← j.openInput dst
    return s!"{repr (← input.authority)}, held {← input.held 0}"
  report "managed permission" do
    return reprStr (← j.pool.journal.read h.key h.dispatch)
  report "worker phase" do
    let .ok (.observation (some snap)) ← rpc.send j.target.token h .observe
      | return "unavailable"
    return reprStr snap.phase

-- Every turn here is a fresh installed process. Refuse only the named
-- release. All observations use the original protected histories.
open NamedRealizationConsumer.Postgres.Execution in
private def replayChild (j : Job) (valid : Policy) (runner config : String)
    (handle : Hydra.Agent.Control.DispatchHandle) (first : Hydra.Agent.Recovery.ExecutionIdentity)
    (stop : IO Unit) : IO Closed := do
  let scope : HeldRound.Postgres.Cursor.Scope :=
    ⟨NamedRealizationConsumer.Postgres.Round.role j.target, j.config.pin, j.config.pool, j.config.limits, .ordinary⟩
  let cursor := do
    let sql ← IO.ofExcept (HeldRound.Postgres.Cursor.statement scope)
    IO.ofExcept (HeldRound.Postgres.Cursor.snapshot scope (← j.writer sql true))
  let key := j.call.key
  let marker := HeldRound.Postgres.Cursor.token scope ⟨key, j.call.operation⟩ key.request
  let other := HeldRound.Postgres.Cursor.token scope ⟨⟨firstRealization, 0⟩, 73⟩
  let saved ← IO.mkRef (2, some marker)
  let once := fun expected => do
    let before ← saved.get
    check ((← cursor) == before) "scheduler did not retain the previous marker"
    let answer ← IO.Process.output {cmd := runner, args := #["execute-realizations", config, "--once"]}
    let next := (before.1 + 1, some expected)
    check ((← cursor) == next) s!"wrong replay cursor ({answer.stderr})"
    saved.set next
    return answer
  let unrelated := fun high => do
    let answer ← once (other high)
    check (answer.exitCode != 0 && answer.stderr.contains
      s!"held realization {firstRealization}:0:73: named realization requires an exact launch descriptor")
      s!"lost unrelated refusal ({answer.stderr})"
  let charged := fun entry => do
    let v ← original j
    check (v.entry == entry && v.charged == some true) "unexpected named grant before release"
  let fence := "fixture denied named child release"
  discard <| j.writer s!"
    CREATE FUNCTION hydra_resource_reserved.block_release() RETURNS trigger LANGUAGE plpgsql AS $f$
    BEGIN RAISE EXCEPTION '{fence}'; END $f$;
    CREATE TRIGGER block_release BEFORE UPDATE OF held ON hydra_resource_reserved.slot_grants
      FOR EACH ROW WHEN (OLD.request_id = {key.request} AND OLD.generation = {key.generation}
        AND OLD.operation = {j.call.operation} AND OLD.held AND NOT NEW.held)
      EXECUTE FUNCTION hydra_resource_reserved.block_release()" false
  let mut blocked := false
  for _ in [:60] do
    charged (.pending (some 0))
    unrelated key.request
    let answer ← once marker
    if answer.exitCode != 0 then
      check (answer.stderr.contains fence) s!"unexpected child refusal ({answer.stderr})"
      blocked := true
      break
    check (answer.stderr.contains "awaiting result" || answer.stderr.contains "pending settlement" ||
      answer.stderr.contains "worker retirement pending") "missing pending child status"
    IO.eprintln answer.stderr
    IO.sleep 200
  check blocked "scheduler never reached the named release"
  charged (.terminal 0 .succeeded)
  let result ← closed j valid
  check (decide (result.handle = handle ∧ result.quiet.identity = first)) "different drained occurrence"
  stop
  discard <| j.writer "DROP TRIGGER block_release ON hydra_resource_reserved.slot_grants;
    DROP FUNCTION hydra_resource_reserved.block_release()" false
  unrelated key.request
  charged (.terminal 0 .succeeded)
  let released ← once marker
  check (released.exitCode == 0) s!"offline source recovery failed ({released.stderr})"
  let settled := do
    let view ← original j
    check (view.entry == .terminal 0 .succeeded && view.charged == some false)
      "missing successful named release"
  settled
  -- The previous upper bound included this child. Only the unrelated
  -- grant remains when the next invocation wraps.
  unrelated firstRealization
  settled
  let replay ← closed j valid
  check (replay.receipt == result.receipt && decide (replay.quiet = result.quiet))
    "worker evidence changed after offline replay"
  return replay

-- Count actual INSERT attempts, including retries that would lose to
-- ON CONFLICT. Keep the worker transaction open through the client
-- deadline. The sequences are visible outside that transaction.
open NamedRealizationConsumer.Postgres.Execution in
private def delayedClaim (tx : Hydra.Sql.Postgres.Transaction) (j : Job)
    (handle : Hydra.Agent.Control.DispatchHandle) (send : IO String) : IO String := do
  let k := handle.key
  let d := handle.dispatch
  discard <| tx s!"
    CREATE SEQUENCE public.claim_attempt;
    CREATE SEQUENCE public.allow_claim;
    CREATE FUNCTION public.await_client_exit() RETURNS trigger LANGUAGE plpgsql AS $f$
    DECLARE until_time timestamptz := clock_timestamp() + interval '60 seconds';
    BEGIN
      IF nextval('public.claim_attempt') <> 1 THEN RAISE EXCEPTION 'second launch attempt'; END IF;
      IF NOT EXISTS (SELECT FROM hydra_reserved_evidenced.recoverable_grants
        WHERE request_id = NEW.request_id AND generation = NEW.generation
          AND assignment = NEW.assignment AND operation = {d.operation} AND claimant = {d.claimant}
          AND descriptor = decode('{Hydra.Sql.encodeBlob d.descriptor.toUTF8}', 'hex'))
        THEN RAISE EXCEPTION 'crossed managed grant'; END IF;
      PERFORM pg_advisory_xact_lock(2177, 81);
      WHILE NOT (SELECT is_called FROM public.allow_claim) LOOP
        IF clock_timestamp() > until_time THEN RAISE EXCEPTION 'claim gate timeout'; END IF;
        PERFORM pg_sleep(0.05);
      END LOOP;
      RETURN NEW;
    END $f$;
    CREATE TRIGGER await_client_exit BEFORE INSERT ON hydra_reserved_evidenced.launches
      FOR EACH ROW WHEN (NEW.request_id = {k.request} AND NEW.generation = {k.generation}
        AND NEW.assignment = {d.assignment} AND NEW.state = 'claimed')
      EXECUTE FUNCTION public.await_client_exit()" false
  let progress ← try
    let result ← send
    -- Inspect committed state only. An Observe RPC here would wait on
    -- the same worker that is still processing Start.
    let origin ← original j
    let store := j.pool.pool.store
    check (origin.entry == .pending (some 0) && origin.charged == some true &&
      (← store.authority k) == .pending (some 0) && (← store.held).contains (k, 0) &&
      decide ((← store.dispatch k) = some d) &&
      decide ((← j.pool.journal.read k d) = .unrecorded)) "unknown Start changed committed grants"
    pure result
  finally
    discard <| tx "SELECT nextval('public.allow_claim')" false
  for _ in [:200] do
    if let .claimed ← j.pool.journal.read k d then return progress
    IO.sleep 50
  throw (IO.userError "original worker did not commit the delayed claim")

open NamedRealizationConsumer.Postgres.Execution in
private def executeChild (tools : Tools) (j : Job) (rpc : WorkerDispatch.ScopedTransport)
    (handle : Hydra.Agent.Control.DispatchHandle) (port : UInt16) (stop : IO Unit) : IO Unit := do
  let valid := policy tools
  let charged := do
    let view ← original j
    check (view.entry == .pending (some 0) && view.charged == some true)
      "source lost its charge before worker settlement"
  if tools.replay.isNone then
    rejectPage (settle j valid)
    rejectPage (visit j (policy {tools with system := "wrong-system"}) rpc)
  let .unrecorded ← j.pool.journal.read j.call.key handle.dispatch
    | throw (IO.userError "failed preparation still claimed a launch")
  let issued ← tools.scheduler.mapM fun command => do
    charged
    try
      let send := IO.Process.run {cmd := command, args := #[toString port]}
      let progress ← match tools.delayed with
        | none => send
        | some tx => delayedClaim tx j handle send
      if tools.replay.isSome then IO.eprintln progress
    catch error =>
      inspectDispatch j rpc handle
      throw error
    let some journal := j.pool.journal.managed | throw (IO.userError "missing managed journal")
    let some claim ← journal.read handle.key handle.dispatch
      | throw (IO.userError "scheduler did not obtain the exact launch")
    if tools.delayed.isSome then
      -- Before the first replacement process runs, observe the same
      -- worker after the permission handoff, not just its SQL insert.
      let .ok (.observation (some snapshot)) ← rpc.send j.target.token handle .observe
        | throw (IO.userError "missing late Start observation")
      check (snapshot.phase == .active) "delayed claim did not reach the worker action"
      IO.println "Original worker activated the delayed claim before scheduler replacement"
    -- A tiny build may already be retired. A duplicate Start must never
    -- consume a new permission in either phase.
    charged
    if tools.replay.isNone then
      let .ok (.start reply) ← rpc.send j.target.token handle .start
        | throw (IO.userError "missing repeated Start observation")
      check (decide (reply ≠ .started)) "scheduler child launched twice"
    return claim.identity
  let result ← if let some (runner, config) := tools.replay then do
    let some first := issued | throw (IO.userError "missing installed scheduler launch")
    let offline := do
      stop
      let .error (.unobserved _) ← rpc.send j.target.token handle .observe
        | throw (IO.userError "worker remained reachable")
    replayChild j valid runner config handle first offline
  else do
    let mut complete := false
    for _ in [:120] do
      charged
      if ← drive j valid rpc then
        complete := true
        break
      IO.sleep 200
    check complete "worker did not finish"
    charged
    closed j valid
  check (decide (result.handle = handle)) "changed worker handle"
  if let some first := issued then
    check (decide (result.quiet.identity = first)) "wrong occurrence at retirement"
    IO.println "Installed scheduler consumed the child permission and replay retained its occurrence"
  let some receipt := Hydra.Agent.NativeResult.read handle result.receipt
    | throw (IO.userError "wrong native receipt")
  check ((← IO.FS.readFile receipt.result.path) == "named-child-result")
    "wrong actual Nix output"
  check (Hydra.Agent.NativeResult.read {handle with dispatch.operation := 82} result.receipt).isNone
    "receipt accepted another operation"
  if let some tx := tools.delayed then
    check ((← tx "SELECT last_value FROM public.claim_attempt WHERE is_called" true) == "1")
      "replayed permission acquisition after late Start"
    IO.println "Only one matching claim insertion was attempted through retirement"
  if tools.replay.isSome then
    IO.println "Installed scheduler recovered the charged success and released it offline"
    return
  rejectPage (settle j {valid with accepts := fun _ _ => false})
  charged
  let lose := fun (needle : String) => do
    let cut ← IO.mkRef false
    let interrupt : Hydra.Sql.Postgres.Transaction := fun sql ro => do
      let answer ← j.writer sql ro
      if sql.contains needle then
        cut.set true
        throw (IO.userError "lost settlement response")
      return answer
    rejectPage (settle {j with writer := interrupt} valid)
    check (← cut.get) "settlement interrupted at wrong transaction"
  lose "SELECT hydra_resource_reserved.resolve_recoverable_request("
  let view ← original j
  check (view.entry == .terminal 0 .succeeded && view.charged == some true)
    "missing committed success before release"
  lose "WITH settled AS ("
  let offline : WorkerDispatch.ScopedTransport :=
    ⟨fun _ _ _ => pure (.error (.unobserved (IO.userError "offline")))⟩
  let some replay ← visit j valid offline | throw (IO.userError "lost historical child result")
  let final ← original j
  check (final.entry == .terminal 0 .succeeded && final.charged == some false &&
      result.receipt == replay.receipt && decide (result.quiet = replay.quiet))
    "changed outcome, occurrence or release on retry"
  IO.println "Named child realized, drained and settled after both lost source replies"

private structure Slot where
  tools : Option Tools
  target : NamedRealizationConsumer.Postgres.Target
  pool : Postgres.Evidence.ManagedPool
  config : System.FilePath
  worker : String

private def slot (source writer : Hydra.Sql.Postgres.Transaction) (c : Config) (seed : Bool)
    (directory : System.FilePath) (psql service worker disabled system : String) (tools : Option Tools) : IO Slot := do
  let (pool, _) ← Hydra.Agent.RecoveryPostgres.openEvidenceService ⟨psql, service, "child"⟩ "child" 1
  let some pin := pool.pool.store.lineage | throw (IO.userError "missing managed lineage")
  let config := directory / "worker.json"
  let boundary := directory / "boundary"
  let file := directory / "worker-scope"
  if seed then
    IO.FS.createDirAll directory
    let token := Hydra.Sql.encodeBlob (← IO.getRandomBytes 32)
    IO.FS.writeFile file s!"{pin.identity}:{token}"
    discard <| IO.Process.run {cmd := worker, args := #["--init-managed-nix", boundary.toString]}
    let account := Json.mkObj [("backend", toJson "postgres"), ("executable", toJson psql),
      ("postgres", Json.mkObj [("service", toJson "child"), ("serviceFile", toJson service)]),
      ("durableLaunches", toJson true), ("evidencedResults", toJson true),
      ("pool", toJson "child"), ("slots", toJson 1)]
    let managed := Json.mkObj [("directory", toJson boundary), ("systemdRun", toJson (tools.map (·.runner) |>.getD disabled))]
    let policy := Json.mkObj [("key", toJson "ci"), ("originStore", toJson "local"),
      ("targetStore", toJson "local"), ("storeDir", toJson "/nix/store"), ("systems", toJson #[system])]
    IO.FS.writeFile config (Json.mkObj [("ledger", account), ("managedNix", managed),
      ("nix", toJson (tools.map (·.nix) |>.getD disabled)), ("nixStore", toJson (tools.map (·.nixStore) |>.getD disabled)), ("launchScopes", toJson #[policy])]).compress
  let [history, token] := (← IO.FS.readFile file).splitOn ":" | throw (IO.userError "missing route")
  check (pin.identity == history) "changed destination ledger"
  let t : NamedRealizationConsumer.Postgres.Target := ⟨history, token, "builder", 19⟩
  let activate := NamedRealizationConsumer.Postgres.installWorker source writer c
  if seed then
    rejectPage (activate t pool)
    NamedRealizationConsumer.Postgres.installOrigin source writer c t
    rejectPage (NamedRealizationConsumer.Postgres.installOrigin source writer c t)
    rejectPage (activate {t with claimant := 20} pool)
    rejectPage pool.readActivation
    activate t pool
  rejectPage (activate t pool)
  check ((← pool.readActivation) == token) "missing original worker activation"
  return ⟨tools, t, pool, config, worker⟩

-- Withdraw the origin from this controller after a real pending
-- observation. Refuse Start even if the listener remains reachable.
open NamedRealizationConsumer.Postgres.Execution in
private def withdrawal (j : Job) (rpc : WorkerDispatch.ScopedTransport)
    (prepare : Hydra.Agent.Control.DispatchHandle → IO Unit) : IO Unit := do
  let withdrew ← IO.mkRef false
  let checked ← IO.mkRef false
  let sent ← IO.mkRef false
  let wire : WorkerDispatch.ScopedTransport := ⟨fun token h cmd => do
    if let .start := cmd then
      sent.set true
      return .error .launchRejected
    let answer ← rpc.send token h cmd
    if let .ok (.observation (some snapshot)) := answer then
      if snapshot.phase == .pending then withdrew.set true
    return answer⟩
  let writer : Hydra.Sql.Postgres.Transaction := fun sql ro => do
    if ← withdrew.get then
      checked.set true
      throw (IO.userError "named writer withdrawn")
    j.writer sql ro
  rejectPage (visit {j with writer} ⟨prepare, fun _ _ => false⟩ wire)
  check ((← withdrew.get) && (← checked.get) && !(← sent.get)) "Start escaped withdrawn origin"

private def heldVisits (source writer : Hydra.Sql.Postgres.Transaction) (c : Config) (slot : Slot)
    (call : Call) : IO (Option Hydra.Agent.Control.DispatchHandle) := do
  let t := slot.target
  let store := slot.pool.pool.store
  -- Recover the child from the held page alone, without giving the
  -- consumer its call or intent. Stop after acquiring the exact slot.
  let prepared ← IO.mkRef (none : Option Hydra.Agent.Control.DispatchHandle)
  let sent ← IO.mkRef false
  let round : NamedRealizationConsumer.Postgres.Round :=
    ⟨source, writer, c, t, slot.pool,
      ⟨fun h => do
        prepared.set (some h)
        throw (IO.userError "preparation unavailable"), fun _ _ => false⟩,
      ⟨fun _ _ _ => do
        sent.set true
        return .error .launchRejected⟩⟩
  rejectPage ({round with source := writer}.runOnce 1)
  rejectPage ({round with target.worker := "changed"}.runOnce 1)
  rejectPage (round.visit ⟨call, 1⟩)
  rejectPage (round.visit ⟨{call with request.claimant := 18}, 0⟩)
  check ((← store.held).isEmpty && (← prepared.get).isNone) "crossed wake reserved a slot"
  -- Another held registration has the same claimant and an unrelated
  -- descriptor. Its refusal must leave the next wake reachable.
  let observe := do (← round.openSource 1).observe
  let initial ← observe
  let lost ← IO.mkRef false
  let drop : Hydra.Sql.Postgres.Transaction := fun sql ro => do
    let answer ← writer sql ro
    if answer == "advanced" && sql.contains "held_cursor" then
      lost.set true
      throw (IO.userError "lost cursor reply")
    return answer
  rejectPage ({round with writer := drop}.runOnce 1)
  let some marker := (← observe).after | throw (IO.userError "lost durable predecessor")
  check ((← lost.get) && initial.after.isNone && !(← initial.advance marker) &&
    (← prepared.get).isNone && !(← sent.get)) "unrelated worker or stale advance accepted"
  -- A failure in the common post-visit check prevents this marker move.
  -- The slot comparison has committed and the next visit must recover it.
  let failed ← IO.mkRef false
  let interrupted : Hydra.Sql.Postgres.Transaction := fun sql ro => do
    if (← prepared.get).isSome then
      failed.set true
      throw (IO.userError "registration authority unavailable after prepare")
    source sql ro
  rejectPage ({round with source := interrupted}.runOnce 1)
  let some handle ← prepared.get | throw (IO.userError "did not reach the exact child")
  check ((← failed.get) && (← observe).after == some marker && !(← sent.get))
    "advanced without successful endpoint check"
  prepared.set none
  rejectPage (round.runOnce 1)
  check (decide ((← prepared.get) = some handle) && !(← sent.get) &&
    (← observe).after != some marker) "lost the original slot or marker"
  prepared.set none
  rejectPage (round.runOnce 1)
  check ((← prepared.get).isNone && (← observe).after == some marker)
    "empty suffix did not wrap to the first refusal"
  rejectPage (round.runOnce 1)
  check (decide ((← prepared.get) = some handle) && !(← sent.get))
    "changed the prepared slot on a subsequent sweep"
  return ← prepared.get

-- Script command replies against the real retained grant. No script
-- retires the slot, supplies quiescence or changes the source.
open NamedRealizationConsumer.Postgres.Execution in
private def retirementCuts (j : Job) : IO Unit := do
  let dst ← IO.ofExcept (NamedRealizationConsumer.Postgres.project j.target j.call)
  let i ← j.openInput dst
  let grant ← recover j dst i
  let ask := fun (client : WorkerDispatch.Client) => do
    afterRetire i (← client.retire grant)
  let settle := fun reply => WorkerDispatch.Client.mk fun _ cmd => pure (match cmd with
    | .bind => .ok (.binding .bound)
    | .revoke => .ok (.phase (some .stopping))
    | .confirmQuiescence => .ok (.phase (some .quiescent))
    | .settle => reply
    | _ => .error .launchRejected)
  let reject := fun client (message : String) => do
    let .error e ← (ask client).toBaseIO | throw (IO.userError "accepted unconfirmed retirement")
    check (e.toString.contains message) s!"wrong retirement failure ({e})"
  reject ⟨fun _ _ => pure (.error .scopeRejected)⟩ "Bind refused scope"
  reject ⟨fun _ _ => pure (.ok (.binding .unavailable))⟩ "refused retirement binding"
  reject (settle (.error (.unobserved (IO.userError "lost reply")))) "Settle unobserved"
  reject (settle (.ok (.settlement .unknown))) "retirement unconfirmed"
  reject (settle (.ok (.settlement (.settled true)))) "retained slot"
  rejectPage (afterRetire i (.ok (.unconfirmed (some .settled))))
  rejectPage (afterRetire i (.ok (.unconfirmed (some .quiescent))))
  let stopping : WorkerDispatch.Client := ⟨fun _ cmd => pure (match cmd with
    | .bind => .ok (.binding .bound)
    | .revoke | .confirmQuiescence => .ok (.phase (some .stopping))
    | _ => .error .launchRejected)⟩
  check (!(← ask stopping) && !(← ask (settle (.ok (.settlement .busy)))) &&
    (← i.held 0) && (← original j).charged == some true) "retirement failed to preserve charges"

private def bindSlot (source writer : Hydra.Sql.Postgres.Transaction) (c : Config) (slot : Slot)
    (child : RealizationHandoff.SelectedIntent × Call) : IO Unit := do
  let (intent, call) := child
  let original : PostgresAdmission.Expected := ⟨.realization intent, "early", "builder"⟩
  let t := slot.target
  let reserve := fun src => NamedRealizationConsumer.Postgres.reserve src writer c
  rejectPage (reserve writer t slot.pool call original)
  rejectPage (reserve source t slot.pool call {original with entry := .realization {intent with ordinal := 1}})
  rejectPage (reserve source t slot.pool {call with operation := 82} original)
  rejectPage (reserve source {t with token := String.ofList (List.replicate 64 'f')} slot.pool call original)
  rejectPage (reserve source {t with worker := "other"} slot.pool call original)
  let store := slot.pool.pool.store
  check ((← store.held).isEmpty) "invalid route reserved a slot"
  let observed ← if slot.tools.isNone then heldVisits source writer c slot call
    else do
      discard <| reserve source t slot.pool call original
      pure none
  let handle := (← reserve source t slot.pool call original).handle
  if slot.tools.isNone then check (decide (observed = some handle)) "held visit changed the child dispatch"
  let (inner, _) ← IO.ofExcept (Hydra.Agent.LaunchDescriptor.NamedCapacity.interpret call.request.descriptor)
  check (decide (handle.key = call.key ∧ handle.dispatch = ⟨81, 0, 0, inner⟩))
    "translated the wrong work or grant"
  let conflict := t.activation (scope source writer c)
  let dst ← IO.ofExcept (NamedRealizationConsumer.Postgres.project t call)
  rejectPage (conflict.retain slot.pool dst "other".toUTF8)
  let retained := NamedRealizationConsumer.Postgres.input (scope source writer c) call original
  rejectPage (conflict.retain slot.pool {dst with operation := 82} retained)
  for pass in [:2] do
    let socket ← TCP.Socket.Server.mk
    let port ← try
      socket.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
      pure (← socket.getSockName).port
    finally socket.close
    let rpc := WorkerDispatch.ScopedTransport.viaGrpc
      (WorkerDispatch.ScopedTransport.endpointCall ⟨"127.0.0.1", port, 2500⟩)
    let bindSlot := fun client =>
      NamedRealizationConsumer.Postgres.bindWorker source writer c t slot.pool client call original
    let server ← IO.Process.spawn {cmd := slot.worker, args := #[slot.config.toString, s!"127.0.0.1:{port}"]}
    let exited ← IO.mkRef false
    let stop := do
      if ← exited.get then return
      if (← server.tryWait).isNone then server.kill
      discard server.wait
      exited.set true
    try
      for _ in [:100] do
        if (← server.tryWait).isSome then throw (IO.userError "worker stopped")
        if let .ok _ ← rpc.send t.token handle .observe then break
        IO.sleep 40
      let .error .scopeRejected ← rpc.send "" handle .bind | throw (IO.userError "unscoped bind")
      let .error .scopeRejected ← rpc.send t.token {handle with dispatch.claimant := 19} .bind
        | throw (IO.userError "named claimant accepted by scalar pool")
      if pass == 0 then
        let lost ← IO.mkRef false
        rejectPage (bindSlot ⟨fun token h cmd => do
          let answer ← rpc.send token h cmd
          if let .ok (.binding .bound) := answer then
            lost.set true
            return .error (.unobserved (IO.userError "lost binding"))
          return answer⟩)
        check (← lost.get) "no worker binding to lose"
      else
        let snap ← bindSlot rpc
        check (snap.phase == .pending && snap.localReply.isNone) "unexpected execution"
      let origin ← ResourceReservedPostgres.openWith writer c.pool c.limits
      check (decide ((← store.dispatch handle.key) = some handle.dispatch) &&
        (← store.held).contains (call.key, 0) && (← origin.authority.held).contains (call.key, 0))
        "missing destination slot or original hold"
      let .unrecorded ← slot.pool.journal.read handle.key handle.dispatch
        | throw (IO.userError "unexpected launch claim")
      if pass == 1 then
        let job : NamedRealizationConsumer.Postgres.Execution.Job :=
          ⟨source, writer, c, t, slot.pool, call, original⟩
        if !slot.tools.any (·.replay.isSome) then
          withdrawal job rpc (fun h => do
            check (decide (h = handle)) "changed prepared work"
            if let some settings := slot.tools then (policy settings).prepare h)
        if let some settings := slot.tools then return ← executeChild settings job rpc handle port stop
        retirementCuts job
        -- A local failure is not an authorized destination decision. No
        -- Start, Complete or retirement should follow this observation.
        let sent ← IO.mkRef false
        let failed : WorkerDispatch.ScopedTransport := ⟨fun token h cmd => do
          unless token == t.token && decide (h = handle) do return .error .scopeRejected
          match cmd with
          | .bind => return .ok (.binding .bound)
          | .observe => return .ok (.observation (some ⟨.active, some (.error ())⟩))
          | _ =>
            sent.set true
            return .error .launchRejected⟩
        let localFailure : NamedRealizationConsumer.Postgres.Round :=
          ⟨source, writer, c, t, slot.pool, ⟨fun _ => pure (), fun _ _ => false⟩, failed⟩
        let .error cause ← (localFailure.visit ⟨call, 0⟩).toBaseIO
          | throw (IO.userError "accepted local failure")
        check (cause.toString.contains "worker reported local failure" && !(← sent.get) &&
          (← store.authority call.key) == .pending (some 0) &&
          (← origin.authority.authority call.key) == .pending (some 0) &&
          (← store.held).contains (call.key, 0) && (← origin.authority.held).contains (call.key, 0))
          "local failure changed a protected grant"
        -- Pending can still appear in the worker cache after cancellation.
        let stale ← IO.mkRef false
        rejectPage (bindSlot ⟨fun token h cmd => do
          if let .observe := cmd then
            let .ok .committed ← (store.resolve h.key 0 0 .cancelled).toBaseIO
              | return .error .launchRejected
          let answer ← rpc.send token h cmd
          if let .ok (.observation (some snap)) := answer then stale.set (snap.phase == .pending)
          return answer⟩)
        check ((← stale.get) && (← store.dispatch handle.key).isNone &&
          (← store.held).contains (call.key, 0) && (← origin.authority.held).contains (call.key, 0))
          "stale worker observation or cancellation lost the protected holds"
        -- A retained receipt for a cancelled slot is never a new permission.
        let called ← IO.mkRef false
        let stopped : NamedRealizationConsumer.Postgres.Round :=
          ⟨source, writer, c, t, slot.pool,
            ⟨fun _ => called.set true, fun _ _ => false⟩,
            ⟨fun _ _ _ => do
              called.set true
              return .error .launchRejected⟩⟩
        rejectPage (stopped.visit ⟨call, 0⟩)
        check (!(← called.get) && (← origin.authority.held).contains (call.key, 0))
          "cancelled slot authorized execution or released the source"
    finally stop

def exercise (slot : Slot) (source ledger : Hydra.Sql.Postgres.Transaction) (c : Config) (seed : Bool)
    (sqlite directory evaluator : System.FilePath) (exe : String) : IO Unit :=
  serve seed sqlite directory evaluator exe fun id address => do
    let profile := profile directory
    let endpoint := Protected.grpc id 4 address
    let store ← ResourceReservedPostgres.openWith ledger c.pool c.limits
    let visit := fun tx route quiescent => NamedEvaluationConsumer.Postgres.runOnce tx ledger c
      #[.bound (authority := id) route] IetsInventoryProfile.executionDecoder quiescent 8
    let key : Key := ⟨2, 0⟩
    let pending := do
      check ((← store.authority.held).contains (key, 0)) "lost evaluator charge"
    let attempted ← IO.mkRef false
    let refuse := {endpoint with start := fun _ _ _ => do
      attempted.set true
      return .error (.invalidRequest "test refusal")}
    let wait := fun _ => pure false
    if seed then
      NamedEvaluationMaterialization.Postgres.Early.install source ledger c (rule id)
      let offer ← enrolledCall source ledger c id profile exe
      let routes := #[Endpoint.bound endpoint]
      NamedEvaluationConsumer.Postgres.provision source ledger c routes
        (if slot.tools.isNone || slot.tools.any (·.scheduler.isSome) then
          #[NamedRealizationConsumer.Postgres.Round.role slot.target] else #[])
      let crossed := {offer with key.request := 3}
      let accessed ← IO.mkRef false
      let unavailable : Hydra.Sql.Postgres.Transaction := fun _ _ => do
        accessed.set true
        throw (IO.userError "unexpected enrollment access")
      let .error e ← (NamedEvaluationConsumer.Postgres.visit unavailable unavailable c
        #[.bound (authority := id) refuse] IetsInventoryProfile.executionDecoder wait store
        ⟨crossed, 0⟩).toBaseIO | throw (IO.userError "crossed held attempt reached dispatch")
      check (e.toString.contains "expected the registered evaluation attempt" &&
        !(← attempted.get) && !(← accessed.get)) "crossed grant reached an authority"
      for wrong in [{offer with key.generation := 1}, {offer with request.claimant := 7},
          {offer with request.expected := some 0}] do
        check (!(NamedEvaluationConsumer.Postgres.select routes wrong 0).isOk)
          "changed evaluation assignment accepted"
      check (!(NamedEvaluationConsumer.Postgres.select routes offer 1).isOk)
        "replacement assignment accepted"
      rejectPage (visit ledger refuse wait)
      check (!(← attempted.get)) "changed source reached Start"
      rejectPage (visit source refuse wait)
      check (← attempted.get) "missing Start refusal"
      let .ok page ← Hydra.Evaluator.Grpc.readPageAtAuthority address id ⟨2, 0⟩ 0 1
        | throw (IO.userError "could not inspect refused Start")
      let .unknown := page.value | throw (IO.userError "refused Start consumed attempt")
      pending
      return
    pending
    let drop := {endpoint with start := fun request binding operation => do
      check (request.attempt == ⟨2, 0⟩ && request.profile == profile.key &&
        binding == profile.binding exe && operation == ⟨tokenBytes⟩) "changed Start"
      let .ok reply ← endpoint.start request binding operation
        | throw (IO.userError "failed actual Start")
      let .admitted := reply.value | throw (IO.userError "missing first Start")
      attempted.set true
      return .error (.invalidReply "lost successful Start reply")}
    rejectPage (visit source drop wait)
    check (← attempted.get) "missing actual Start"
    pending
    let some dispatch ← store.authority.dispatch key | throw (IO.userError "missing evaluator dispatch")
    let grant : NamedEvaluationMaterialization.Checkpoint.Grant :=
      ⟨⟨key, dispatch.operation, ⟨dispatch.claimant, none, dispatch.descriptor⟩⟩, dispatch.assignment, id.val⟩
    let child ← try publish source ledger c id endpoint grant
      finally IO.FS.writeFile (directory / "release.nix") "ready"
    let seen ← IO.mkRef false
    for _ in [:100] do
      visit source endpoint fun evidence => do
        check (evidence.call.key == key && evidence.assignment == 0 && evidence.terminal.reportCount == 1 &&
          evidence.terminal.outcome == .completed) "unexpected evaluator evidence"
        seen.set true
        return false
      if ← seen.get then break
      IO.sleep 20
    check (← seen.get) "did not observe successful terminal"
    pending
    visit source endpoint fun evidence => pure (evidence.call.key == key && evidence.assignment == 0)
    check (!(← store.authority.held).contains (key, 0)) "quiescent evaluator remained charged"
    let .terminal 0 .succeeded ← store.authority.authority key
      | throw (IO.userError "missing successful completion of original evaluation")
    let replay ← NamedEvaluationMaterialization.Postgres.Early.deliver source ledger c (rule id)
      (NamedPlacement.encodeOffer c.limits) grant endpoint
    bindSlot source ledger c slot child
    check (decide (replay = child)) "replay after evaluator release changed child"
    attempted.set false
    visit source refuse wait
    check (!(← attempted.get)) "settled grant was submitted again"
    failurePolicy source ledger c sqlite directory exe endpoint none
    failurePolicy source ledger c sqlite directory exe endpoint (some .oneShot)
    failurePolicy source ledger c sqlite directory exe endpoint (some .abstain)
    failurePolicy source ledger c sqlite directory exe endpoint none true

structure ManagedTools where
  psql : System.FilePath
  services : System.FilePath
  gateway : System.FilePath
  curl : System.FilePath
  scheduler : System.FilePath
  worker : System.FilePath
  reconciler : System.FilePath
  nix : System.FilePath
  nixStore : System.FilePath
  lean : System.FilePath
  fixture : System.FilePath
  issuer : System.FilePath
  sender : System.FilePath
  publisher : System.FilePath
  archive : System.FilePath
  garage : System.FilePath

private def freePort : IO UInt16 := do
  let socket ← TCP.Socket.Server.mk
  try
    socket.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    return (← socket.getSockName).port
  finally socket.close

private def withProcess (args : IO.Process.SpawnArgs) (body : IO α) : IO α := do
  let child ← IO.Process.spawn args
  try body finally
    if (← child.tryWait).isNone then child.kill
    discard child.wait

private def eventually (observe : IO Bool) (message : String) : IO Unit := do
  for _ in [:500] do
    if ← observe then return
    IO.sleep 50
  throw (IO.userError message)

private def ManagedTools.service (tools : ManagedTools) (name : String) :=
  toJson (⟨name, tools.services⟩ : Hydra.Sql.Postgres.ServiceTarget)

private def historyConfig (services : System.FilePath) (registry ledger : String) (c : Config) :=
  let service := fun name => toJson (⟨name, services⟩ : Hydra.Sql.Postgres.ServiceTarget)
  Json.mkObj [("registry", service registry), ("ledger", service ledger),
    ("evaluationOrigin", toJson c.origin.evaluation), ("realizationOrigin", toJson c.origin.realization),
    ("ledgerHistory", toJson c.pin.identity), ("pool", toJson c.pool), ("resourceLimits", toJson c.limits)]

private def ManagedTools.history (tools : ManagedTools) := historyConfig tools.services

open NamedEvaluationMaterialization.Postgres in
private def withManagedWork (tools : ManagedTools) (directory : System.FilePath)
    (fleet : WarmPool.Postgres.Config) (link : ManagedWarm.Link)
    (started observe : IO Unit) : IO Unit := do
  let tx := link.destination.writer
  let cfg := link.destination.config
  let actor ← IO.ofExcept (Hydra.Agent.WorkerInstance.parse "managed-gateway-fixture")
  let port ← freePort
  let id : ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩
  ExecutorDirectory.Postgres.provision tx id
  let provider ← ExecutorDirectory.Postgres.openWith tx id
  check (← provider.update id (.realization 19) 0 (.register actor ⟨"127.0.0.1", port.toNat⟩))
    "missing managed worker advertisement"
  let scaler ← WarmPool.Postgres.Managed.openLedger tx fleet
  scaler.reopen 19 actor
  HeldRound.Postgres.Cursor.provision tx cfg.pin fleet.pool fleet.limits
    #[NamedRealizationConsumer.Postgres.ManagedWarm.role 19] .managedWarm
  let dir := directory / "execution"
  discard <| Hydra.Agent.ExecutionBoundary.Boundary.openNew dir
  let config := directory / "worker.json"
  let base := [("postgres", tools.service "managed"), ("history", toJson fleet.history),
    ("wireHistory", toJson fleet.wireHistory), ("pool", toJson fleet.pool),
    ("scope", toJson fleet.scope), ("resourceLimits", toJson fleet.limits), ("claimants", toJson fleet.claimants)]
  IO.FS.writeFile config (Json.mkObj (base ++ [
    ("claimant", toJson (19 : UInt64)), ("host", "127.0.0.1"), ("port", toJson port.toNat), ("directory", toJson dir),
    ("launchScopes", .arr #[.mkObj [("key", "ci"), ("systems", toJson #["fixture-system"])]])])).compress
  let schedule := directory / "schedule.json"
  IO.FS.writeFile schedule (Json.mkObj (base ++ [
    ("registry", tools.service "managed"), ("worker", "builder"),
    ("evaluationOrigin", toJson cfg.origin.evaluation), ("realizationOrigin", toJson cfg.origin.realization),
    ("profile", "ci"), ("admissionBatch", toJson 1), ("realizationBatch", toJson 2),
    ("interval", toJson 100), ("route", .mkObj [("host", "127.0.0.1"),
      ("port", toJson port.toNat), ("claimant", toJson (19 : UInt64))])])).compress
  withProcess {
    cmd := tools.worker.toString, args := #[config.toString],
    env := #[("HYDRA_WORKER_INSTANCE", some actor.text),
      ("HYDRA_WARM_WORKER_FIXTURE", some directory.toString)]} do
    withProcess {cmd := tools.scheduler.toString, args := #["schedule-managed-warm", schedule.toString]} do
      eventually (directory / "entered").pathExists "scheduled worker did not start"
      started
      IO.FS.writeFile (directory / "finish-build") ""
      observe

open Hydra.Store NamedDelivery NamedEvaluationMaterialization.Postgres in
private def issue (tools : ManagedTools) (directory : System.FilePath) (config : Json)
    (reader : ScheduledObservation.Reader) (trigger : Scheduled.Trigger)
    (pool : WarmPool.Postgres.Managed.Pool) (tx : Hydra.Sql.Postgres.Transaction) : IO (IO Unit) := do
  let some (_, some (_, call)) ← ScheduledObservation.inspect reader trigger
    | throw (IO.userError "missing managed issuance")
  let .terminal (.succeeded bytes) ← pool.store.read call.key | throw (IO.userError "missing receipt")
  let some text := String.fromUTF8? bytes | throw (IO.userError "invalid receipt")
  let receipt ← IO.ofExcept (Json.parse text)
  let result ← IO.ofExcept (receipt.getObjVal? "result")
  let changed := receipt.setObjVal! "result" (result.setObjVal! "narHash" "changed")
  let write := fun value => do
    discard <| tx s!"UPDATE hydra_resource_reserved.recoverable_requests
      SET success_reference = decode('{Hydra.Sql.encodeBlob value}', 'hex')
      WHERE request_id = {call.key.request} AND generation = {call.key.generation}" false
  let source := directory / "source-pins"
  let policy := Json.mkObj [("worker", toJson (directory / "worker.json")),
    ("workerInstance", "managed-gateway-fixture"), ("managedWarmQueue", config),
    ("project", "project"), ("jobset", "scheduled"), ("registry", toJson source),
    ("destination", .mkObj [("receiver", "receiver"), ("directory", toJson (directory / "receiver-pins"))])]
  let file := directory / "issuer.json"
  let orderFile := directory / "order"
  let issued := directory / "order.issuance"
  let link := System.FilePath.mk (← IO.FS.readFile (directory / "output-link")).trimAscii.toString
  let invoke := fun policy diagnostic => do
    IO.FS.writeFile file (Json.compress policy)
    let out ← IO.Process.output {
      cmd := tools.issuer.toString,
      args := #[file.toString, "managed-web", orderFile.toString]}
    match diagnostic with
    | none => check (out.exitCode == 0) s!"managed issuance failed: {out.stderr}"
    | some msg => check (out.exitCode != 0 && out.stderr.contains (msg : String)) s!"unexpected issuer result: {out.stderr}"
  invoke (policy.setObjVal! "workerInstance" "another-worker") (some "different assigned worker instance")
  write changed.compress.toUTF8
  try invoke policy (some "named source differs from terminal artifact")
  finally write bytes
  check ((← link.symlinkMetadata).type == .symlink && !(← orderFile.pathExists) && !(← issued.pathExists))
    "a refused issuer transferred the provisional root or exported an order"
  let hidden := directory / "hidden"
  IO.FS.rename link hidden
  try invoke policy (some "missing provisional root before retention")
  finally IO.FS.rename hidden link
  invoke policy none
  let order : Order ← Command.readExact orderFile
  let claim ← IO.ofExcept order.check
  let original ← IO.FS.readBinFile issued
  check (!(← link.symlinkMetadata.toBaseIO).isOk && claim.table.size == 2 &&
    Publication.Managed.permits claim.root order &&
    !Publication.Managed.permits {claim.root with narSize := claim.root.narSize + 1} order)
    "unexpected managed root handover"
  let client : Nix.Client := ⟨tools.nixStore, s!"local?root={directory}/source-store"⟩
  discard <| IO.Process.run {cmd := tools.nixStore.toString, args := #["--store", client.store, "--gc"]}
  discard <| PublicationEvidence.capture tools.nix client ⟨"local", "after-source-gc", "/nix/store"⟩
    #[claim.root] (some claim.table)
  IO.FS.removeFile orderFile
  let saved : Issuance.Stored ← Command.readExact issued
  Command.save issued {saved with winner? := none, registration? := none}
  try invoke policy (some "missing managed issuance winner")
  finally IO.FS.writeBinFile issued original
  check (!(← orderFile.pathExists)) "unattributed legacy delivery exported"
  invoke policy none
  check ((← IO.FS.readBinFile issued) == original && (← Command.readExact orderFile) == order)
    "replay changed the original worker reference or issue event"
  return do
    let .terminal (.succeeded after) ← pool.store.read call.key
      | throw (IO.userError "lost original managed completion")
    check (after == bytes) "delivery replaced the managed completion"

open Hydra.Store NamedDelivery in
def serveReceipt (directory nix nixStore : System.FilePath) (port : UInt16) : IO Unit := do
  let order : Order ← Command.readExact (directory / "order")
  let claim ← IO.ofExcept order.check
  let target : Nix.Client := ⟨nixStore, s!"local?root={directory}/receiver-store"⟩
  let (site, _) ← Retention.openLocal nix target (directory / "receiver-pins") claim.destination "/nix/store"
  let peer ← NamedReceipt.Receiver.openCallWith order site (fun _ _ _ => pure ())
  Grpc.serve "127.0.0.1" port 1048576 fun request => do
    IO.FS.withFile (directory / "observations") .append fun h => h.putStrLn (toJson request.action).compress
    let response ← peer request
    if let .install := request.action then
      let .confirmed report := response.outcome | throw (IO.userError "install failed")
      Command.save (directory / "lost") report
      throw (IO.userError "reply lost after receiver confirmation")
    return response

open Hydra.Store NamedDelivery in
private def transfer (tools : ManagedTools) (directory : System.FilePath) (port : UInt16)
    (pending : IO Bool) : IO String := do
  let file := directory / "order"
  let ack := directory / "ack"
  let order : Order ← Command.readExact file
  let claim ← IO.ofExcept order.check
  let sender : Command.Sender := ⟨"127.0.0.1", port.toNat, 1048576, 15000,
    order.receiver, claim.source.directory, some tools.publisher.toString, none⟩
  Command.save (directory / "sender") sender
  let invoke := fun cmd => IO.Process.output {
    cmd := tools.sender.toString,
    args := #[cmd, (directory / "sender").toString, file.toString, ack.toString]}
  eventually (do
    let socket ← TCP.Socket.Client.mk
    try
      (socket.connect (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, port⟩)).block
      return true
    catch _ => return false
    finally socket.close) "receiver unavailable"
  let calls := IO.FS.readFile (directory / "observations")
  let source : Nix.Client := ⟨tools.nixStore, s!"local?root={directory}/source-store"⟩
  let bin := directory / "source-tools" / "bin"
  let (registry, release) ← Retention.openLocal (bin / "nix") ⟨bin / "nix-store", "local"⟩
    claim.source.directory "local" "/nix/store"
  let original ← IO.FS.readBinFile (directory / "order.issuance")
  let upload ← IO.asTask (prio := .dedicated) (invoke "--deliver-named")
  try
    eventually (directory / "uploaded").pathExists "publisher did not copy the closure"
    let .retained current ← registry.observe claim.source "during-upload"
      | throw (IO.userError "lost protection during upload")
    let other ← registry.ensure "independent" current.observation
    check (← release.release other.handle) "upload blocked another key"
    let blocked ← try
      discard <| release.release claim.source
      pure false
    catch err => pure (err.toString == "retention key is in use")
    check blocked "source release was not excluded during publication"
    discard <| IO.Process.run {cmd := tools.nixStore.toString, args := #["--store", source.store, "--gc"]}
    let .retained _ ← registry.observe claim.source "after-upload-gc"
      | throw (IO.userError "lost source after blocked retirement")
  finally IO.FS.writeFile (directory / "drop-upload-reply") ""
  let failed ← IO.ofExcept (← IO.wait upload)
  let onlyProbe := (toJson Action.probe).compress ++ "\n"
  check (failed.exitCode != 0 && failed.stderr.contains "named delivery cache publication failed" &&
    (← (directory / "dropped-upload-reply").pathExists) &&
    (← calls) == onlyProbe && !(← (directory / "lost").pathExists) &&
    (← ack.pathExists) && (← Publication.loadAck ack).isNone && (← pending) &&
    (← IO.FS.readBinFile (directory / "ack.publication")) == original)
    s!"a lost upload reply reached installation or changed the issuance: {failed.stderr}"
  let first ← invoke "--deliver-named"
  let before ← calls
  check (first.exitCode != 0 && (← (directory / "lost").pathExists) &&
    (← ack.pathExists) && (← (directory / "ack.publication").pathExists) &&
    (← Publication.loadAck ack).isNone && (← pending) && (← calls) == before) s!"unexpected first delivery: {first.stderr}"
  let lost : Json ← Command.readExact (directory / "lost")
  let reference ← IO.ofExcept (order.checkReport lost)
  let target : Nix.Client := ⟨tools.nixStore, s!"local?root={directory}/receiver-store"⟩
  discard <| IO.Process.run {cmd := tools.nixStore.toString, args := #["--store", target.store, "--gc"]}
  discard <| PublicationEvidence.capture tools.nix target ⟨claim.destination, "after-gc", "/nix/store"⟩
    #[claim.root] (some claim.table)
  for action in ["--deliver-named", "--check-named-delivery"] do
    let result ← invoke action
    check (result.exitCode == 0) s!"sender did not recover: {result.stderr}"
  let some entry ← Publication.loadAck ack | throw (IO.userError "missing indexed acknowledgement")
  check (entry.issued.order == order && (← IO.ofExcept (order.checkReport entry.first)) == reference &&
    (← IO.FS.readBinFile (directory / "ack.publication")) == original &&
    (← IO.FS.readFile (directory / "pushes")) == claim.root.path ++ "\n" ++ claim.root.path ++ "\n")
    "recovery changed the receiving reference or republished"
  return (toJson (Action.observe reference)).compress ++ "\n"

open Hydra.Store NamedDelivery in
-- Create another protected destination while the assigned worker is live.
-- Only the checked PostgreSQL histories and signed cache survive the handoff.
private def cacheRecovery (tools : ManagedTools) (directory : System.FilePath)
    (policy : Json) (garage : Bool) : IO (IO Unit) := do
  let host := directory / (if garage then "garage" else "cold")
  IO.FS.createDir host
  let pins := host / "pins"
  let receiver := if garage then "garage-receiver" else "cache-receiver"
  let localPolicy := host / "policy"
  let file := host / "export"
  let original ← IO.ofExcept (Json.parse (← IO.FS.readFile (directory / "issuer.json")))
  let target := Json.mkObj [("receiver", toJson receiver), ("directory", toJson pins)]
  IO.FS.writeFile localPolicy (original.setObjVal! "destination" target).compress
  discard <| IO.Process.run {cmd := tools.issuer.toString, args := #[localPolicy.toString,
    "managed-web", file.toString]}
  let event : Issuance.Stored ← Command.readExact (file.toString ++ ".issuance")
  let claim ← IO.ofExcept event.order.check
  let config := (policy.setObjVal! "receiver" receiver).setObjVal! "directory" (toJson pins)
  IO.FS.writeFile localPolicy config.compress
  discard <| IO.Process.run {cmd := tools.issuer.toString, args := #["--reserve-publication",
    localPolicy.toString, "managed-web", file.toString]}
  let cache := host / "cache"
  let selector := if garage then "http://localhost:3903" else "file://" ++ cache.toString
  let secret := host / "secret"
  let key := host / "public"
  let source := s!"local?root={directory}/source-store"
  discard <| IO.Process.run {cmd := tools.nixStore.toString, args := #["--store", source,
    "--generate-binary-cache-key", "fixture", secret.toString, key.toString]}
  if garage then
    let lost ← IO.Process.output {cmd := tools.garage.toString, args := #["upload", host.toString,
      source, claim.root.path]}
    check (lost.exitCode == 42 && !(← pins.pathExists))
      s!"expected lost S3 upload acknowledgement: {lost.stderr}"
    IO.println "Verified the signed root through S3 and revoked the uploader before installation"
  else
    discard <| IO.Process.run {cmd := tools.nix.toString, args := #["copy", "--from", source,
      "--to", selector ++ "?secret-key=" ++ secret.toString, claim.root.path]}
  IO.FS.removeFile secret
  IO.FS.removeFile localPolicy
  IO.FS.removeFile file
  IO.FS.removeFile (file.toString ++ ".issuance")
  let some winner := event.winner? | throw (IO.userError "missing cached winner")
  let q : Publication.Query := ⟨event.request.selection, 0, event.citation, event.evidence,
    Publication.handle winner, receiver, some winner.path, event.registration?⟩
  let service : Hydra.Sql.Postgres.ServiceTarget := ⟨"managed_ro", tools.services⟩
  let journal : NamedDelivery.Postgres.Journal :=
    ⟨(service.connection tools.psql).transaction, ← IO.ofExcept (policy.getObjValAs? String "identity")⟩
  let lookup := journal.lookup pins.toString claim.root q
  let .obj fields := config | throw (IO.userError "expected an object policy")
  let localOnly := Json.obj (((fields.erase "host").erase "port").erase "maxBytes" |>.erase "deadlineMs")
  let cfg := localOnly.setObjVal! "cache" (toJson selector)
  let env := (← IO.getEnv "NIX_CONFIG").getD "" ++
    "\ntrusted-public-keys = " ++ (← IO.FS.readFile key).trimAscii.toString ++ "\nsubstitute = false"
  let recover := fun (profile : Json) => do
    IO.FS.writeFile localPolicy profile.compress
    IO.Process.output {cmd := tools.issuer.toString, args := #["--recover-publication-from-cache",
      localPolicy.toString, "managed-web"], env := #[("NIX_CONFIG", some env)]}
  return do
    -- Unmount the preceding fixture store before addressing a different receiver.
    IO.FS.rename (directory / "source-store")
      (directory / (if garage then "file-receiver-offline" else "source-offline"))
    for path in [secret, file, localPolicy, directory / "worker.json", directory / "issuer.json",
        directory / "sender", directory / "order", directory / "ack"] do
      check (!(← path.pathExists)) "sender state survived the cache handoff"
    -- The fixture remaps the receiver's literal "local" selector here.
    -- Use that same selector and remapping for both receipt observations.
    let cold := directory / "source-store"
    check (!(← cold.pathExists) && (← lookup).isNone) "recovery was not cold"
    let absent ← recover cfg
    check (absent.exitCode != 0 && !(← pins.pathExists) && (← lookup).isNone)
      "recreated an absent receiver registry"
    IO.FS.createDir pins
    if garage then
      -- Reject ambiguous or expandable selectors before opening the receiving store.
      let options := Json.mkObj [("bucket", "localhost"), ("region", "garage")]
      let privateCache := fun value => localOnly.setObjVal! "privateS3Cache" value
      let reject := fun profile (reason : String) => do
        let refused ← recover profile
        check (refused.exitCode != 0 && refused.stderr.contains reason)
          s!"expected cache policy refusal: {reason}: {refused.stderr}"
      for profile in [localOnly, cfg.setObjVal! "privateS3Cache" options,
          cfg.setObjVal! "privateS3Cache" .null, (privateCache options).setObjVal! "cache" .null] do
        reject profile "expected exactly one receiver cache policy"
      let queue ← IO.ofExcept (localOnly.getObjVal? "managedWarmQueue")
      let dest ← IO.ofExcept (queue.getObjVal? "destination")
      let mismatched := queue.setObjVal! "destination" (dest.setObjVal! "registry" (tools.service "other"))
      reject (((privateCache options).setObjVal! "groupedManaged" true).setObjVal! "managedWarmQueue" mismatched)
        "expected a grouped placement journal"
      reject (privateCache (options.setObjVal! "profile" "other")) "unexpected private S3 cache field"
      reject (privateCache (options.setObjVal! "bucket" "a..b")) "invalid provisioned S3 bucket"
      reject (privateCache (options.setObjVal! "region" "garage&scheme=http")) "invalid provisioned S3 region"
      for endpoint in ["file:///tmp", "http://:3900", "http://user@localhost", "https://localhost/cache",
          "http://localhost?profile=other", "http://localhost#fragment"] do
        reject (privateCache (options.setObjVal! "endpoint" endpoint)) "S3 endpoint"
      -- A valid private route still needs the original receiving directory.
      let valid := privateCache (options.setObjVal! "endpoint" "http://127.0.0.1:3900")
      reject (valid.setObjVal! "directory" (toJson host)) "wrong named publication issue"
      check ((← lookup).isNone && !(← cold.pathExists)) "cache policy refusal opened the store"
    let changed ← recover (cfg.setObjVal! "directory" (toJson host))
    check (changed.exitCode != 0 && changed.stderr.contains "wrong named publication issue" &&
      (← lookup).isNone && !(← cold.pathExists)) "accepted another receiver"
    unless garage do
      let info ← IO.FS.readFile (cache / (((claim.root.path.drop 11).take 32).toString ++ ".narinfo"))
      let some url := (info.splitOn "\n").find? (·.startsWith "URL: nar/")
        | throw (IO.userError "missing archive URL")
      check (info.contains "Sig: fixture:") "unsigned cached root"
      let nar := cache / (url.drop 5).toString
      let held := host / "held"
      IO.FS.rename nar held
      try
        let missing ← recover cfg
        check (missing.exitCode != 0 && (← lookup).isNone &&
          !(← (cold / (claim.root.path.drop 1).toString).pathExists)) "missing archive confirmed"
      finally IO.FS.rename held nar
    let done ← recover cfg
    check (done.exitCode == 0 && done.stdout == "confirmed\n") s!"cache recovery failed: {done.stderr}"
    let some entry ← lookup | throw (IO.userError "missing cache confirmation")
    let some (accepted, reference) := Publication.bindEntry q entry
      | throw (IO.userError "cache confirmation changed attribution")
    check (accepted == event.order) "cache recovery changed order"
    if garage then
      let read ← IO.Process.run {cmd := tools.garage.toString, args := #["offline", host.toString]}
      IO.println s!"Receiver read the signed closure over HTTP: {read.trimAscii}"
    else IO.FS.rename cache (host / "offline")
    let client : Nix.Client := ⟨tools.nixStore, s!"local?root={cold}"⟩
    discard <| IO.Process.run {cmd := tools.nixStore.toString, args := #["--store", client.store, "--gc"]}
    let bin := directory / "source-tools" / "bin"
    let (registry, _) ← Retention.openLocal (bin / "nix") ⟨bin / "nix-store", "local"⟩
      pins claim.destination "/nix/store"
    discard <| NamedReceipt.observe claim registry reference
    IO.FS.rename pins (host / "offline-pins")
    let replay ← recover cfg
    check (replay.exitCode == 0 && replay.stdout == "skipped\n" && !(← pins.pathExists))
      "historical replay opened missing receiver state"
    IO.FS.rename (host / "offline-pins") pins
    discard <| NamedReceipt.observe claim registry reference

open Hydra.Store NamedDelivery in
-- Pin the original authority before sender loss. The fixture grants permission
-- to retire this worker operation only once every delivery has finished.
private def journalHandoff (tools : ManagedTools) (directory : System.FilePath)
    (issued : Issuance.Stored) (identity reference : String) : IO (IO Unit) := do
  let claim ← IO.ofExcept issued.order.check
  let some winner := issued.winner? | throw (IO.userError "missing worker selection")
  let q : Publication.Query := ⟨issued.request.selection, 0, issued.citation, issued.evidence,
    Publication.handle winner, issued.order.receiver, some winner.path, issued.registration?⟩
  let service : Hydra.Sql.Postgres.ServiceTarget := ⟨"managed_ro", tools.services⟩
  let j : NamedDelivery.Postgres.Journal := ⟨(service.connection tools.psql).transaction, identity⟩
  let scope : NamedDelivery.Postgres.Journal.Scope := ⟨q, issued.order.directory, claim.root⟩
  let pin : NamedDelivery.Postgres.Journal.ReleasePin := ⟨issued, claim.source, reference⟩
  let bin := directory / "source-tools" / "bin"
  let (source, authority) ← Retention.openLocal (bin / "nix") ⟨bin / "nix-store", "local"⟩
    claim.source.directory "local" "/nix/store"
  let target : Nix.Client := ⟨tools.nixStore, s!"local?root={directory}/receiver-store"⟩
  let (site, _) ← Retention.openLocal tools.nix target issued.order.directory claim.destination "/nix/store"
  let retire := fun p => j.releaseSource scope p site authority
  let refused := fun action (message : String) => do
    let error ← try
      action
      pure none
    catch e => pure (some e.toString)
    check (error.any (·.contains message)) s!"expected {message}, got {error}"
  refused (retire pin) "pending publication"
  return do
    IO.FS.rename (directory / "source-store") (directory / "garage-receiver-offline")
    IO.FS.rename (directory / "source-offline") (directory / "source-store")
    let stale := { j with identity := "replacement-history" }
    refused (stale.releaseSource scope pin site authority) "wrong named publication history"
    refused (retire { pin with issue := { issued with evidence := toJson "another" } })
      "wrong publication handoff"
    refused (retire { pin with reference := "another" }) "wrong publication reference"
    let handle ← IO.ofExcept (Retention.Handle.decodeReference reference.toUTF8)
    refused (retire { pin with source := handle }) "wrong publication handoff"
    let binding := site.directory / (handle.key ++ ".root-0")
    let absent := site.directory / "withheld"
    let withhold := fun action => do
      IO.FS.rename binding absent
      try refused action "destination retention is not active"
      finally IO.FS.rename absent binding
    withhold (retire pin)
    let .retained live ← source.observe claim.source "before-handoff"
      | throw (IO.userError "journal alone ended the source")
    source.withUse claim.source.key live do
      refused (retire pin) "retention key is in use"
    let .retained _ ← source.observe claim.source "busy-handoff"
      | throw (IO.userError "release ignored a live source user")
    -- Fail between recording retirement and removing the managed root.
    let root := source.directory / (claim.source.key ++ ".root-0")
    let saved := source.directory / "saved-root"
    IO.FS.rename root saved
    try
      IO.FS.writeFile root "obstacle"
      refused (retire pin) "unexpected file at the managed GC root"
    finally IO.FS.rename saved root
    let .released ← source.observe claim.source "interrupted-handoff"
      | throw (IO.userError "missing retirement marker")
    withhold (retire pin)
    check ((← root.symlinkMetadata).type == .symlink) "retry bypassed receiver protection"
    retire pin
    retire pin
    check (← root.isDir) "release did not finish the interrupted root reservation"
    for store in [s!"local?root={directory}/source-store", target.store] do
      discard <| IO.Process.run {cmd := tools.nixStore.toString, args := #["--store", store, "--gc"]}
    discard <| NamedReceipt.observe claim site reference
    IO.println "Journal handoff rechecked the receiver on interrupted source retirement and replay"

open NamedEvaluationMaterialization.Postgres in
private def managedHttp (tools : ManagedTools) (directory : System.FilePath)
    (fleet : WarmPool.Postgres.Config) (link : ManagedWarm.Link)
    (id : JournalAuthority.Id) (address : Hydra.Evaluator.Grpc.Endpoint)
    (exe : String) : IO Unit := do
  let e := link.evaluator
  let d := link.destination
  let path := directory / "gateway.json"
  let placement : EvaluationEnrollment.Placement := ⟨"eval", 3, 4, #[⟨"cpu", 1⟩]⟩
  let config := Json.mkObj [("evaluator", tools.history "source_ro" "ledger_ro" e.config),
    ("destination", tools.history "managed_ro" "managed_ro" d.config),
    ("wireHistory", toJson fleet.wireHistory), ("scope", toJson fleet.scope),
    ("evaluationPlacement", toJson placement), ("rule", toJson link.rule)]
  let job := Json.mkObj [("project", "project"), ("name", "scheduled"),
    ("source", toJson (profile directory).source),
    ("selections", .arr #[.mkObj [("name", toJson #["early"]), ("output", "out")]])]
  let remote := Json.mkObj [
    ("managedWarmQueue", config),
    ("registry", .mkObj [("backend", "postgres"), ("postgres", tools.service "source"),
      ("executable", toJson tools.psql)]),
    ("evaluator", .mkObj [("authority", toJson id.val), ("host", toJson address.host),
      ("port", toJson address.port.toNat), ("iets", toJson exe)]),
    ("profiles", .arr #[.mkObj [("project", "project"), ("jobset", "scheduled"), ("profile", "consumer")]])]
  let configure := fun settings =>
    IO.FS.writeFile path (Json.mkObj [("jobsets", .arr #[job]), ("remote", settings)]).compress
  let port ← freePort
  let gateway : IO.Process.SpawnArgs := {cmd := tools.gateway.toString, args := #[path.toString, toString port]}
  let changed := {link.rule with originStore := "changed"}
  for wrong in [config.setObjVal! "wireHistory" (toJson fleet.scope),
      config.setObjVal! "rule" (toJson changed)] do
    configure (remote.setObjVal! "managedWarmQueue" wrong)
    let proc ← IO.Process.spawn {gateway with stderr := .piped}
    try
      eventually (do return (← proc.tryWait).isSome) "gateway accepted a changed transfer policy"
      let diagnostic ← proc.stderr.readToEnd
      check ((← proc.wait) != 0 && diagnostic.contains "scheduled transfer policy differs")
        s!"unexpected policy check: {diagnostic}"
    finally
      if (← proc.tryWait).isNone then proc.kill
      discard proc.wait
  configure (remote.setObjVal! "managedWarmQueue" (config.setObjVal! "readRouteHolds" (toJson true)))
  let expectHolds := fun (routes : Bool) (count : Option Nat) => do
    let result ← IO.Process.output {cmd := tools.curl.toString, args := #["-q", "-fsS", "--max-time", "20",
      s!"http://127.0.0.1:{port}/api/v1/operations"]}
    let ops ← IO.ofExcept (Json.parse result.stdout >>= (·.getObjVal? "operations"))
    let ids := if routes then toJson #["19"] else Json.null
    let rows := count.elim Json.null fun n => .arr #[.mkObj [("claimant", "19"), ("held", toJson n)]]
    check ((← IO.ofExcept (ops.getObjVal? "realizationRoutes")) == ids &&
      (← IO.ofExcept (ops.getObjVal? "realizationHolds")) == rows &&
      (← IO.ofExcept (ops.getObjVal? "realizationChecks")) == .null &&
      (← IO.ofExcept (ops.getObjVal? "resources")) == .null)
      s!"unexpected managed route observation: {ops.compress}"
  let requestAt := fun (p : UInt16) (suffix : String) (force : Option Bool) (token : String) => do
    let url := s!"http://127.0.0.1:{p}/api/v1/jobsets/project/scheduled"
    let args := match force with
      | none => #[]
      | some f => #["--json", (Json.mkObj [("force", toJson f), ("triggerId", toJson token)]).compress]
    IO.Process.output {cmd := tools.curl.toString, args := #["-q", "-s", "--max-time", "20", "-w", "\n%{http_code}",
      url ++ suffix] ++ args}
  let request := requestAt port
  let httpAt := fun p (suffix : String) (force : Option Bool) (status : String) => do
    let result ← requestAt p suffix force "managed-web"
    let [body, code] := result.stdout.trimAscii.toString.splitOn "\n"
      | throw (IO.userError s!"missing HTTP response: {result.stdout}")
    check (code == status) s!"unexpected HTTP {code} for {suffix}: {body}"
    IO.ofExcept (Json.parse body)
  let http := httpAt port
  let ready := eventually (do return (← request "" none "managed-web").exitCode == 0) "managed gateway did not listen"
  let lookup := do
    let registry ← Scheduled.registry e
    let scope := (toJson ("project", "scheduled")).compress
    let some run ← registry.lookup scope.toUTF8 "managed-web".toUTF8
      | throw (IO.userError "HTTP trigger not registered")
    return (⟨scope, "managed-web".toUTF8, run⟩ : Scheduled.Trigger)
  let retained := do
    let trigger ← lookup
    let some raw := String.fromUTF8? trigger.run.binding | throw (IO.userError "invalid launch bytes")
    let launch : Hydra.Web.Jobsets.LaunchBinding ← IO.ofExcept (Json.parse raw >>= Lean.fromJson?)
    let some epoch := launch.producer.historyEpoch | throw (IO.userError "missing run epoch")
    return (trigger, epoch, s!"/runs/{epoch}/{trigger.run.attempt.invocation}")
  let shownAt := fun p (suffix epoch : String) => do
    let page ← httpAt p suffix none "200"
    check ((page.getObjValAs? String "epoch").toOption == some epoch) "changed public history"
    IO.ofExcept (page.getObjVal? "run")
  let selected := (← IO.FS.readFile (directory / "selected")).trimAscii.toString
  let shown := shownAt port
  let successfulAt := fun p (suffix epoch : String) (sealed published : Bool) => do
    let run ← shownAt p suffix epoch
    let #[build] ← IO.ofExcept (run.getObjValAs? (Array Json) "builds") | return false
    let status ← IO.ofExcept (run.getObjValAs? String "status")
    let phase ← IO.ofExcept (run.getObjVal? "evaluation" >>= (·.getObjValAs? String "status"))
    unless (build.getObjValAs? String "status").toOption == some "succeeded" do return false
    let publication ← IO.ofExcept (build.getObjVal? "publication")
    if published && publication == .null then return false
    check ((build.getObjValAs? String "outputPath").toOption == some selected &&
      (build.getObjValAs? String "worker").toOption == some "claimant 19" &&
      (if published then
        (publication.getObjValAs? String "destination").toOption == some "receiver" &&
        (publication.getObjValAs? Bool "retained").toOption == some true
      else publication == .null)) s!"unexpected named receipt: {build.compress}"
    if sealed then return status == "succeeded"
    check (phase == "pending" && status != "succeeded") "early result required a seal"
    return true
  let successful := successfulAt port
  let endpoint := Protected.grpc id 4 address
  let writable := (config.setObjVal! "evaluator" (tools.history "source_ro" "ledger" e.config)).setObjVal!
    "destination" (tools.history "managed" "managed" d.config)
  let invoke := fun (settings : Json) (token : String) (trust : Bool) => do
    let file := directory / "reconciler.json"
    let cfg := Json.mkObj [("project", "project"), ("jobset", "scheduled"),
      ("managedWarmQueue", settings), ("host", toJson address.host), ("port", toJson address.port.toNat)]
    IO.FS.writeFile file (if trust then cfg.setObjVal! "trustDirectSuccess" (.bool true) else cfg).compress
    IO.Process.output {cmd := tools.reconciler.toString, args := #[file.toString, token]}
  let reconcile := fun trust => do
    let result ← invoke writable "managed-web" trust
    check (result.exitCode == 0) s!"evaluator reconciliation failed: {result.stderr}"
    return result.stdout.trimAscii.toString
  let store ← ResourceReservedPostgres.reopen e.writer e.config.pool e.config.limits e.config.pin.identity
  let queries : ScheduledObservation.Reader :=
    ⟨⟨(e.source · true), (e.writer · true), e.config⟩, ⟨(d.source · true), (d.writer · true), d.config⟩,
      id, endpoint.claimant, link.route, link.rule, NamedPlacement.encodeOffer d.config.limits⟩
  let pool ← WarmPool.Postgres.Managed.reopen d.writer fleet 19
  let submit := fun replay => do
    let response ← http "/trigger" (some true) "202"
    check ((response.getObjValAs? Bool "replayed").toOption == some replay) "wrong trigger replay"
    IO.ofExcept (response.getObjValAs? Nat "runId")
  let (original, epoch, runPath) ← withProcess gateway do
    ready
    let n ← submit false
    let (trigger, epoch, runPath) ← retained
    check (n == trigger.run.attempt.invocation.toNat && (← submit true) == n) "HTTP invocation changed"
    discard <| http "/trigger" (some false) "409"
    discard <| http s!"/runs/1/{n}" none "404"
    let initial ← shown runPath epoch
    check ((initial.getObjValAs? (Array Json) "builds").toOption == some #[] &&
      (← Scheduled.observe link trigger endpoint).isNone) "gateway initiated admission"
    for (settings, token, diagnostic) in [
        (writable, "missing", "missing scheduled trigger"),
        (writable.setObjVal! "wireHistory" (toJson fleet.scope), "managed-web", "scheduled transfer policy differs"),
        (writable.setObjVal! "evaluationPlacement" (toJson {placement with operation := 9}),
          "managed-web", "changed scheduled evaluation placement")] do
      let refusal ← invoke settings token false
      check (refusal.exitCode != (0 : UInt32) && refusal.stderr.contains diagnostic)
        s!"unexpected evaluator refusal: {refusal.stderr}"
    check ((← Scheduled.observe link trigger endpoint).isNone) "rejected controller admitted work"
    check ((← reconcile false) == "pending" && (← store.authority.held).size == 1)
      "missing hold while awaiting the first report"
    let some (_, none) ← ScheduledObservation.inspect queries trigger
      | throw (IO.userError "premature managed transfer")
    IO.FS.writeFile (directory / "release.nix.report") "ready"
    let some grant ← Scheduled.observe link trigger endpoint | throw (IO.userError "missing evaluator grant")
    let work ← IO.ofExcept grant.work
    let page := Remote.pollFresh (IetsJournal.reader endpoint.reader.reader) work.attempt work.source 0 none 1
    eventually (do
      let .ok first ← page | return false
      return first.reports.size == 1 && first.terminal.isNone) "missing open evaluator report"
    check ((← reconcile false) == "transferred") "cold controller missed open evaluator"
    let some (_, some (_, call)) ← ScheduledObservation.inspect queries trigger
      | throw (IO.userError "missing scheduled transfer")
    let pending ← shown runPath epoch
    let #[build] ← IO.ofExcept (pending.getObjValAs? (Array Json) "builds")
      | throw (IO.userError "registered selection missing from GET")
    check ((build.getObjValAs? String "status").toOption == some "pending" &&
      (build.getObjValAs? String "message").toOption == some "No scheduler entry was observed for this realization." &&
      (← pool.store.authority call.key) == .unknown) "GET lost or changed the unknown scheduling decision"
    -- The evaluator still holds its grant. Only the managed destination counts.
    expectHolds true (some 0)
    discard <| d.writer "UPDATE hydra_resource_reserved.warm_fleet SET scope = wire_history" false
    try expectHolds true none
    finally
      discard <| d.writer s!"UPDATE hydra_resource_reserved.warm_fleet SET scope = decode('{fleet.scope}', 'hex')" false
    expectHolds true (some 0)
    -- The fixture worker has entered the build. The decision alone
    -- establishes the assignment but cannot report execution progress.
    let assigned := do
      expectHolds true (some 1)
      let row ← shown runPath epoch
      let #[active] ← IO.ofExcept (row.getObjValAs? (Array Json) "builds")
        | throw (IO.userError "assigned selection missing from GET")
      check ((active.getObjValAs? String "status").toOption == some "pending" &&
        (active.getObjValAs? String "message").toOption ==
          some "The scheduler reports an assignment. Execution is unconfirmed." &&
        (← pool.store.authority call.key) == .pending (some 0)) "GET misreported the assigned selection"
    withManagedWork tools directory fleet link assigned do
      eventually (successful runPath epoch false false) "GET missed pre-seal worker result"
      eventually (do return (← pool.store.held).isEmpty) "managed worker remained charged"
      expectHolds true (some 0)
    let .ok before ← page | throw (IO.userError "missing observed evaluator")
    check before.terminal.isNone "worker result arrived only after seal"
    IO.FS.writeFile (directory / "release.nix") "ready"
    eventually (do
      let .ok final ← page | return false
      return final.terminal.isSome) "missing evaluator seal"
    check ((← reconcile false) == "transferred" && (← store.authority.held).size == 1)
      "default controller released the direct producer"
    check ((← reconcile true) == "transferred" && (← store.authority.held).isEmpty)
      "trusted direct success did not release the evaluator"
    let some (_, some (_, replayed)) ← ScheduledObservation.inspect queries trigger
      | throw (IO.userError "missing released transfer")
    check (decide (replayed = call)) "sealed retry changed the managed proposal"
    return (trigger, epoch, runPath)
  -- Keep only the read credentials on the replacement. A fresh submission
  -- must not reach any alternative authority.
  let registry ← IO.ofExcept (remote.getObjVal? "registry")
  let replacement := remote.setObjVal! "registry" (registry.setObjVal! "postgres" (tools.service "absent"))
  let receiverPort ← freePort
  let ack := directory / "ack"
  let receiverConfig := Json.mkObj [("receiver", "receiver"), ("host", "127.0.0.1"),
    ("port", toJson receiverPort.toNat), ("maxBytes", toJson 1048576), ("deadlineMs", toJson 10000)]
  let publication := receiverConfig.setObjVal! "acknowledgements" (.arr #[.mkObj [("project", "project"), ("jobset", "scheduled"),
      ("invocation", toJson (toString original.run.attempt.invocation)), ("job", toJson #["early"]),
      ("output", "out"), ("path", toJson ack)]])
  configure (replacement.setObjVal! "namedPublication" publication)
  withProcess gateway do
    ready
    expectHolds false none
    let trigger ← lookup
    check (trigger.run.attempt == original.run.attempt && trigger.run.request == original.run.request &&
      trigger.run.binding == original.run.binding &&
      (← submit true) == original.run.attempt.invocation.toNat) "cold gateway duplicated trigger"
    let denied ← request "/trigger" (some true) "disallowed"
    let source ← Scheduled.registry link.evaluator
    check (denied.stdout.endsWith "\n500" &&
      (← source.lookup trigger.scope.toUTF8 "disallowed".toUTF8).isNone) "gateway bypassed offline writer"
    eventually (successful runPath epoch true false) "settled result lost after gateway replacement"
    let checkCompletion ← issue tools directory config queries trigger pool d.writer
    let profile := directory / "shared-publication.json"
    let journal := tools.service "managed"
    IO.FS.writeFile profile journal.compress
    let invoke := fun action args => IO.Process.output {
      cmd := tools.issuer.toString, args := #[action, profile.toString] ++ args }
    let provision ← invoke "--provision-publication" #[]
    check (provision.exitCode == 0) s!"publication provisioning failed: {provision.stderr}"
    let policy := Json.mkObj [("postgres", journal), ("identity", toJson provision.stdout.trimAscii.toString),
      ("project", "project"), ("jobset", "scheduled"), ("managedWarmQueue", config),
      ("receiver", "receiver"), ("directory", toJson (directory / "receiver-pins")),
      ("host", "127.0.0.1"), ("port", toJson receiverPort.toNat), ("maxBytes", toJson 1048576),
      ("deadlineMs", toJson 15000)]
    IO.FS.writeFile profile policy.compress
    let reserve := invoke "--reserve-publication" #["managed-web", (directory / "order").toString]
    let binding := directory / "order.issuance"
    let issued : NamedDelivery.Issuance.Stored ← NamedDelivery.Command.readExact binding
    NamedDelivery.Command.save binding {issued with evidence := toJson "different producer"}
    try
      let denied ← reserve
      check (denied.exitCode != 0 && denied.stderr.contains "wrong named publication issue")
        s!"mismatched producer evidence reached journal: {denied.stderr}"
    finally NamedDelivery.Command.save binding issued
    let reserved ← reserve
    check (reserved.exitCode == 0) s!"publication reservation failed: {reserved.stderr}"
    let resume := invoke "--resume-publication" #["managed-web"]
    let current := invoke "--observe-publication" #["managed-web"]
    let probe := (toJson NamedDelivery.Action.probe).compress ++ "\n"
    let receiver : IO.Process.SpawnArgs := {cmd := tools.lean.toString, args := #["-DwarningAsError=true",
      "--run", tools.fixture.toString, "managed-receiver", directory.toString,
      tools.nix.toString, tools.nixStore.toString, toString receiverPort]}
    let shared := Json.mkObj [("postgres", tools.service "managed_ro"),
      ("identity", toJson provision.stdout.trimAscii.toString), ("directory", toJson (directory / "receiver-pins"))]
    let journalReader := fun (p : UInt16) spec (budget : Nat) (action : IO Unit) => do
      let file := directory / s!"journal-reader-{p}.json"
      let receiver := receiverConfig.setObjVal! "deadlineMs" (toJson budget)
      let remote := replacement.setObjVal! "namedPublication" (receiver.setObjVal! "journal" spec)
      IO.FS.writeFile file (Json.mkObj [("jobsets", .arr #[job]), ("remote", remote)]).compress
      withProcess {gateway with args := #[file.toString, toString p]} do
        eventually (do return (← requestAt p "" none "managed-web").exitCode == 0)
          "journal reader did not listen"
        action
    let chooseShared : IO UInt16 := do
      for _ in [:16] do
        let p ← freePort
        if p != receiverPort then return p
      throw (IO.userError "could not separate journal reader and receiver")
    let sharedPort ← chooseShared
    let sharedRead := successfulAt sharedPort runPath epoch true
    let live := withProcess receiver do
      eventually (do
        let socket ← TCP.Socket.Client.mk
        try
          (socket.connect (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, receiverPort⟩)).block
          return true
        catch _ => return false
        finally socket.close) "shared publication receiver unavailable"
      let need ← resume
      check (need.exitCode != 0 && need.stderr.contains "publication requires original uploader")
        s!"pending delivery installed without uploader: {need.stderr}"
      check ((← IO.FS.readFile (directory / "observations")) == probe && !(← (directory / "pushes").pathExists))
        "pending delivery probe mismatch or unexpected pushes"
      IO.FS.rename (directory / "observations") (directory / "pending-probe")
      let observe ← transfer tools directory receiverPort (successful runPath epoch true false)
      checkCompletion
      let calls := IO.FS.readFile (directory / "observations")
      let sent ← calls
      check (← successful runPath epoch true true) "receiver did not confirm the exact historical output"
      let before ← calls
      check (before == sent ++ observe) "GET skipped the pinned receiving reference"
      discard <| http "" none "200"
      let file := directory / "ack.publication"
      let saved : NamedDelivery.Issuance.Stored ← NamedDelivery.Command.readExact file
      let other := {saved.request.selection with invocation := toString (original.run.attempt.invocation.toNat + 1)}
      NamedDelivery.Command.save file {saved with request := {saved.request with selection := other}}
      check (← NamedDelivery.Publication.loadAck ack).isSome "crossed ACK not independently valid"
      check (← successful runPath epoch true false) "another occurrence supplied publication"
      IO.FS.rename file (directory / "missing")
      check (← successful runPath epoch true false) "absent ACK supplied publication"
      check ((← calls) == before) "detail or missing attribution reached the receiver"
      NamedDelivery.Command.save file saved
      check ((← successful runPath epoch true true) && (← calls) == before ++ observe)
        "restored ACK did not recover the pinned reference"
      -- Two cold readers share the sender's index without receiving ACK paths.
      let archivePort ← freePort
      let archiveFile := directory / "archive.json"
      let locations := Json.arr #[.mkObj [("selection", toJson saved.request.selection), ("path", toJson ack)]]
      IO.FS.writeFile archiveFile (Json.mkObj [("receiver", "receiver"), ("port", toJson archivePort.toNat),
        ("maxBytes", toJson 1048576), ("acknowledgements", locations)]).compress
      let archive : IO.Process.SpawnArgs := {cmd := tools.archive.toString, args := #[archiveFile.toString]}
      let endpoint := Json.mkObj [("host", "127.0.0.1"), ("port", toJson archivePort.toNat),
        ("maxBytes", toJson 1048576)]
      let readers := replacement.setObjVal! "namedPublication" (receiverConfig.setObjVal! "archive" endpoint)
      let readerFile := directory / "readers.json"
      IO.FS.writeFile readerFile (Json.mkObj [("jobsets", .arr #[job]), ("remote", readers)]).compress
      let cold := fun (p : UInt16) => {gateway with args := #[readerFile.toString, toString p]}
      let start := fun p => eventually (do return (← requestAt p "" none "managed-web").exitCode == 0)
        "cold archive reader did not listen"
      let confirmed := fun p => successfulAt p runPath epoch true
      -- The archive has no listener yet when either gateway chooses a port.
      let coldPort := do
        for _ in [:16] do
          let p ← freePort
          if p != archivePort then return p
        throw (IO.userError "could not choose a gateway port distinct from the archive")
      let left ← coldPort
      withProcess (cold left) do
        start left
        let right ← coldPort
        withProcess (cold right) do
          start right
          withProcess archive do
            let prior ← calls
            eventually (confirmed left true) "first reader missed archived publication"
            check ((← confirmed right true) && (← calls) == prior ++ observe ++ observe)
              "two readers did not independently confirm retention"
            let good ← calls
            NamedDelivery.Command.save file {saved with request := {saved.request with selection := other}}
            try
              check ((← confirmed left false) && (← confirmed right false) && (← calls) == good)
                "another issuance reached the receiver through the archive"
            finally NamedDelivery.Command.save file saved
            check ((← confirmed right true) && (← calls) == good ++ observe)
              "restored archive failed to recover the receiving reference"
          let stopped ← calls
          check ((← confirmed left false) && (← confirmed right false) && (← calls) == stopped)
            "a cold reader cached publication after archive loss"
      -- Keep the receiver running while both sender paths and the worker
      -- configuration disappear. Each journal call is a separate process.
      let coldRecovery ← cacheRecovery tools directory policy false
      let garageRecovery ← cacheRecovery tools directory policy true
      let some accepted ← NamedDelivery.Publication.loadAck ack | throw (IO.userError "missing ACK")
      let reference ← IO.ofExcept (issued.order.checkReport accepted.first)
      let finishHandoff ← journalHandoff tools directory issued provision.stdout.trimAscii.toString reference
      let legacyAck ← IO.FS.readBinFile ack
      for name in ["order", "order.issuance", "sender", "ack", "ack.publication", "worker.json", "issuer.json"] do
        IO.FS.removeFile (directory / name)
      coldRecovery
      garageRecovery
      let prior ← calls
      check ((← sharedRead false) && (← calls) == prior)
        "pending journal entry reached the receiver"
      IO.FS.writeFile profile (policy.setObjVal! "identity" "other-history").compress
      let crossed ← resume
      check (crossed.exitCode != 0 && crossed.stderr.contains "wrong named publication history" &&
        (← calls) == prior) "crossed history contacted receiver"
      IO.FS.writeFile profile policy.compress
      let recovered ← resume
      let skipped ← resume
      check (recovered.exitCode == 0 && recovered.stdout == "confirmed\n" &&
        skipped.exitCode == 0 && skipped.stdout == "skipped\n" && (← calls) == prior ++ probe)
        s!"shared recovery did not reuse installation: {recovered.stderr} {skipped.stderr}"
      let fresh ← current
      let root := (← IO.ofExcept issued.order.check).root
      let expected := (Json.mkObj [("path", toJson root.path), ("narHash", toJson root.narHash),
        ("narSize", toJson root.narSize)]).compress
      check (fresh.exitCode == 0 && fresh.stdout.trimAscii.toString == expected &&
        (← calls) == prior ++ probe ++ observe) s!"missing journal observation: {fresh.stderr}"
      finishHandoff
      let beforeHTTP ← calls
      check ((← sharedRead true) && (← calls) == beforeHTTP ++ observe)
        "gateway did not observe the journal's exact first reference"
      let afterHTTP ← calls
      let wrongPort ← freePort
      journalReader wrongPort (shared.setObjVal! "identity" "wrong-history") 10000 do
        check ((← successfulAt wrongPort runPath epoch true false) && (← calls) == afterHTTP)
          "a different publication history reached the receiver"
      -- Withhold the server handshake. statement_timeout cannot run until
      -- after startup, and libpq alone could wait longer than the HTTP client.
      let stalled ← TCP.Socket.Server.mk
      try
        stalled.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
        stalled.listen 1
        let port := (← stalled.getSockName).port
        let accepted ← stalled.accept.asTask
        let serviceFile := directory / "stalled-journal.conf"
        IO.FS.writeFile serviceFile s!"[stalled]\nhost=127.0.0.1\nport={port}\nuser=reader\ndbname=journal\nsslmode=disable\ngssencmode=disable\nconnect_timeout=30\n"
        let route := toJson (⟨"stalled", serviceFile⟩ : Hydra.Sql.Postgres.ServiceTarget)
        let slowPort ← freePort
        journalReader slowPort (shared.setObjVal! "postgres" route) 3000 do
          let started ← IO.monoMsNow
          let historical ← successfulAt slowPort runPath epoch true false
          let elapsed := (← IO.monoMsNow) - started
          check (historical && elapsed < 12000 && (← IO.hasFinished accepted))
            s!"stalled journal lost the historical run or exceeded the HTTP budget ({elapsed} ms)"
          let client ← IO.ofExcept (← IO.wait accepted)
          try
            let drained ← IO.asTask (prio := .dedicated) (do
              let mut sent := false
              repeat
                let some bytes ← client.recv? 4096 | break
                if bytes.isEmpty then break
                sent := true
              return sent : Async Bool).block
            while !(← IO.hasFinished drained) && (← IO.monoMsNow) - started < 15000 do
              IO.sleep 20
            let closed := (← IO.monoMsNow) - started
            check ((← IO.hasFinished drained) && closed < 15000)
              "publication client survived the timeout"
            IO.println s!"Stalled journal GET returned after {elapsed} ms and closed by {closed} ms"
            check ((← IO.ofExcept (← IO.wait drained)) && (← calls) == afterHTTP)
              "stalled lookup skipped startup or reached the receiver"
          finally client.close
      finally stalled.close
      -- Restore the file reader's history so its independent outage check
      -- cannot pass just because the local ACK was missing.
      IO.FS.writeBinFile ack legacyAck
      NamedDelivery.Command.save file saved
      check (← NamedDelivery.Publication.loadAck ack).isSome "lost legacy publication"
    journalReader sharedPort shared 10000 do
      live
      check (← sharedRead false) "gateway treated historical journal confirmation as current"
    let stale ← current
    check (stale.exitCode != 0 && stale.stderr.contains "no current receiving observation")
      "journal confirmation became current during receiver outage"
    check (← successful runPath epoch true false) "receiver outage changed history or preserved a stale badge"
    check (((← IO.FS.readFile (directory / "entered")).splitOn "\n").length == 2 &&
      (← PostgresRealizationRegistration.byAttemptUsing (read e.source e.config) trigger.run.attempt).isEmpty)
      "repeated launch or ordinary realization"
  IO.println "HTTP Force reached a named managed result before evaluator seal and survived gateway replacement"
  IO.println "The issued closure survived source and receiver GC and lost upload and installation replies"

private structure SuccessorTools where
  psql : String
  services : String
  cli : String
  pause : String

open NamedEvaluationMaterialization.Postgres NamedEvaluationMaterialization.Postgres.ManagedWarm in
private def SuccessorTools.config (tools : SuccessorTools) (link : Link)
    (placement : EvaluationEnrollment.Placement) (id : JournalAuthority.Id) (port : Nat)
    (mode : String) : IO Json := do
  let queue := Json.mkObj [("evaluator", historyConfig tools.services "source" "ledger" link.evaluator.config),
    ("destination", historyConfig tools.services "managed" "managed" link.destination.config),
    ("wireHistory", toJson link.route.history), ("scope", toJson link.route.scope),
    ("evaluationPlacement", toJson placement), ("rule", toJson link.rule)]
  let replacement := Json.mkObj [("authority", toJson id.val), ("host", "127.0.0.1"),
    ("port", toJson port), ("maxConcurrent", toJson (2 : Nat))]
  let repair := mode == "visit-and-repair"
  return Json.mkObj [("project", "project"), ("jobset", "scheduled"), ("managedWarmQueue", queue),
    ("host", "127.0.0.1"), ("port", toJson (← freePort).toNat), ("interval", toJson (60000 : Nat)),
    ("managedSuccessor", replacement),
    ("managedSuccessorPolicy", Json.mkObj [("repair", toJson repair), ("autoSelect", toJson false), ("autoSettle", toJson false)])]

private def SuccessorTools.command (tools : SuccessorTools) (file : System.FilePath)
    (config : Json) (flag : String) : IO IO.Process.Output := do
  IO.FS.writeFile file config.compress
  IO.Process.output {cmd := tools.cli, args := #[tools.psql, flag, file.toString]}

private def SuccessorTools.install (tools : SuccessorTools) (file : System.FilePath)
    (config : Json) (flag : String) : IO Unit := do
  let reply ← tools.command file config flag
  check (reply.exitCode == 0) s!"failed {flag}: {reply.stderr}"

-- Start a fresh coordinator with only the static settings and the original
-- cursor. The third turn must use the selected mode after two earlier turns.
private def SuccessorTools.poll (tools : SuccessorTools) (directory : System.FilePath)
    (config : Json) (repair : Bool) : IO Unit := do
  let fresh := directory / "fresh"
  IO.FS.createDir fresh
  let file := fresh / "config.json"
  let once := fun cfg => tools.command file cfg "--visit-roster"
  let ledger := (Hydra.Sql.Postgres.Service.mk tools.psql tools.services "ledger").transaction
  let revision := ledger "SELECT revision FROM hydra_resource_reserved.trigger_cursor" true
  let other := Json.mkObj [("repair", toJson (!repair)), ("autoSelect", toJson false), ("autoSettle", toJson false)]
  let mode := "managedSuccessorPolicy"
  if !repair then
    let route ← IO.ofExcept (config.getObjVal? "managedSuccessor")
    let changed := route.setObjVal! "authority" (toJson ("hydra-journal-v1:" ++ Hydra.Sql.encodeBlob (← IO.getRandomBytes 32)))
    for bad in #[config.setObjVal! mode .null, config.setObjVal! mode "automatic",
        config.setObjVal! "managedSuccessorPolling" "visit",
        config.setObjVal! "managedSuccessor" changed, .obj ((← IO.ofExcept config.getObj?).erase mode)] do
      let refused ← once bad
      check (refused.exitCode != 0 && refused.stdout.isEmpty) "invalid mode advanced"
  let mixed ← once (config.setObjVal! mode other)
  check (mixed.exitCode != 0 && mixed.stdout.isEmpty && (← revision) == "0") "mixed roster mode"
  for n in [1, 2] do
    let result ← once config
    check (result.stdout.contains s!"invocation {n} advanced") s!"lost preceding turn: {result.stderr}"
    if n == 1 && !repair then
      check (result.stdout.endsWith "pending\n" && !result.stdout.contains "matched") "cancelled grant dispatched"
  let client := if repair then tools.pause else tools.psql
  let process ← IO.Process.spawn {
    cmd := tools.cli, args := #[client, "--poll-roster", file.toString],
    stdout := .piped, stderr := .piped}
  try
    eventually (do return (← revision) == "3" || (← process.tryWait).isSome) "poller missed successor"
  finally
    if (← process.tryWait).isNone then process.kill (force := false)
    try
      eventually (do return (← process.tryWait).isSome) "poller ignored termination"
    finally
      if (← process.tryWait).isNone then process.kill
  let status ← process.wait
  let output ← process.stdout.readToEnd
  let errors ← process.stderr.readToEnd
  let expected := if repair then "invocation 3 advanced\n"
    else "successor prefix matched\ninvocation 3 advanced\npending\n"
  check (status == 0 && output == expected && (← revision) == "3")
    s!"unexpected restarted poller: {status} {output}{errors}"
  if repair then
    check (errors.contains "visit failed (advanced)" &&
      (← (System.FilePath.mk (tools.services ++ ".registration")).pathExists))
      s!"lost registration reply did not reach the poller: {errors}"
    IO.println "Interrupted the poller after registration on the cancelled successor"
  else IO.println "Reopened the successor roster and matched the active prefix"

private def SuccessorTools.invoke (tools : SuccessorTools) (directory : System.FilePath)
    (client : String) : IO IO.Process.Output :=
  IO.Process.output {cmd := tools.cli, args := #[client, "--visit-managed-successors",
    (directory / "client.json").toString, (directory / "instructions.json").toString]}

private def SuccessorTools.stable (tools : SuccessorTools) (held := "5") : IO String := do
  let tx := fun name => (Hydra.Sql.Postgres.Service.mk tools.psql tools.services name).transaction
  let ledger := tx "ledger"
  let children := tx "managed"
  check ((← children "SELECT count(*) FROM hydra_realization_registration.bindings" true) == "0" &&
    (← children "SELECT count(*) FROM hydra_resource_reserved.proposal_enrollment" true) == "0" &&
    (← ledger "SELECT count(*) FROM hydra_resource_reserved.slot_grants WHERE held" true) == held)
    "successor service registered a child or lost a hold"
  ledger "SELECT json_build_array(
    (SELECT json_agg(h ORDER BY id) FROM hydra_resource_reserved.held_cursor h),
    (SELECT json_agg(t ORDER BY id) FROM hydra_resource_reserved.trigger_cursor t),
    (SELECT json_agg(r ORDER BY request_id,operation) FROM hydra_resource_reserved.report_cursor r),
    (SELECT json_agg(s ORDER BY request_id) FROM hydra_resource_reserved.report_successors s),
    (SELECT json_agg(g ORDER BY request_id,operation) FROM hydra_resource_reserved.slot_grants g))" true

private def SuccessorTools.reserve (tools : SuccessorTools) (directory : System.FilePath)
    (client : String) (config manifest : Json) : IO IO.Process.Output := do
  let file := directory / "operator.json"
  let intent := directory / "reservation.json"
  IO.FS.writeFile file config.compress
  IO.FS.writeFile intent manifest.compress
  IO.Process.output {cmd := tools.cli, args := #[client, "--reserve-managed-successors", file.toString,
    intent.toString]}

private def SuccessorTools.replay (tools : SuccessorTools) (directory : System.FilePath)
    (config manifest : Json) (before : String) : IO Unit := do
  let result ← tools.reserve directory tools.psql config manifest
  check (result.exitCode == 0 && result.stdout == "invocation 1 recorded\ninvocation 3 recorded\n" &&
    (← tools.stable) == before) s!"changed reservation on retry: {result.stdout}{result.stderr}"

private def SuccessorTools.provision (tools : SuccessorTools) (directory : System.FilePath)
    (config manifest a b : Json) : IO Unit := do
  let route ← IO.ofExcept (config.getObjVal? "managedSuccessor")
  let offline := config.setObjVal! "managedSuccessor" (route.setObjVal! "port" (toJson (← freePort).toNat))
  let file := directory / "operator.json"
  let install := fun cfg => do
    IO.FS.writeFile file (Json.compress cfg)
    IO.Process.output {cmd := tools.cli, args := #[tools.psql, "--install-managed-successors", file.toString]}
  let same := route.setObjVal! "authority" (← IO.ofExcept (manifest.getObjVal? "originalAuthority"))
  check ((← install (config.setObjVal! "managedSuccessor" same)).exitCode != 0) "accepted original authority"
  let init ← install offline
  check (init.exitCode == 0 && init.stdout == "installed\n" && (← install offline).exitCode != 0)
    s!"unexpected successor migration: {init.stdout}{init.stderr}"
  let before ← tools.stable "3"
  let missing ← IO.Process.output {cmd := tools.cli, args := #[tools.psql, "--reserve-managed-successors", file.toString]}
  check (missing.exitCode != 0 && missing.stderr.contains "usage:") "missing reservation file fell through"
  let requests := manifest.setObjVal! "action" "reserve-managed-successors"
  let reserve := tools.reserve directory tools.psql
  for malformed in #[manifest, requests.setObjVal! "jobset" "another",
      requests.setObjVal! "entries" (.arr #[a, a]),
      requests.setObjVal! "entries" (.arr #[a, b.setObjVal! "frontier" (toJson (257 : Nat))])] do
    let rejected ← reserve config malformed
    check (rejected.exitCode != 0 && rejected.stdout.isEmpty) "accepted crossed reservation"
  let crossed ← reserve config (requests.setObjVal! "entries" (.arr #[a.setObjVal! "request" "3"]))
  check (crossed.exitCode != 0 && crossed.stdout == "invocation 3 unconfirmed\n") "reserved crossed trigger"
  let refused ← reserve offline requests
  check (refused.exitCode != 0 && refused.stdout == "invocation 1 unconfirmed\ninvocation 3 unconfirmed\n" &&
    (← tools.stable "3") == before) "reserved without proving freshness or changed predecessor"
  let lost ← tools.reserve directory tools.pause config requests
  check (lost.exitCode != 0 && lost.stdout == "invocation 1 unconfirmed\ninvocation 3 recorded\n" &&
    (← (System.FilePath.mk (tools.services ++ ".granted")).pathExists))
    s!"failed reply-loss injection: {lost.stdout}{lost.stderr}"
  let both ← tools.stable
  for changed in #[a.setObjVal! "nextOperation" "12",
      a.setObjVal! "nextToken" (toJson (Array.replicate 32 (1 : Nat)))] do
    let wrong ← reserve config (requests.setObjVal! "entries" (.arr #[changed]))
    check (wrong.exitCode != 0 && wrong.stdout == "invocation 1 unconfirmed\n") "recovered a different successor"
  tools.replay directory offline requests both
  IO.println "Reserved two successors and recovered the lost grant reply with the new journal offline"

private def SuccessorTools.restart (tools : SuccessorTools) (sqlite directory evaluator : System.FilePath)
    (exe : String) : IO Unit := do
  let before ← IO.FS.readFile (directory / "baseline")
  let config ← IO.ofExcept (Json.parse (← IO.FS.readFile (directory / "operator.json")))
  let requests ← IO.ofExcept (Json.parse (← IO.FS.readFile (directory / "reservation.json")))
  tools.replay directory config requests before
  serve false sqlite (directory / "replacement") evaluator exe (sourceDirectory := some directory) fun id address => do
    let file := directory / "client.json"
    let cfg ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
    let route ← IO.ofExcept (cfg.getObjVal? "managedSuccessor")
    check ((← IO.ofExcept (route.getObjValAs? String "authority")) == id.val) "changed replacement journal"
    IO.FS.writeFile file (cfg.setObjVal! "managedSuccessor" (route.setObjVal! "port" (toJson address.port.toNat))).compress
    let resumed ← tools.invoke directory tools.psql
    check (resumed.exitCode != 0 && resumed.stdout == "invocation 1 skipped\ninvocation 3 matched\n" &&
      (← tools.stable) == before) s!"restart changed the recorded successor: {resumed.stdout}{resumed.stderr}"
    for name in ["operator.json", "reservation.json", "instructions.json"] do
      IO.FS.removeFile (directory / name)
    let restarted ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
    tools.poll directory restarted false
    discard tools.stable
    IO.println "Replayed the successor roster after PostgreSQL and evaluator restart"

open NamedEvaluationMaterialization.Postgres NamedEvaluationMaterialization.Postgres.ManagedWarm in
private def successorService (tools : SuccessorTools) (link : Link) (first last : Scheduled.Trigger)
    (original : JournalAuthority.Id) (placement : EvaluationEnrollment.Placement)
    (sqlite directory evaluator : System.FilePath) (exe : String) : IO Unit := do
  let e := link.evaluator
  let d := link.destination
  let ledger := e.writer
  serve true sqlite (directory / "replacement") evaluator exe (sourceDirectory := some directory) fun id address => do
    let route := Protected.grpc id placement.claimant address
    let entry := fun (trigger : Scheduled.Trigger) (op : UInt64) => do
      let token ← IO.getRandomBytes 32
      return Json.mkObj [("trigger", toJson (String.fromUTF8! trigger.token)),
        ("request", toJson trigger.run.attempt.invocation), ("generation", toJson trigger.run.attempt.number),
        ("frontier", toJson (2 : Nat)), ("nextAttempt", "1"),
        ("nextOperation", toJson op), ("nextToken", toJson (token.data.map UInt8.toNat))]
    let a ← entry first 11
    let b ← entry last 12
    let config ← tools.config link placement id address.port.toNat "visit"
    let base := Json.obj ((← IO.ofExcept config.getObj?).erase "managedSuccessor")
    tools.install (directory / "client.json") config "--install-roster"
    let manifest := Json.mkObj [("action", "visit-managed-successors"), ("project", "project"),
      ("jobset", "scheduled"), ("evaluatorHistory", toJson e.config.pin.identity),
      ("destinationHistory", toJson d.config.pin.identity), ("originalAuthority", toJson original.val),
      ("successorAuthority", toJson id.val), ("claimant", toJson placement.claimant),
      ("operation", toJson placement.operation), ("entries", .arr #[a, b])]
    let client := directory / "client.json"
    let instructions := directory / "instructions.json"
    let run := fun (cfg requests : Json) => do
      IO.FS.writeFile client cfg.compress
      IO.FS.writeFile instructions requests.compress
      tools.invoke directory tools.psql
    let denied := fun cfg requests => do
      let r ← run cfg requests
      check (r.exitCode != 0 && r.stdout.isEmpty) s!"invalid manifest: {r.stdout}{r.stderr}"
    let missing ← IO.Process.output {cmd := tools.cli, args := #[tools.psql, "--visit-managed-successors", client.toString]}
    check (missing.exitCode != 0 && missing.stderr.contains "usage:") "missing instruction file fell through"
    tools.provision directory config manifest a b
    let producer := fun trigger => do
      let (call, _) ← Scheduled.proposalAt link trigger original placement.claimant
      let c := e.config
      let view ← ResourceReservedPostgres.Decision.read (Early.ledger e.source ledger c) c.pin c.pool c.limits call
      let some winner := view.winner | throw (IO.userError "missing successor")
      check (winner.held && winner.row.assignment == 1 && view.charged == some true) "missing original or successor hold"
      IO.ofExcept (NamedCapacity.interpret winner.row.call.request.descriptor)
    let work ← producer first
    let other ← producer last
    denied config (manifest.setObjVal! "action" "reserve-managed-successors")
    let before ← tools.stable
    denied base manifest
    denied config (manifest.setObjVal! "operation" "9")
    denied config (manifest.setObjVal! "successorAuthority" (toJson original.val))
    for wrong in #[a, b.setObjVal! "nextToken" (← IO.ofExcept (a.getObjVal? "nextToken")),
        b.setObjVal! "nextAttempt" "18446744073709551616", b.setObjVal! "frontier" (toJson (257 : Nat))] do
      denied config (manifest.setObjVal! "entries" (.arr #[a, wrong]))
    let crossed ← run config (manifest.setObjVal! "entries" (.arr #[a.setObjVal! "nextOperation" "12"]))
    check (crossed.exitCode != 0 && crossed.stdout == "invocation 1 skipped\n") "crossed operation reached Start"
    let someToken := a.setObjVal! "nextToken" (toJson (Array.replicate 32 (1 : Nat)))
    let absent ← run config (manifest.setObjVal! "entries" (.arr #[someToken]))
    check (absent.exitCode != 0 && absent.stdout == "invocation 1 skipped\n") "changed token reached Start"
    IO.FS.writeFile instructions (manifest.setObjVal! "entries" (.arr #[a])).compress
    IO.FS.writeFile (tools.services ++ ".hide") "ready"
    let hidden ← tools.invoke directory tools.pause
    IO.FS.removeFile (tools.services ++ ".hide")
    check (hidden.exitCode != 0 && hidden.stdout == "invocation 1 skipped\n") "missing transfer reached Start"
    for producer in [work, other] do
      let .unknown ← route.reader.reader.readPage producer.attempt 0 1 | throw (IO.userError "premature Start")
    let mixed ← run config (manifest.setObjVal! "entries" (.arr #[a.setObjVal! "frontier" (toJson (1 : Nat)), b]))
    check (mixed.exitCode != 0 && mixed.stdout.startsWith "invocation 1 unconfirmed\ninvocation 3 " &&
      (mixed.stdout.endsWith "deferred\n" || mixed.stdout.endsWith "matched\n"))
      s!"unavailable first instruction blocked the second: {mixed.stdout}{mixed.stderr}"
    let initial ← run config manifest
    check (initial.exitCode == 0) s!"successor command failed: {initial.stdout}{initial.stderr}"
    IO.FS.writeFile (directory / "release.nix") "ready"
    for producer in [work, other] do
      eventually (do
        let .ok page ← Remote.pollFresh (IetsJournal.reader route.reader.reader)
            producer.attempt producer.source 2 none 1 | return false
        return page.reports.size == 1 && page.terminal.isSome) "expected a sealed replacement suffix"
    -- Hold the first client's final dispatch reply while another process
    -- retries the same producer. The interrupted comparison remains uncertain.
    IO.FS.writeFile instructions (manifest.setObjVal! "entries" (.arr #[a])).compress
    let firstClient ← IO.asTask (prio := .dedicated) (tools.invoke directory tools.pause)
    try
      eventually (System.FilePath.mk (tools.services ++ ".paused")).pathExists "missing dispatch pause"
      let peer ← tools.invoke directory tools.psql
      check (peer.exitCode == 0 && peer.stdout == "invocation 1 matched\n" &&
        !(← IO.hasFinished firstClient)) s!"peer failed to overlap: {peer.stderr}"
    finally IO.FS.writeFile (tools.services ++ ".resume") "ready"
    let interrupted ← IO.ofExcept (← IO.wait firstClient)
    check (interrupted.exitCode != 0 && interrupted.stdout == "invocation 1 unconfirmed\n" &&
      (← (System.FilePath.mk (tools.services ++ ".dropped")).pathExists))
      "lost dispatch comparison returned a match"
    let store ← ResourceReservedPostgres.reopen ledger e.config.pool e.config.limits e.config.pin.identity
    let .committed ← store.authority.resolve ⟨first.run.attempt.invocation, 0⟩ placement.claimant 1 .cancelled
      | throw (IO.userError "missing successor cancellation")
    IO.FS.writeFile instructions manifest.compress
    check ((← tools.stable) == before) "successor visits moved cursors or changed holds"
    IO.FS.writeFile (directory / "baseline") before
    IO.println "Overlapping installed successor visitors preserved both histories across dispatch reply loss"

open NamedEvaluationMaterialization.Postgres NamedEvaluationMaterialization.Postgres.ManagedWarm in
private def replacePrefix (link : Link) (trigger : Scheduled.Trigger)
    {id : JournalAuthority.Id} (endpoint : Protected Hydra.Evaluator.Grpc.Start.Error id)
    (sqlite directory : System.FilePath) (advance : IO Unit) : IO Unit := do
  Successor.install link
  let ledger := link.evaluator.writer
  let c := link.evaluator.config
  let store ← ResourceReservedPostgres.reopen ledger c.pool c.limits c.pin.identity
  let path := directory / "successor.sqlite"
  let target ← JournalAuthority.SQLite.provision sqlite path
  let route : Protected Unit target :=
    ⟨endpoint.claimant, fun _ _ _ => throw (IO.userError "unexpected Start"),
      ← SQLiteJournal.openReader sqlite path target, fun _ => throw (IO.userError "unexpected prelaunch")⟩
  let intent : Successor.Intent := ⟨trigger, id, 1, 1, 11, ← IO.getRandomBytes 32⟩
  let reserve := fun writer i => Successor.reserve {link with evaluator.writer := writer} i route
  rejectPage (Successor.reserve link intent endpoint)
  rejectPage (reserve ledger {intent with attempt := 0})
  let table := "hydra_resource_reserved.report_successors"
  let count := ledger s!"SELECT count(*) FROM {table}" true
  let fail := fun (action : IO Successor.Receipt) (why : String) => do
    let .error (.userError reason) ← action.toBaseIO | throw (IO.userError "unexpected reservation")
    check (reason.contains why && (← count) == "0") s!"expected {why}, got {reason}"
  let racing : Hydra.Sql.Postgres.Transaction := fun sql ro => do
    if sql.contains "DO $eligible$" then advance
    ledger sql ro
  fail (reserve racing intent) "ineligible predecessor"
  let intent := {intent with frontier := 2}
  let change := fun (stmt : String) => fun sql ro =>
    ledger (if sql.contains "DO $eligible$" then stmt ++ sql else sql) ro
  let key := s!"request_id = {trigger.run.attempt.invocation} AND generation = {trigger.run.attempt.number}"
  let holds := s!"hydra_resource_reserved.slot_grants WHERE {key}"
  fail (reserve (change s!"UPDATE hydra_resource_reserved.slot_grants SET held=false WHERE {key};") intent)
    "ineligible predecessor"
  fail (reserve (change s!"UPDATE hydra_resource_reserved.recoverable_requests SET state='cancelled' WHERE {key};") intent)
    "inactive predecessor"
  fail (reserve (change s!"UPDATE hydra_resource_reserved.report_cursor SET pending=decode('00','hex') WHERE {key};") intent)
    "ineligible predecessor"
  fail (reserve (change s!"CREATE FUNCTION public.deny() RETURNS trigger LANGUAGE plpgsql AS $$
    BEGIN RAISE EXCEPTION 'blocked receipt'; END $$;
    CREATE TRIGGER deny BEFORE INSERT ON {table} FOR EACH ROW EXECUTE FUNCTION public.deny();") intent)
    "blocked receipt"
  check ((← ledger s!"SELECT count(*) FROM {holds} AND held" true) == "1") "leaked a second charge"
  let extra : Key := ⟨99, 0⟩
  store.authority.reserve extra
  let dummy ← IO.ofExcept (Binding.encode ⟨"busy", #[⟨"cpu", 1⟩]⟩)
  let .grant (.recorded (.granted 0)) ← store.authority.grant extra 1 ⟨4, none, dummy⟩
    | throw (IO.userError "could not occupy spare capacity")
  fail (reserve ledger intent) "successor reservation refused"
  check (← store.authority.release extra 0) "missing spare capacity"
  let lose : Hydra.Sql.Postgres.Transaction := fun sql ro => do
    let answer ← ledger sql ro
    if sql.contains "DO $eligible$" then throw (IO.userError "lost successor reply")
    return answer
  let .error (.userError "lost successor reply") ← (reserve lose intent).toBaseIO
    | throw (IO.userError "missing lost successor reply")
  check ((← count) == "1" && (← ledger s!"SELECT count(*) FROM {holds} AND held" true) == "2")
    "lost receipt or either charge"
  -- A raw grant, even identical, cannot stand in for the transfer receipt.
  let hidden : Hydra.Sql.Postgres.Transaction := fun sql ro => do
    if sql.contains s!"SELECT EXISTS (SELECT FROM {table}" then return "f"
    ledger sql ro
  rejectPage (reserve hidden intent)
  let saved ← reserve ledger intent
  let work ← IO.ofExcept (NamedCapacity.interpret saved.successor.request.descriptor)
  let original ← IO.ofExcept saved.original.work
  check (saved.retained.attempt == original.attempt && saved.retained.source == original.source &&
    saved.retained.reports.size == 2 && work.authority == target.val &&
    work.attempt.number == intent.attempt && work.operation == intent.token &&
    work.profileBinding == original.profileBinding && saved.successor.request.expected == some 0)
    "wrong successor or reattributed prefix"
  rejectPage (reserve ledger {intent with token := ← IO.getRandomBytes 32})
  rejectPage advance
  let scope := Successor.checkpoint link
  let marker : NamedEvaluationMaterialization.Checkpoint.Page :=
    ⟨original.attempt, original.source, 2, #[], some ⟨2, .completed⟩⟩
  let .error (.userError reason) ← (append ledger scope saved.original ⟨⟨2, none⟩, marker⟩).toBaseIO
    | throw (IO.userError "stale predecessor seal was accepted")
  check (reason.contains "stale report producer") s!"unexpected seal refusal: {reason}"
  let .committed ← store.authority.resolve saved.successor.key endpoint.claimant 1 .cancelled
    | throw (IO.userError "failed to retire unused successor")
  IO.FS.removeFile path
  let repeated ← reserve ledger intent
  check (saved.retained.reports.map (·.report.2) == repeated.retained.reports.map (·.report.2) && saved.successor == repeated.successor &&
    (← store.authority.dispatch saved.successor.key).isNone && (← count) == "1")
    "historical recovery reauthorized a cancelled grant"
  IO.println "Reserved a successor with both charges and recovered the exact predecessor reports"

open NamedEvaluationMaterialization.Postgres NamedEvaluationMaterialization.Postgres.ManagedWarm in
private def acceptedSuccessor (link : Link) (intent : Successor.Intent) {id : JournalAuthority.Id}
    (route : Protected Hydra.Evaluator.Grpc.Start.Error id) (row : Successor.Row link intent route.claimant) :
    IO Unit := do
  let render := NamedPlacement.encodeOffer link.destination.config.limits
  let l := link.evaluator
  let interrupt : Hydra.Sql.Postgres.Transaction := fun sql ro => do
    let reply ← l.writer sql ro
    if sql.contains "INSERT INTO hydra_resource_reserved.successor_selection" then
      throw (IO.userError "lost selection reply")
    return reply
  let .error (.userError "lost selection reply") ←
      (Successor.Selection.accept {link with evaluator.writer := interrupt} render intent route row).toBaseIO
    | throw (IO.userError "selection did not reach commit")
  check (← Successor.Selection.accept link render intent route row) "exact selection replay failed"
  let ticket ← l.writer "SELECT encode(ticket,'hex') FROM hydra_resource_reserved.successor_selection" true
  let some bytes := Hydra.Sql.decodeBlob ticket | throw (IO.userError "missing unique selection")
  let grant ← Reconcile.originalGrant link intent.trigger intent.original route.claimant
  let decode := Successor.Selection.decode link render intent.trigger grant
  let saved ← IO.ofExcept (decode bytes)
  check (saved.suffix.terminal.isNone && saved.suffix.start == intent.frontier &&
    saved.selection.producer.origin.attempt == saved.suffix.attempt &&
    saved.selection.registered.origin.attempt == saved.receipt.retained.attempt &&
    saved.selection.registered.evidence == saved.selection.producer.evidence)
    "early selection lost producer attribution"
  check ((decode (bytes ++ " ".toUTF8)).toOption.isNone) "noncanonical ticket accepted"

open NamedEvaluationMaterialization.Postgres NamedEvaluationMaterialization.Postgres.ManagedWarm in
private def readSuccessor (link : Link) (intent : Successor.Intent) (claimant : UInt64) :=
  let e := link.evaluator
  let d := link.destination
  let reader : ScheduledObservation.Reader :=
    ⟨⟨(e.source · true), (e.writer · true), e.config⟩, ⟨(d.source · true), (d.writer · true), d.config⟩,
      intent.original, claimant, link.route, link.rule, NamedPlacement.encodeOffer d.config.limits⟩
  Successor.Observation.inspect reader intent.trigger

open NamedEvaluationMaterialization.Postgres NamedEvaluationMaterialization.Postgres.ManagedWarm
  Hydra.Web.Jobsets in
private def repairSuccessor (link : Link) (intent : Successor.Intent) (id : JournalAuthority.Id)
    (claimant : UInt64) (saved : Successor.Receipt) : IO Unit := do
  let d := link.destination
  let render := NamedPlacement.encodeOffer d.config.limits
  let recover := fun l i => Successor.Selection.repair l render i id claimant
  let recoverDiscovered := fun l => do
    let placement : EvaluationEnrollment.Placement := ⟨"eval", 3, claimant, #[⟨"cpu", 1⟩]⟩
    let some found ← Successor.discover link intent.trigger.scope placement intent.original id intent.trigger.token
      | throw (IO.userError "lost transfer during delivery")
    check (!found.active && found.receipt.successor == saved.successor &&
      found.intent.token == intent.token && found.intent.operation == intent.operation &&
      found.receipt.retained.reports.map (·.report.2) == saved.retained.reports.map (·.report.2))
      "discovery lost the cancelled producer after registration"
    recover l found.intent
  rejectPage (recover link {intent with operation := intent.operation + 1})
  rejectPage (recover link {intent with frontier := intent.frontier + 1})
  rejectPage (recover link {intent with trigger.token := ← IO.getRandomBytes 32})
  let lose (write : Hydra.Sql.Postgres.Transaction) (needle : String) : Hydra.Sql.Postgres.Transaction := fun sql ro => do
    let answer ← write sql ro
    if sql.contains needle then throw (IO.userError "interrupted successor delivery")
    return answer
  let some (_, none) ← readSuccessor link intent claimant
    | throw (IO.userError "partial registration became a successful delivery")
  for (attempt, completed) in [
      ({link with destination.writer := lose d.writer "INSERT INTO hydra_resource_reserved.proposal_enrollment"}, false),
      ({link with evaluator.writer := lose link.evaluator.writer "INSERT INTO hydra_resource_reserved.successor_delivery"}, true)] do
    let .error (.userError "interrupted successor delivery") ← (recoverDiscovered attempt).toBaseIO
      | throw (IO.userError "successor delivery missed interruption")
    let some (_, found) ← readSuccessor link intent claimant
      | throw (IO.userError "lost accepted ticket")
    check (found.isSome == completed)
      "unexpected successor snapshot"
  let (item, child) ← recoverDiscovered link
  let registered := PostgresRealizationRegistration.byAttemptUsing (PostgresAdmission.Identity.read d.source d.config)
  let work ← IO.ofExcept (NamedCapacity.interpret saved.successor.request.descriptor)
  check (item.origin.attempt == saved.retained.attempt && item.ordinal == intent.frontier &&
    (← registered work.attempt).isEmpty &&
    decide ((← registered saved.retained.attempt) = #[(item, child.key)])) "successor rekeyed the citation"
  let some (producer, some (observed, call)) ← readSuccessor link intent claimant
    | throw (IO.userError "missing confirmed successor child")
  check (producer.authority == id.val && producer.operation == intent.operation &&
    producer.attempt == work.attempt && producer.source == work.source && producer.assignment == 1 &&
    decide (observed = item ∧ call = child)) "changed observed child or physical producer"
  let registry ← Scheduled.registry link.evaluator
  let some run ← DurableReceipt.lookup registry.lookup ("project", "scheduled") "fast"
    | throw (IO.userError "missing logical producer")
  let cited := fun (p : Successor.Observation.Producer) =>
    NamedQueue.citedReportAt run p.authority p.operation p.assignment p.attempt p.source observed
  discard <| IO.ofExcept (cited producer)
  for crossed in [{producer with authority := intent.original.val},
      {producer with operation := saved.original.call.operation}, {producer with assignment := 0},
      {producer with attempt := run.attempt}, {producer with source := run.binding.producer.reportSource}] do
    check (cited crossed).toOption.isNone "crossed physical citation"
  let grant : NamedQueue.EvaluationGrant := ⟨producer.authority, producer.operation, producer.assignment⟩
  let some (_, rows, .error (.userError "The retained evaluator authority is unavailable")) ←
      RemoteEvaluator.inspect #[⟨intent.original.val, "127.0.0.1", 1, none⟩]
        (fun _ => pure (some (grant, #[(observed, child.key)]))) run
    | throw (IO.userError "old listener served successor journal")
  check (rows.size == 1) "unavailable evaluator hid the delivered child"
  rejectPage (readSuccessor link {intent with trigger.token := ← IO.getRandomBytes 32} claimant)
  let hiddenChild : Hydra.Sql.Postgres.Transaction := fun sql ro => do
    if sql.contains "FROM hydra_realization_registration.bindings WHERE invocation" then return ""
    if sql.contains "register_intent(" then throw (IO.userError "unexpected registration")
    d.source sql ro
  let .error (.userError "missing delivered child") ←
      (recover {link with destination.source := hiddenChild} intent).toBaseIO
    | throw (IO.userError "lost registration was recreated")
  let hidden : Hydra.Sql.Postgres.Transaction := fun sql ro => do
    if sql.contains "SELECT coalesce((SELECT encode(evidence,'hex')" then return "absent"
    if sql.contains "INSERT INTO hydra_resource_reserved.proposal_enrollment" then
      throw (IO.userError "unexpected reenrollment")
    d.writer sql ro
  let .error (.userError "missing original managed enrollment") ←
      (recover {link with destination.writer := hidden} intent).toBaseIO
    | throw (IO.userError "lost enrollment was recreated")
  rejectPage (readSuccessor {link with destination.source := hiddenChild} intent claimant)
  rejectPage (readSuccessor {link with destination.writer := hidden} intent claimant)
  check (decide ((← recover link intent) = (item, child))) "changed recovered child"

-- Keep the original profile (including its absolute source path) on a
-- second protected journal. The second listener cannot inherit its answers.
open NamedEvaluationMaterialization.Postgres NamedEvaluationMaterialization.Postgres.ManagedWarm in
private def visitSuccessor (tools : SuccessorTools) (link : Link) (trigger : Scheduled.Trigger)
    {id : JournalAuthority.Id} (old : Protected Hydra.Evaluator.Grpc.Start.Error id)
    (sqlite directory evaluator : System.FilePath) (exe : String) : IO Unit := do
  Successor.install link
  let e := link.evaluator
  let c := e.config
  let tx := Early.ledger e.source e.writer c
  let store ← ResourceReservedPostgres.reopen tx c.pool c.limits c.pin.identity
  let intent : Successor.Intent := ⟨trigger, id, 2, 1, 11, ← IO.getRandomBytes 32⟩
  serve true sqlite (directory / "successor") evaluator exe (sourceDirectory := some directory) fun target address => do
    let remote := Protected.grpc target old.claimant address
    let placement : EvaluationEnrollment.Placement := ⟨"eval", 3, remote.claimant, #[⟨"cpu", 1⟩]⟩
    let config ← tools.config link placement target (← freePort).toNat "visit-and-repair"
    tools.install (directory / "client.json") config "--install-managed-successor-selection"
    tools.install (directory / "client.json") config "--install-roster"
    let saved ← Successor.reserve link intent remote
    let work ← IO.ofExcept (NamedCapacity.interpret saved.successor.request.descriptor)
    let role : HeldRound.Role := .evaluation lastEvaluation #[(id.val, toString remote.claimant)]
    let cursor ← HeldRound.Postgres.Cursor.openSource tx ⟨role, c.pin, c.pool, c.limits, .ordinary⟩ 8
    let (rows, _) ← cursor.read none
    let some row := rows.find? (·.call == saved.successor)
      | throw (IO.userError "missing held successor")
    let starts ← IO.mkRef 0
    let counted := {remote with start := fun req binding token => do
      starts.modify (· + 1)
      remote.start req binding token}
    let skip := fun (action : IO Successor.Visit) => do
      let .skipped ← action | throw (IO.userError "expected successor deferral")
    let visit := Successor.visit link intent counted
    skip (visit {row with assignment := 0})
    skip (visit {row with call.operation := 12})
    skip (visit {row with call.request.descriptor := saved.original.call.request.descriptor})
    rejectPage (Successor.visit link intent old ⟨row.call, row.assignment⟩)
    let hidden : Hydra.Sql.Postgres.Transaction := fun sql ro => do
      if sql.contains "SELECT EXISTS (SELECT FROM hydra_resource_reserved.report_successors" then return "f"
      e.writer sql ro
    skip (Successor.visit {link with evaluator.writer := hidden} intent counted row)
    check ((← starts.get) == 0) "an unconfirmed successor reached Start"
    let lose := {counted with start := fun req binding token => do
      let .ok answer ← counted.start req binding token | throw (IO.userError "failed fresh successor")
      check (answer.value == .admitted) "unexpected existing successor"
      throw (IO.userError "lost successor Start")}
    let .error (.userError "lost successor Start") ← (Successor.visit link intent lose row).toBaseIO
      | throw (IO.userError "expected interruption after a fresh Begin")
    let read := Remote.pollFresh (IetsJournal.reader remote.reader.reader) work.attempt work.source 2 none 1
    eventually (do
      let .ok page ← read | return false
      return page.reports.size == 1 && page.terminal.isNone) "missing live successor suffix"
    let .matched result ← visit row | throw (IO.userError "missing compared prefix")
    let page := result.confirmed.page
    check (result.admission == .existing && page.attempt == work.attempt && page.source == work.source &&
      page.attempt != saved.retained.attempt && page.source != saved.retained.source &&
      page.start == 0 && page.reports.size == 2 &&
      page.reports.map (fun r => (r.ordinal, r.report.2)) == saved.retained.reports.map (fun r => (r.ordinal, r.report.2)))
      "successor replay crossed a producer or consumed the next report"
    let d := link.destination
    let registered := PostgresRealizationRegistration.byAttemptUsing (PostgresAdmission.Identity.read d.source d.config)
    let holds := store.authority.held
    check ((← holds).contains (row.call.key, 0) && (← holds).contains (row.call.key, 1) &&
      (← registered page.attempt).isEmpty && (← registered saved.retained.attempt).isEmpty)
      "prefix comparison released a hold or registered a child"
    acceptedSuccessor link intent remote row
    let some (producer, none) ← readSuccessor link intent remote.claimant
      | throw (IO.userError "unconfirmed successor delivery became visible")
    check (producer.authority == target.val && producer.assignment == 1) "changed pending producer"
    let cancel := {counted with start := fun req binding token => do
      let answer ← counted.start req binding token
      let .committed ← store.authority.resolve row.call.key old.claimant 1 .cancelled
        | throw (IO.userError "failed to invalidate a live successor")
      return answer}
    skip (Successor.visit link intent cancel row)
    skip (visit row)
    check ((← starts.get) == 3 && (← holds).contains (row.call.key, 1)) "cancelled successor started or released"
    IO.FS.writeFile (directory / "release.nix") "ready"
    eventually (do
      let .ok page ← read | return false
      return page.terminal.isSome) "successor did not finish"
    let .ok final ← read | throw (IO.userError "missing successor terminal")
    let some ⟨_, .commandFailed 73 _⟩ := final.terminal
      | throw (IO.userError "open report concealed the failed evaluator")
    let children := d.source "SELECT count(*) FROM hydra_realization_registration.bindings" true
    let enrolled := d.writer "SELECT count(*) FROM hydra_resource_reserved.proposal_enrollment" true
    let delivered := e.writer "SELECT count(*) FROM hydra_resource_reserved.successor_delivery" true
    check ((← children) == "0" && (← enrolled) == "0" && (← delivered) == "0") "premature child"
    tools.poll directory config true
    check ((← children) == "1" && (← enrolled) == "0" && (← delivered) == "0") "lost interruption cut"
    repairSuccessor link intent target remote.claimant saved
    for n in [1, 2, 3] do
      let reply ← tools.command (directory / "client.json") config "--visit-roster"
      check (reply.stdout.contains s!"invocation {n} advanced") "lost repair traversal"
      if n == 3 then
        check (reply.exitCode == 0 && reply.stdout.endsWith "transferred\n" &&
          (← children) == "1" && (← enrolled) == "1" && (← delivered) == "1")
          s!"did not confirm completed repair: {reply.stdout}{reply.stderr}"
    check ((← store.authority.dispatch row.call.key).isNone && (← holds).contains (row.call.key, 1))
      "repair redispatched or released the successor"
    -- Supply release independently. The observation itself has no release port.
    check (← store.authority.release row.call.key 1) "fixture failed to release completed command"
    let some (settled, some _) ← readSuccessor link intent remote.claimant
      | throw (IO.userError "settlement hid the delivered child")
    check (settled.source == producer.source && settled.operation == producer.operation &&
      !(← holds).contains (row.call.key, 1) && (← holds).contains (row.call.key, 0))
      "historical observation changed a hold or producer"
    IO.println "Recovered one early child after lost successor replies and a failed evaluator"

open NamedEvaluationMaterialization.Postgres NamedEvaluationMaterialization.Postgres.ManagedWarm in
private def transferGroup (link : GroupLink) (trigger : Scheduled.Trigger)
    (placement : EvaluationEnrollment.Placement) {id : JournalAuthority.Id}
    (endpoint : Protected Hydra.Evaluator.Grpc.Start.Error id) : IO Unit := do
  let render := NamedPlacement.encodeOffer link.destination.config.limits
  let inspect := fun l => ScheduledObservation.inspectGroup l render trigger.scope trigger.token placement id
  let repair := fun l => Reconcile.recoverGroup l render trigger.scope trigger.token placement id
  let wrong := {link with rule.placements := link.rule.placements.reverse}
  let crossed := {link with route.scope := link.route.history}
  let run := fun l => Reconcile.visitGroup l render trigger.scope trigger.token placement endpoint
    IetsInventoryProfile.executionDecoder (fun _ => pure false)
  let lose (tx : Hydra.Sql.Postgres.Transaction) (fragment : String) : Hydra.Sql.Postgres.Transaction := fun sql ro => do
    let answer ← tx sql ro
    if sql.contains fragment then throw (IO.userError "lost grouped reply")
    return answer
  let interrupted := fun (action : IO Unit) => do
    let .error (.userError "lost grouped reply") ← action.toBaseIO
      | throw (IO.userError "missed group interruption")
  let d := link.destination.writer
  let e := link.evaluator.writer
  let count := fun expected => do
    let n ← d "SELECT count(*) FROM hydra_resource_reserved.proposal_enrollment" true
    check (n == expected) "unexpected placement group size"
  rejectPage (run wrong)
  rejectPage (run crossed)
  rejectPage (Reconcile.groupTrigger link "other" trigger.token placement)
  rejectPage (Reconcile.groupTrigger link trigger.scope trigger.token {placement with operation := 101})
  check (← inspect link).isNone "unexpected evaluator admission"
  interrupted do
    for _ in [:100] do
      discard <| run {link with evaluator.writer := lose e "SET pending = pg_catalog.decode("}
      IO.sleep 20
  count "0"
  rejectPage (repair crossed)
  rejectPage (repair wrong)
  interrupted (repair {link with destination.writer := lose d "register_intent("})
  rejectPage (inspect link)
  interrupted (repair {link with evaluator.writer := lose e "SET pending = NULL"})
  count "0"
  rejectPage (inspect link)
  interrupted (discard <| run {link with destination.writer := lose d "INSERT INTO hydra_resource_reserved.proposal_enrollment"})
  count "2"
  let readOnly := fun (tx : Hydra.Sql.Postgres.Transaction) sql ro => do
    unless ro do throw (IO.userError "attempted write during grouped observation")
    tx sql ro
  let reader := {link with
    evaluator.source := readOnly link.evaluator.source
    evaluator.writer := readOnly e
    destination.writer := readOnly d}
  let some (g, some (item, key)) ← inspect reader | throw (IO.userError "missing grouped selection")
  check (g.assignment == 0 && item.origin.attempt == trigger.run.attempt && key.request == firstRealization)
    "crossed grouped selection"
  let peer ← IO.asTask (prio := .dedicated) (repair link)
  repair link
  IO.ofExcept (← IO.wait peer)
  count "2"
  let some (_, some saved) ← inspect reader | throw (IO.userError "missing grouped replay")
  check (decide (saved = (item, key))) "changed grouped replay"
  IO.println "checked grouped checkpoint and offline replay"

-- Use an independent pair of evaluator histories and a fresh managed
-- destination. Only an immutable registration receipt crosses these writers.
open NamedEvaluationMaterialization.Postgres NamedEvaluationMaterialization.Postgres.ManagedWarm in
def managed (target source ledger : Hydra.Sql.Postgres.Transaction) (seed : Bool)
    (sqlite directory evaluator : System.FilePath) (exe : String) (http : Option ManagedTools := none)
    (later := false) (recoveryServices : Option System.FilePath := none) (successor : Option SuccessorTools := none)
    (successorTools : Option SuccessorTools := none) (grouped := false) : IO Unit := do
  let scope := ("project", "scheduled")
  let encoded := (toJson scope).compress
  let c ← fixedIdentity target source ledger seed encoded
    (if successorTools.isSome then #[⟨"io", 1⟩, ⟨"cpu", 5⟩]
     else if recoveryServices.isSome || successor.isSome then #[⟨"io", 1⟩, ⟨"cpu", 4⟩] else limits)
  let plan : WarmPool.Postgres.Config :=
    ⟨"", String.ofList (List.replicate 64 'b'), "warm", limits, String.ofList (List.replicate 64 'c'), if grouped then #[19, 20] else #[19]⟩
  if seed then
    IO.FS.createDirAll directory
    let fleet ← WarmPool.Postgres.Managed.provision target plan
    let roles ← freshOrigin
    IO.FS.writeFile (directory / "pins") s!"{fleet.history}:{roles.evaluation}:{roles.realization}"
  let [history, evaluation, realization] := (← IO.FS.readFile (directory / "pins")).splitOn ":"
    | throw (IO.userError "missing warm pins")
  let fleet := {plan with history}
  let pool ← WarmPool.Postgres.Managed.reopen target fleet 19
  let some pin := pool.store.lineage | throw (IO.userError "missing managed history")
  let dest : Config := ⟨pin, ⟨evaluation, realization⟩, fleet.pool, limits, #[], none, none⟩
  if seed then
    discard <| PostgresJobsetRunRegistry.openWith target
    discard <| PostgresRealizationRegistration.openWith target firstRealization lastRealization
    provisionSource target dest
    provisionLedger target target dest .managedWarm
    provisionCaller target target dest .managedWarm
    provisionEnrollment target target dest .managedWarm
  serve seed sqlite directory evaluator exe fun id address => do
    let endpoint := Protected.grpc id 4 address
    let routes := #[Endpoint.bound endpoint]
    let link : Link := ⟨⟨source, ledger, c⟩, ⟨target, target, dest⟩, fleet.route 19, rule id⟩
    let second : NamedEvaluationMaterialization.Placement :=
      ⟨"other", "second", 82, 20, "ci", "local", #[⟨"cpu", 1⟩]⟩
    let group : GroupLink := ⟨link.evaluator, link.destination, ⟨fleet.wireHistory, fleet.scope⟩,
      {link.rule with placements := link.rule.placements.push second}⟩
    let render := NamedPlacement.encodeOffer dest.limits
    let visit := fun done => NamedEvaluationConsumer.Postgres.runOnce source ledger c routes
      IetsInventoryProfile.executionDecoder (fun _ => pure done) 8
    let store ← ResourceReservedPostgres.reopen ledger c.pool c.limits c.pin.identity
    if seed then
      if grouped then
        installGroup group
        rejectPage (ScheduledObservation.verifyTransfer link)
      else install link
      NamedEvaluationConsumer.Postgres.provision source ledger c routes
    if let some tools := http then
      try
        return ← managedHttp tools directory fleet link id address exe
      finally
        IO.FS.writeFile (directory / "release.nix.report") "ready"
        IO.FS.writeFile (directory / "release.nix") "ready"
    let registry ← Scheduled.registry link.evaluator
    let job : Hydra.Web.Jobsets.Jobset := {
      project := scope.1, name := scope.2, source := (profile directory).source
      selections := #[⟨link.rule.name, link.rule.output⟩] }
    let service ← Hydra.Web.Jobsets.openDurable #[job] registry fun _ => do
      unless seed do throw (IO.userError "replay resolved fresh producer inputs")
      return {profile := (profile directory).key, journalSource := (profile directory).binding exe
              authority := some id.val, operation := some (← IO.getRandomBytes 32)
              historyEpoch := some (← Hydra.Web.Jobsets.freshEpoch true)}
    let placement : EvaluationEnrollment.Placement := ⟨"eval", 3, 4, #[⟨"cpu", 1⟩]⟩
    let service := service.withField "evaluationPlacement" (toJson placement) fun json =>
      discard (EvaluationEnrollment.Schedule.decode json)
    let register := fun token => do
      let .accepted receipt replayed ← service.register scope token false
        | throw (IO.userError "missing scheduled jobset trigger")
      let some run ← registry.lookup encoded.toUTF8 token.toUTF8
        | throw (IO.userError "missing triggered run")
      check (replayed != seed && receipt.attempt == run.attempt &&
        receipt.request == run.request && receipt.binding.producer.historyEpoch.isSome)
        "changed scheduled trigger"
      return (⟨encoded, token.toUTF8, run⟩ : Scheduled.Trigger)
    let first ← register "first"
    if grouped then
      try return ← transferGroup group first placement endpoint
      finally IO.FS.writeFile (directory / "release.nix") "ready"
    let next ← register "next"
    let fast ← register "fast"
    let .conflict ← service.register scope "first" true | throw (IO.userError "changed force replayed")
    unless first.run.attempt != next.run.attempt do throw (IO.userError "duplicate invocation")
    let queries : ScheduledObservation.Reader :=
      ⟨⟨(source · true), (ledger · true), c⟩, ⟨(target · true), (target · true), dest⟩,
        id, endpoint.claimant, link.route, link.rule, render⟩
    let inspect := ScheduledObservation.inspect
    let selectedOrdinal := if later then 2 else 0
    let historical := fun trigger expected saved => do
      let some (seen, some result) ← inspect queries trigger
        | throw (IO.userError "missing scheduled history")
      check (decide (seen.call = expected) && seen.assignment == 0 && seen.authority == id.val &&
        decide (result = saved) && result.1.ordinal == selectedOrdinal) "changed scheduled history"
      -- Return the identical stored report bytes at a different ordinal.
      let altered ← IO.mkRef false
      let misplaced := fun sql => do
        let reply ← ledger sql true
        unless sql.contains ".report_rows" do return reply
        let [(ordinal, bytes)] := (← IO.ofExcept (parse reply)).rows
          | throw (IO.userError "expected original ordinal")
        let rows := toJson #[(toString (ordinal + 1), Hydra.Sql.encodeBlob bytes)]
        let #[a,b,d,_] ← IO.ofExcept (Json.parse reply >>= Json.getArr?)
          | throw (IO.userError "unexpected checkpoint")
        altered.set true
        return (Json.arr #[a,b,d,rows]).compress
      rejectPage (inspect {queries with evaluator.ledger := misplaced} trigger)
      check (← altered.get) "changed ordinal did not reach the checkpoint"
      rejectPage (inspect {queries with route.history := fleet.scope} trigger)
      rejectPage (inspect {queries with destination.ledger := (ledger · true)} trigger)
      rejectPage (inspect {queries with claimant := 99} trigger)
      let disconnected := {queries with destination.source := fun _ => throw (IO.userError "offline")}
      check (← ScheduledObservation.evaluation disconnected trigger).isSome "grant depended on destination"
      rejectPage (inspect disconnected trigger)
    let observe := fun trigger => Scheduled.observe link trigger endpoint
    if seed then
      check ((← observe first).isNone && (← inspect queries first).isNone) "invented evaluator grant"
      let altered := (← IO.ofExcept (Json.parse (String.fromUTF8! first.run.binding))).setObjVal!
        "evaluationPlacement" (toJson {placement with operation := 9})
      for wrong in [{first with token := next.token}, {first with scope := "other"},
          {first with run.request := "true".toUTF8}, {first with run.attempt := next.run.attempt},
          {first with run.binding := altered.compress.toUTF8}] do
        rejectPage (Scheduled.enroll link wrong endpoint)
        rejectPage (inspect queries wrong)
      let attempted ← IO.mkRef false
      let switched : Hydra.Sql.Postgres.Transaction := fun sql ro => do
        if sql.contains "register_run(" then
          attempted.set true
          return ← ledger sql ro
        source sql ro
      let wrong ← Scheduled.registry {link.evaluator with source := switched}
      rejectPage (wrong.ensure encoded.toUTF8 "wrong".toUTF8 first.run.request first.run.binding)
      check (← attempted.get) "registry switch did not reach Ensure"
      for trigger in [first, next, fast] do
        let call ← Scheduled.enroll link trigger endpoint
        check (call.key == ⟨trigger.run.attempt.invocation, trigger.run.attempt.number⟩ &&
          call.operation == placement.operation && (← observe trigger).isNone)
          "wrong registered key or premature evaluator grant"
      let .stopped ← runOnce source ledger c 8 "evaluation" (fun frame => pure frame.plan) (fun _ => pure ())
        | throw (IO.userError "failed scheduled admission")
      visit false
    let some g ← observe first | throw (IO.userError "missing first scheduled grant")
    let some fresh ← observe next | throw (IO.userError "missing next scheduled grant")
    let some late ← observe fast | throw (IO.userError "missing fast evaluator grant")
    let fastWork ← IO.ofExcept late.work
    let work ← IO.ofExcept g.work
    let otherWork ← IO.ofExcept fresh.work
    check (work.attempt == first.run.attempt && otherWork.attempt == next.run.attempt &&
      work.operation != otherWork.operation) "crossed producer operations"
    let child : Key := ⟨firstRealization, 0⟩
    let lookup := PostgresRealizationRegistration.byKeyUsing (read target dest) child
    let recoverChild := fun l grant key =>
      NamedEvaluationMaterialization.Postgres.ManagedWarm.recover l render grant endpoint key
    let poll := fun (work : Descriptor) sealed => do
      for _ in [:200] do
        if let .ok page ← Remote.pollFresh (IetsJournal.reader endpoint.reader.reader)
            work.attempt work.source selectedOrdinal none 1 then
          if page.reports.size == 1 && page.terminal.isSome == sealed then return page
        IO.sleep 20
      throw (IO.userError "unexpected evaluator page")
    let page ← poll work (!seed)
    let original ← IO.ofExcept (classify link render g page)
    let crossed := {link with evaluator.config.origin := ← freshOrigin}
    let other ← IO.ofExcept (classify crossed render g page)
    let proposal := fun item => do
      let o ← NamedEvaluationMaterialization.Postgres.Early.validateOffer dest link.rule item
      return (⟨child, o.operation, ⟨o.claimant, none, o.descriptor⟩⟩ : Call)
    check (decide (original ≠ other) && original.ordinal == other.ordinal &&
      decide ((← proposal original) = (← proposal other)))
      "same raw row and work did not distinguish producer histories"
    if seed then
      try
        rejectPage (deliver crossed render g endpoint)
        rejectPage (deliver {link with route.scope := fleet.wireHistory} render g endpoint)
        rejectPage (deliver link render {g with assignment := 1} endpoint)
        check (← lookup).isNone "crossed transfer registered a child"
        let some (_, none) ← inspect queries first | throw (IO.userError "expected unregistered prefix")
        if later then
          discard <| poll otherWork false
          discard <| poll fastWork false
          let step := fun l grant => deliverIfReady l render grant endpoint
          check ((← step link g).isNone && (← step link fresh).isNone && (← step link late).isNone)
            "diagnostic advanced to a child"
          if let some tools := successorTools then
            check ((← step link g).isNone && (← step link late).isNone) "unexpected managed selection"
            return ← successorService tools link first fast id placement sqlite directory evaluator exe
          if let some tools := successor then
            check (← step link late).isNone "second diagnostic registered a child"
            return ← visitSuccessor tools link fast endpoint sqlite directory evaluator exe
          let corrupt := fun (selector : String) (rows : Lean.Json) => do
            let reached ← IO.mkRef false
            let altered : Hydra.Sql.Postgres.Transaction := fun sql ro => do
              let reply ← ledger sql ro
              unless sql.contains selector do return reply
              let #[a,b,c,_] ← IO.ofExcept (Json.parse reply >>= Json.getArr?)
                | throw (IO.userError "missing checkpoint snapshot")
              reached.set true
              return (Json.arr #[a,b,c,rows]).compress
            rejectPage (step {link with evaluator.writer := altered} g)
            check (← reached.get) "missing checkpoint corruption test"
          corrupt "r.ordinal = c.frontier - 1" (toJson (#[] : Array String))
          let [chosen] := page.reports.toList | throw (IO.userError "missing selected row")
          corrupt "sha256(i.name)" (toJson #[("0", Hydra.Sql.encodeBlob chosen.report.2.toUTF8)])
          -- Both the index and the independent ordinal lookup return a
          -- well-formed earlier diagnostic that disagrees with the new one.
          let changed := "{\"attrPath\":[\"prior\"],\"fatal\":false,\"error\":\"different\"}"
          let conflict : Hydra.Sql.Postgres.Transaction := fun sql ro => do
            let reply ← ledger sql ro
            unless sql.contains ".report_rows" do return reply
            let #[a,b,c,_] ← IO.ofExcept (Json.parse reply >>= Json.getArr?)
              | throw (IO.userError "missing prior answer")
            let rows := toJson #[("0", Hydra.Sql.encodeBlob changed.toUTF8)]
            return (Json.arr #[a,b,c,rows]).compress
          let .error (.userError "conflicting managed evaluation report") ←
              (step {link with evaluator.writer := conflict} g).toBaseIO |
            throw (IO.userError "incompatible diagnostic advanced the cursor")
          check ((← step link g).isNone && (← step link fresh).isNone && (← lookup).isNone)
            "compatible duplicate registered a child"
          -- Remove the winner after preflight in the acceptance transaction.
          -- The rejected comparison rolls that change back with the ticket.
          let stale : Hydra.Sql.Postgres.Transaction := fun sql ro => do
            unless sql.contains "DO $accept$" do return ← ledger sql ro
            ledger (s!"UPDATE hydra_resource_reserved.recoverable_requests SET winning_operation = NULL
              WHERE request_id = {g.call.key.request} AND generation = {g.call.key.generation};" ++ sql) ro
          let tried ← IO.mkRef false
          let watched : Hydra.Sql.Postgres.Transaction := fun sql ro => do
            if sql.contains "register_intent(" then tried.set true
            target sql ro
          let guarded := {link with evaluator.writer := stale, destination.source := watched}
          let .error (.userError reason) ← (step guarded g).toBaseIO
            | throw (IO.userError "stale producer selected a child")
          check (reason.contains "stale or conflicting report selection" && !(← tried.get) &&
            (← lookup).isNone) "stale producer reached the registration writer"
          let loseAcceptance : Hydra.Sql.Postgres.Transaction := fun sql ro => do
            let result ← ledger sql ro
            if result == "accepted" then throw (IO.userError "lost acceptance")
            return result
          let .error (.userError "lost acceptance") ←
              (step {guarded with evaluator.writer := loseAcceptance} g).toBaseIO
            | throw (IO.userError "expected lost selection acknowledgement")
          check (!(← tried.get) && (← lookup).isNone) "uncertain selection reached registration"
        let lose : Hydra.Sql.Postgres.Transaction := fun sql ro => do
          let answer ← target sql ro
          if sql.contains "register_intent(" then throw (IO.userError "lost child acknowledgement")
          return answer
        if let some services := recoveryServices then
          -- The first trigger lost acceptance before registration. The next
          -- lost registration before append. The last has only a diagnostic.
          rejectPage (Scheduled.deliver {link with destination.source := lose} render next endpoint)
          let some registered ← lookup | throw (IO.userError "missing interrupted registration")
          check (registered.origin.attempt == next.run.attempt) "wrong interrupted attempt"
          let config := Json.mkObj [("evaluator", historyConfig services "source" "ledger" c),
            ("destination", historyConfig services "managed" "managed" dest),
            ("wireHistory", toJson fleet.wireHistory), ("scope", toJson fleet.scope),
            ("evaluationPlacement", toJson placement), ("rule", toJson link.rule)]
          let cfg := Json.mkObj [("project", "project"), ("jobset", "scheduled"), ("managedWarmQueue", config)]
          IO.FS.writeFile (directory / "recover.json") cfg.compress
          IO.FS.writeBinFile (directory / "citation") original.evidence
          -- Exercise the underlying named authority. The dedicated retry
          -- command for empty selections is not a source of this grant.
          let descriptor ← IO.ofExcept (Binding.encode ⟨"other", #[⟨"io", 1⟩]⟩)
          let .grant (.recorded (.granted 1)) ← store.authority.grant g.call.key 9 ⟨4, some 0, descriptor⟩
            | throw (IO.userError "missing replacement")
          rejectPage (observe first)
          replacePrefix link fast endpoint sqlite directory (discard (deliverIfReady link render late endpoint))
          return
        rejectPage (Scheduled.deliver {link with destination.source := lose} render first endpoint)
        check (decide ((← lookup) = some original)) "missing committed warm child"
        rejectPage (recoverChild link g child)
        rejectPage (inspect queries first)
        discard <| poll otherWork false
        let saved ← Scheduled.deliver link render next endpoint
        check (saved.2.key != child && saved.1.origin.attempt == next.run.attempt &&
          decide ((← recoverChild link fresh saved.2.key) = saved)) "lost pre-seal managed enrollment"
        historical next fresh.call saved
        rejectPage (recoverChild link g saved.2.key)
        discard <| poll otherWork false
      finally IO.FS.writeFile (directory / "release.nix") "ready"
      discard <| poll work true
      discard <| poll otherWork true
      discard <| poll fastWork true
    else
      let .conflict ← PostgresRealizationRegistration.ensureUsing target other
        | throw (IO.userError "crossed history replaced original child")
      rejectPage (inspect queries first)
      let saved ← Scheduled.deliver link render first endpoint
      check (decide (saved.1 = original) && saved.2.key == child) "changed warm child after restart"
      if later then
        let frontier ← ledger s!"SELECT frontier FROM hydra_resource_reserved.report_cursor
          WHERE request_id = {g.call.key.request} AND generation = {g.call.key.generation}
            AND operation = {g.call.operation} AND total IS NULL AND pending IS NULL" true
        check (frontier == "3") "retry attached a later seal to an open acceptance"
      visit true
      check (← store.authority.held).isEmpty "producer remained held"
      let complete ← poll fastWork true
      let expected ← IO.ofExcept (classify link render late complete)
      let openItem ← IO.ofExcept (classify link render late {complete with terminal := none})
      let bindings := PostgresRealizationRegistration.byAttemptUsing (read target dest) fastWork.attempt
      let count := if later then 4 else 1
      check ((← bindings).isEmpty && complete.terminal == some ⟨count, .completed⟩ &&
        expected.ordinal == selectedOrdinal && decide (openItem = expected))
        "seal changed the selected prefix or its citation"
      let gate := fun marker => appendFrom link late expected {complete with terminal := some marker}
      let stepped ← IO.mkRef #[]
      let observeOrdinal : Hydra.Sql.Postgres.Transaction := fun sql ro => do
        let reply ← ledger sql ro
        if sql.contains "r.ordinal = c.frontier - 1" then
          let snapshot ← IO.ofExcept (parse reply)
          stepped.modify (·.push snapshot.position.next)
        return reply
      let resumed := {link with evaluator.writer := observeOrdinal}
      if later then
        check (← deliverIfReady resumed render late endpoint).isNone "duplicate registered a child"
        rejectPage (gate ⟨count + 1, .completed⟩)
        let .ok suffix ← Remote.pollFresh (IetsJournal.reader endpoint.reader.reader)
            fastWork.attempt fastWork.source (selectedOrdinal + 1) complete.terminal 1
          | throw (IO.userError "missing incompatible suffix")
        let [a, b] := complete.reports.toList ++ suffix.reports.toList
          | throw (IO.userError "expected two answers")
        let table : Ingestion.ReportTable GrantCall ByteArray String Iets.Job Iets.Diagnostic
            IetsJournal.TerminalOutcome := .initial ⟨late.call, fastWork.source, fastWork.authority⟩
        let select := ReportMaterialization.Core.selectRow ReportMaterialization.observeJob fastWork.attempt
        let .ok (accepted, some _) := select table ⟨a.ordinal, a.report.1.name, a.report.1.result⟩
          | throw (IO.userError "missing first positive")
        let .error (.conflictingReport 3 _) := select accepted ⟨b.ordinal, b.report.1.name, b.report.1.result⟩
          | throw (IO.userError "expected a conflict after the selected prefix")
      rejectPage (gate ⟨selectedOrdinal, .completed⟩)
      rejectPage (gate ⟨count, .commandFailed 1 "failed"⟩)
      rejectPage (deliver {link with rule.output := "changed"} render late endpoint)
      rejectPage (deliver link render {late with assignment := 1} endpoint)
      let some before ← appendFrom link late expected complete
        | throw (IO.userError "fresh sealed selection already retained")
      check ((← bindings).isEmpty && before.next == selectedOrdinal &&
        before.terminal == (if later then complete.terminal else none))
        "rejected pages changed the frontier or destination"
      unless later do
        -- Hide the indexed columns and pending field in this fixture. The old
        -- five-column projection still suffices for the retained child.
        let rename := fun (src dst : String) =>
          s!"ALTER TABLE hydra_resource_reserved.report_rows RENAME COLUMN {src} TO {dst};"
        let hide := "ALTER TABLE hydra_resource_reserved.report_cursor RENAME COLUMN pending TO hidden_pending;"
        discard <| ledger (hide ++ rename "name" "hidden_name" ++ rename "previous" "hidden_previous") false
        try
          let attempted ← IO.mkRef false
          let watched : Hydra.Sql.Postgres.Transaction := fun sql ro => do
            if sql.contains "register_intent(" then attempted.set true
            target sql ro
          let .error (.userError "unsupported report checkpoint writer") ←
              (deliver {link with destination.source := watched} render late endpoint).toBaseIO
            | throw (IO.userError "unsupported writer did not refuse fresh transfer")
          check (!(← attempted.get) && (← bindings).isEmpty &&
            decide ((← appendFrom link late expected complete) = some before))
            "incompatible ledger reached registration or changed the frontier"
          check (decide ((← deliver link render g endpoint) = saved) &&
            decide ((← recoverChild link g child) = saved)) "legacy replay lost the original child"
        finally
          let restore := "ALTER TABLE hydra_resource_reserved.report_cursor RENAME COLUMN hidden_pending TO pending;"
          discard <| ledger (restore ++ rename "hidden_name" "name" ++ rename "hidden_previous" "previous") false
      let transferred ← Scheduled.deliver resumed render fast endpoint
      check ((← stepped.get) == (if later then #[1, 2] else #[0]) &&
        decide (transferred.1 = expected) && transferred.2.key != child &&
        decide ((← recoverChild link late transferred.2.key) = transferred))
        "fresh sealed transfer did not retain the original child"
      historical fast late.call transferred
      rejectPage (gate ⟨count + 1, .completed⟩)
      let hidden ← IO.mkRef false
      let suppress : Hydra.Sql.Postgres.Transaction := fun sql ro => do
        let reply ← target sql ro
        if sql.contains "FROM hydra_realization_registration.bindings" && sql.contains "WHERE invocation =" then
          hidden.set true
          return ""
        return reply
      rejectPage (deliverIfReady {link with destination.source := suppress} render late endpoint)
      check (← hidden.get) "checkpoint refusal missed the destination read"
      check (decide ((← Scheduled.deliver link render fast endpoint) = transferred) &&
        (← bindings).size == 1) "sealed replay changed or duplicated the child"
      check (decide ((← deliver link render g endpoint) = saved))
        "sealed replay moved beyond the selected report"
      let some replayed ← observe first | throw (IO.userError "released producer lost its grant")
      let again ← recoverChild link replayed child
      check (decide (again = saved)) "changed managed enrollment after producer release"
      historical first g.call saved
      rejectPage (inspect queries {first with run.request := "changed".toUTF8})
      rejectPage (recoverChild crossed g child)
      rejectPage (recoverChild link g {child with generation := 1})
      rejectPage (recoverChild link {g with assignment := 1} child)
      rejectPage (recoverChild {link with route.history := fleet.scope} g child)
    check ((← PostgresRealizationRegistration.byAttemptUsing (read source c) work.attempt).isEmpty &&
      (← PostgresRealizationRegistration.byAttemptUsing (read source c) otherWork.attempt).isEmpty &&
      (← PostgresRealizationRegistration.byAttemptUsing (read source c) fastWork.attempt).isEmpty &&
      (← pool.store.held).isEmpty) "transfer registered an ordinary child or charged a worker"

-- No evaluator runs. A silent listener detects any attempt to reach it.
private def recoverOffline (psql services cli : String) (directory : System.FilePath)
    (port : UInt16) (connected : IO Bool) : IO Unit := do
  let tx := fun name => (Hydra.Sql.Postgres.Service.mk psql services name).transaction
  let ledger := tx "ledger"
  let target := tx "managed"
  let config := (directory / "recover.json").toString
  let invoke := fun token => IO.Process.output {cmd := cli, args := #[psql, "--recover-selection", config, token]}
  let recover := fun token => do
    let result ← invoke token
    check (result.exitCode == 0 && result.stdout == "recovered\n") s!"selection recovery failed: {result.stderr}"
  let inventory := target "SELECT count(*) FROM hydra_realization_registration.bindings" true
  let holdings := ledger "SELECT json_agg(s ORDER BY s.request_id,s.generation,s.operation)
    FROM hydra_resource_reserved.slot_grants s" true
  let decisions := ledger "SELECT json_agg(r ORDER BY r.request_id,r.generation)
    FROM hydra_resource_reserved.recoverable_requests r" true
  let initial ← holdings
  let winners ← decisions
  let cursor := "hydra_resource_reserved.report_cursor"
  let prior := "request_id IN (SELECT request_id FROM hydra_resource_reserved.recoverable_requests
    WHERE winning_operation = 9)"
  check ((← inventory) == "1" &&
    (← ledger s!"SELECT count(*) FROM {cursor} WHERE {prior} AND pending IS NOT NULL AND frontier=2" true) == "1")
    "wrong initial pending selection"
  for token in ["missing", "fast", ""] do
    check ((← invoke token).exitCode != 0) "unaccepted selection recovered"
  let evidence := Hydra.Sql.encodeBlob (← IO.FS.readBinFile (directory / "citation"))
  let cfg ← IO.ofExcept (Json.parse (← IO.FS.readFile config))
  let visitConfig := (directory / "visit.json").toString
  let settings := ((cfg.setObjVal! "host" "127.0.0.1").setObjVal! "port" (toJson port.toNat)).setObjVal!
    "deadlineMs" (toJson 500)
  IO.FS.writeFile visitConfig settings.compress
  let exact := fun token => IO.Process.output {cmd := cli, args := #[psql, visitConfig, token]}
  let scan := IO.Process.output {cmd := cli, args := #[psql, "--visit-roster", visitConfig]}
  let installed ← IO.Process.output {cmd := cli, args := #[psql, "--install-roster", config]}
  check (installed.exitCode == 0) installed.stderr
  let queue ← IO.ofExcept (cfg.getObjVal? "managedWarmQueue")
  let placement ← IO.ofExcept (queue.getObjVal? "evaluationPlacement")
  let altered := queue.setObjVal! "evaluationPlacement" (placement.setObjVal! "operation" (toJson (99 : UInt64)))
  let changed := (directory / "wrong.json").toString
  IO.FS.writeFile changed (cfg.setObjVal! "managedWarmQueue" altered).compress
  let wrong ← IO.Process.output {cmd := cli, args := #[psql, "--recover-selection", changed, "first"]}
  check (wrong.exitCode != 0 && wrong.stderr.contains "changed scheduled evaluation placement")
    "changed evaluation operation recovered the selection"
  let original ← ledger s!"SELECT encode(pending,'hex') FROM {cursor} WHERE {prior}" true
  discard <| ledger s!"UPDATE {cursor} SET pending=convert_to(
    replace(convert_from(pending,'UTF8'),'{evidence}','00'),'UTF8') WHERE {prior}" false
  let crossed ← exact "first"
  check (crossed.exitCode != 0 && crossed.stderr.contains "changed selection or predecessor" &&
    (← inventory) == "1") "changed canonical citation reached registration"
  discard <| ledger s!"UPDATE {cursor} SET pending=decode('{original}','hex') WHERE {prior}" false
  discard <| ledger s!"UPDATE {cursor} SET pending=pending || decode('20','hex') WHERE {prior}" false
  check ((← invoke "first").exitCode != 0 && (← inventory) == "1") "noncanonical selection reached registration"
  discard <| ledger s!"UPDATE {cursor} SET pending=substr(pending,1,length(pending)-1) WHERE {prior}" false
  -- Interrupt between clearing the ticket and retaining the enrollment.
  discard <| target "CREATE FUNCTION public.cut() RETURNS trigger LANGUAGE plpgsql AS $$
    BEGIN RAISE EXCEPTION 'lost enrollment'; END $$;
    CREATE TRIGGER cut BEFORE INSERT ON hydra_resource_reserved.proposal_enrollment
      FOR EACH ROW EXECUTE FUNCTION public.cut()" false
  let interrupted ← exact "first"
  check (interrupted.exitCode != 0 && interrupted.stderr.contains "lost enrollment" &&
    (← ledger s!"SELECT frontier FROM {cursor} WHERE {prior} AND pending IS NULL AND total IS NULL" true) == "3")
    s!"lost completed selection: {interrupted.stderr}"
  discard <| target "DROP TRIGGER cut ON hydra_resource_reserved.proposal_enrollment" false
  check ((← target s!"SELECT count(*) FROM hydra_realization_registration.bindings
    WHERE evidence=decode('{evidence}','hex') AND ordinal='2'" true) == "1") "changed original citation"
  let repaired ← scan
  check (repaired.exitCode == 0 && repaired.stdout.endsWith " advanced\ntransferred\n" &&
    (← target "SELECT count(*) FROM hydra_resource_reserved.proposal_enrollment" true) == "1")
    s!"roster missed completed superseded selection: {repaired.stderr}"
  -- An interrupted enrollment of the current trigger also needs repair.
  discard <| target "CREATE TRIGGER cut BEFORE INSERT ON hydra_resource_reserved.proposal_enrollment
    FOR EACH ROW EXECUTE FUNCTION public.cut()" false
  let pending ← scan
  check (pending.exitCode != 0 && pending.stderr.contains "visit failed (advanced)" &&
    pending.stderr.contains "lost enrollment") s!"roster missed pending original selection: {pending.stderr}"
  discard <| target "DROP TRIGGER cut ON hydra_resource_reserved.proposal_enrollment" false
  let binding := s!"hydra_realization_registration.bindings WHERE request_id={firstRealization}"
  let invocation ← target s!"SELECT invocation FROM {binding}" true
  let hide := fun (value : String) => target s!"UPDATE hydra_realization_registration.bindings
    SET invocation={value} WHERE request_id={firstRealization}" false
  discard <| hide "0"
  try
    let missing ← exact "next"
    check (missing.exitCode != 0 && missing.stderr.contains "missing or ambiguous scheduled registration" &&
      (← inventory) == "2") "cleared checkpoint recreated a missing registration"
  finally discard <| hide invocation
  let enrolled ← exact "next"
  check (enrolled.exitCode == 0 && enrolled.stdout == "transferred\n" &&
    (← target "SELECT count(*) FROM hydra_resource_reserved.proposal_enrollment" true) == "2")
    s!"missing enrollment did not recover: {enrolled.stderr}"
  let repeated ← exact "first"
  check (repeated.exitCode == 0 && repeated.stdout == "transferred\n")
    s!"completed superseded transfer started a live visit: {repeated.stderr}"
  recover "first"
  recover "next"
  check (!(← connected)) "repair contacted the evaluator"
  check ((← inventory) == "2" && (← holdings) == initial && (← decisions) == winners &&
    (← target "SELECT count(*) FROM hydra_resource_reserved.proposal_enrollment" true) == "2" &&
    (← target "SELECT count(*) FROM hydra_resource_reserved.slot_grants" true) == "0")
    "recovery changed grants, charges, decisions or child count"
  IO.println "Recovered pending and completed selections offline with an independent replacement held"

def recoverSelection (psql services cli : String) (directory : System.FilePath) : IO Unit := do
  let listener ← TCP.Socket.Server.mk
  try
    listener.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    listener.listen 1
    let accepted ← listener.accept.asTask
    recoverOffline psql services cli directory (← listener.getSockName).port (IO.hasFinished accepted)
  finally listener.close

end Delivery

def main (args : List String) : IO Unit := do
  if let ["recover-selection", psql, services, cli, directory] := args then
    return ← Delivery.recoverSelection psql services cli directory
  if let [phase, "managed-successor-cli", psql, services, cli, pause, sqlite, directory, evaluator, exe] := args then
    let tools : Delivery.SuccessorTools := ⟨psql, services, cli, pause⟩
    if phase == "recover" then return ← tools.restart sqlite directory evaluator exe
    check (phase == "seed") "unexpected successor phase"
    let tx := fun name => (Hydra.Sql.Postgres.Service.mk psql services name).transaction
    return ← Delivery.managed (tx "managed") (tx "source") (tx "ledger") true
      sqlite directory evaluator exe (later := true) (successorTools := some tools)
  if let ["seed", "managed-successor", psql, services, sqlite, directory, evaluator, exe, cli, pause] := args then
    let tx := fun name => (Hydra.Sql.Postgres.Service.mk psql services name).transaction
    return ← Delivery.managed (tx "managed") (tx "source") (tx "ledger") true
      sqlite directory evaluator exe (later := true) (successor := some ⟨psql, services, cli, pause⟩)
  if let ["seed", "managed-recovery", psql, services, sqlite, directory, evaluator, exe] := args then
    let tx := fun name => (Hydra.Sql.Postgres.Service.mk psql services name).transaction
    return ← Delivery.managed (tx "managed") (tx "source") (tx "ledger") true
      sqlite directory evaluator exe (later := true) (recoveryServices := some services)
  if let ["managed-receiver", directory, nix, store, port] := args then
    let some n := port.toNat? | throw (IO.userError "expected receiver port")
    return ← Delivery.serveReceipt directory nix store n.toUInt16
  if let ["managed-http", psql, services, sqlite, directory, evaluator, exe, gateway, curl, scheduler, worker,
      reconciler, nix, store, lean, fixture, issuer, sender, publisher, archive, garage] := args then
    let client := fun name => (Hydra.Sql.Postgres.Service.mk psql services name).transaction
    return ← Delivery.managed (client "managed") (client "source") (client "ledger") true
      sqlite directory evaluator exe (some ⟨psql, services, gateway, curl, scheduler, worker, reconciler, nix, store, lean, fixture, issuer, sender, publisher, archive, garage⟩)
  if let [phase, branch, psql, registry, ledger, sqlite, directory, evaluator, exe] := args then
    check (branch == "managed" || branch == "managed-prefix" || branch == "managed-group") "expected managed delivery mode"
    check (phase == "seed" || phase == "recover") "expected seed or recover"
    let client := fun db => Hydra.Sql.Postgres.transactionOn {cmd := psql, args := #["-d", db]}
    return ← Delivery.managed (Hydra.Sql.Postgres.transactionOn {cmd := psql}) (client registry) (client ledger)
      (phase == "seed") sqlite directory evaluator exe (later := branch == "managed-prefix") (grouped := branch == "managed-group")
  let [phase, psql, original, other, sqlite, directory, evaluator, exe, service, worker, disabled, system] := args.take 12
    | throw (IO.userError "expected phase, PostgreSQL clients, sources, SQLite, evaluator and worker settings")
  let client := fun db => Hydra.Sql.Postgres.transactionOn {cmd := psql, args := #["-d", db]}
  let tools ← match args.drop 12 with
    | [] => pure none
    | ["execute", nix, nixStore, runner] => pure (some (Delivery.Tools.mk nix nixStore runner system none none none))
    | ["execute", nix, nixStore, runner, scheduler] =>
      pure (some (Delivery.Tools.mk nix nixStore runner system (some scheduler) none none))
    | ["execute", nix, nixStore, runner, scheduler, mode@"replay", consumer]
    | ["execute", nix, nixStore, runner, scheduler, mode@"interrupted", consumer] =>
      pure (some (Delivery.Tools.mk nix nixStore runner system (some scheduler)
        (some (consumer, (System.FilePath.mk directory / "consumer.json").toString))
        (if mode == "interrupted" then some (client "named_child") else none)))
    | _ => throw (IO.userError "expected optional execute, nix, nix-store and systemd-run")
  let seed := phase == "seed"
  check (seed || phase == "recover") "expected seed or recover"
  let execute := Hydra.Sql.Postgres.transactionOn {cmd := psql}
  let pinned ← fixedIdentity execute (client other) (client original) seed
  let frame ← source (client original) seed false
  let changed ← source (client other) seed true
  -- This independent, empty allocator could issue zero, which is reserved
  -- for the initial scheduler position. Even its high-water read must fail.
  discard <| PostgresRealizationRegistration.openWith execute 0 99
  let low := PostgresRegistration.reader (execute · true)
  rejectPage low.lastRequest
  rejectPage (low.realizationPage 0 firstRealization 1)
  let store ← ResourceReservedPostgres.openWith execute "pool" limits
  let journal ← PostgresGrantProposalJournal.openWith execute "fixed caller"
  let first ← call true
  let second ← call false
  let slot ← Delivery.slot (client other) (client original) pinned seed directory psql service worker disabled system tools
  Delivery.exercise slot (client other) (client original) pinned seed sqlite directory evaluator exe
  fixedTurn (client other) (client original) seed pinned first
  pointReads (client original) (client other) first
  pages (client original) seed first second
  let some lineage := store.authority.lineage | throw (IO.userError "missing pool ledger")
  registrationTurns execute (client original) lineage seed
  admissionTurn (client other) (client original) seed first
  -- Another trigger history can reproduce the first offer and key even
  -- for a different job. Only the second offer changed its demand.
  check (enrolled changed first && !enrolled changed second) "unexpected enrollment match"
  let run (frame : Frame) (authority : ReservedStore) : IO (Array Call) := do
    let checked ← IO.mkRef (#[] : Array Call)
    let authorize : AdmissionLoop.Authorize UInt64 UInt64 String := fun c submit => do
      checked.modify (·.push c)
      unless enrolled frame c do return none
      some <$> submit
    let plan (snapshot : Hydra.Scheduler.Snapshot) := do
      if seed then
        check (snapshot.resources.map (·.name) == #["cpu", "io"]) "unexpected resource order"
        let charges := snapshot.requests.flatMap (·.alternatives) |>.map (·.charges)
        check (charges.size == 2 && charges.contains #[1, 1] && charges.contains #[2, 0])
          "planning lost named charges or omitted dimensions"
      return snapshot.plan
    let .stopped ← LiveAdmission.runUsing journal authority (Capacity.observeNamed store)
        (pure frame) plan authorize (pure .stop) (fun _ => pure ())
      | throw (IO.userError "unexpected admission exit")
    checked.get
  if seed then
    let interrupted := { store.authority with grant := fun k op r => do
      if k == first.key then discard <| store.authority.grant k op r
      throw (IO.userError "interrupted grant") }
    discard <| run frame interrupted
  -- Inspect both original calls before retrying either after restart.
  let pending ← journal.pending
  check (pending.size == 2 && pending.contains first && pending.contains second) "changed proposals"
  let receipt (c : Call) := store.authority.lookupGrantReceipt c.key c.operation c.request
  check ((← receipt first) == some (.recorded (.granted 0)) && (← receipt second).isNone &&
    (← store.capacity).map (·.held) == #[1, 1]) "wrong side of grant interruption"
  let .pending (some 0) ← store.authority.authority first.key
    | throw (IO.userError "lost committed assignment")
  let .pending none ← store.authority.authority second.key
    | throw (IO.userError "missing reservation or unexpected comparison")
  if seed then return
  -- A historical receipt settles without another authorization. Only the
  -- missing comparison enters authorization, where the changed demand fails.
  check (decide ((← run changed store.authority) = #[second])) "unexpected retry check"
  check (decide ((← journal.pending) = #[second]) && (← receipt second).isNone)
    "changed enrollment authorized pending work"
  check (decide ((← run frame store.authority) = #[second])) "original enrollment did not retry"
  for c in [first, second] do
    let .settled saved (.granted 0) ← journal.lookup c.key c.operation
      | throw (IO.userError "unsettled grant")
    check (decide (saved = c) && (← receipt c) == some (.recorded (.granted 0))) "wrong receipt"
  check ((← journal.pending).isEmpty && (← store.capacity).map (·.held) == #[3, 1]) "wrong final load"
