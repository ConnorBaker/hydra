import HydraAdmissionPostgres.GrantProposalJournal
import HydraCompletionPostgres.ResourceReserved
import HydraQueue.DurableQueue.Capacity.Observation
import HydraQueue.DurableQueue.EnrollmentPlacements
import HydraQueue.DurableQueue.RequestRange
import HydraQueuePostgres.Enrollment
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration

/- A fixed PostgreSQL writer holds the caller journal and reservation pool.
Two separate registration histories deliberately allocate the same keys.
The fixture supplies direct enrollments and never activates a worker. -/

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

private def source (transaction : Postgres.Transaction) (seed changed : Bool) : IO Frame := do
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
private def pointReads (original other : Postgres.Transaction) (first : Call) : IO Unit := do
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

def main (args : List String) : IO Unit := do
  let [phase, psql, original, other] := args | throw (IO.userError "expected phase, psql and two sources")
  let seed := phase == "seed"
  check (seed || phase == "recover") "expected seed or recover"
  let client := fun db => Postgres.transactionOn {cmd := psql, args := #["-d", db]}
  let frame ← source (client original) seed false
  let changed ← source (client other) seed true
  let execute := Postgres.transactionOn {cmd := psql}
  let store ← ResourceReservedPostgres.openWith execute "pool" limits
  let journal ← PostgresGrantProposalJournal.openWith execute "fixed caller"
  let first ← call true
  let second ← call false
  pointReads (client original) (client other) first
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
