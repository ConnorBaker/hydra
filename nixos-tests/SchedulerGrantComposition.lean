import HydraPlacementRpc.Grpc
import HydraPlanning.Planning
import HydraAdmission.PreparedGrant
import HydraAdmissionSQLite.GrantProposalJournal
import HydraCompletionSQLite.Reserved
import Std.Sync.Mutex
import HydraTransport.Grpc.Connection
import HydraPlacementRpcLaws.Grpc
import HydraAdmissionLaws.LiveAdmission

namespace HydraSchedulerGrantCompositionTest

open Hydra.Transport.Grpc (UnaryChannel)

open Hydra.Scheduler (Snapshot)
open Hydra.Controller
open Hydra.Completion
open Hydra.GrantProposal (Call)

private abbrev Proposal := Call UInt64 UInt64 String

private def first : Proposal := ⟨⟨41, 7⟩, 1001, ⟨8, none, "exact evaluator jobset"⟩⟩
private def second : Proposal := ⟨⟨42, 9⟩, 1002, ⟨9, none, "exact realization output"⟩⟩

#guard_msgs (drop info) in
#check_failure (⟨⟨"last slot", "worker", #[1]⟩, second, rfl⟩ :
  Planning.OfferedAlternative first.key UInt64 UInt64 String)

#guard_msgs (drop info) in
#check_failure fun (_offers : Planning.Offers UInt64 UInt64 String) =>
  { _offers with snapshot := ⟨"unrelated snapshot", #[], #[]⟩ }

private def expect (ok : Bool) (failure : String) : IO Unit :=
  unless ok do throw (IO.userError failure)

private def plannerFailure : Planning.Error Hydra.Scheduler.Grpc.PlanError → String
  | .plannerIO error => error.toString
  | .plannerRejected (.transport error) => error.toString
  | .plannerRejected (.status status) => s!"gRPC {status.code.toUInt32}: {status.message}"
  | .plannerRejected (.invalidRequest message) | .plannerRejected (.invalidReply message)
  | .invalidPlan message => message
  | .missingBinding request alternative => s!"missing binding {request}/{alternative}"

private def offered (kind : Snapshot.Kind) (call : Proposal) :
    Planning.OfferedRequest UInt64 UInt64 String :=
  ⟨call.key, kind, #[⟨⟨"last slot", "worker", #[1]⟩, call, rfl⟩]⟩

private def checkBindings : IO Unit := do
  let successor := { second with key := ⟨first.key.request, second.key.generation⟩ }
  let offers ← IO.ofExcept (Planning.Offers.capture "bindings" #[⟨"shared slots", 2, 0⟩]
    #[offered .evaluation first, offered .realization successor])
  let .ok calls ← Planning.candidates offers (fun snapshot =>
    pure ((Snapshot.plan snapshot).map fun plan => { plan with selected := plan.selected.reverse }))
    | throw (IO.userError "could not resolve both alternatives with the same ID")
  expect (decide (calls = #[successor, first])) "reordered selections changed the original calls"
  expect (offers.callFor (Planning.requestId ⟨first.key.request, 8⟩) "last slot").isNone
    "an unoffered generation resolved to an original call"

private def plan (host : String) (port : UInt16) (id : String) (kind : Snapshot.Kind) (call : Proposal) :
    IO Proposal := do
  let offers ← IO.ofExcept (Planning.Offers.capture s!"snapshot-{id}" #[⟨"shared slots", 1, 0⟩]
    #[offered kind call])
  UnaryChannel.withH2c host port fun channel => do
    match ← Planning.candidates offers (Hydra.Scheduler.Grpc.planOn channel) with
    | .ok #[candidate] =>
      expect (decide (candidate = call)) s!"planner mutated the bound call for {id}"
      return candidate
    | .ok _ => throw (IO.userError s!"planner did not propose one candidate for {id}")
    | .error error => throw (IO.userError s!"planner for {id}: {plannerFailure error}")

private def hasExact (entries : Array Proposal) (proposal : Proposal) : Bool :=
  entries.any fun entry => decide (entry = proposal)

private inductive Receipt where
  | granted
  | refused
  deriving BEq

private def classify {call : Proposal} (result : PreparedGrant.Result call) : IO Receipt := do
  match result with
  | .submitted trace (some (.ok .settled)) =>
    match trace.result with
    | .ok (.grant (.recorded (.granted 0))) => return .granted
    | _ => throw (IO.userError "settled call lacked an accepted comparison")
  | .submitted trace none =>
    match trace.result with
    | .ok .reservationRefused => return .refused
    | _ => throw (IO.userError "expected a fresh capacity refusal")
  | _ => throw (IO.userError "unexpected prepared submission outcome")

private def checkReservationRace (host : String) (port : UInt16)
    (sqlite journalFile authorityFile : System.FilePath) : IO Unit := do
  let store ← ReservedSQLite.openStore sqlite authorityFile "single-slot" 1
  let journal ← SQLiteGrantProposalJournal.openJournal sqlite journalFile "same-authority"
  store.reserve first.key
  store.reserve second.key
  expect ((← store.held).isEmpty) "fixture must start with one free slot"
  let planLeft ← IO.asTask (prio := .dedicated) (plan host port "evaluation" .evaluation first)
  let planRight ← IO.asTask (prio := .dedicated) (plan host port "realization" .realization second)
  let left ← EIO.ofExcept (← IO.wait planLeft)
  let right ← EIO.ofExcept (← IO.wait planRight)
  expect ((← journal.pending).isEmpty && (← store.held).isEmpty)
    "planning attempted reservations"
  IO.println "Both native scheduler channels returned validated exact candidates for the same last slot."

  let awaiting ← Std.Mutex.new (#[] : Array Proposal)
  let arrived ← IO.Promise.new (α := Unit)
  let release ← IO.Promise.new (α := Unit)
  let gated := {store with grant := fun key operation request => do
    let count ← awaiting.atomically (modifyGet fun prior =>
      let next := prior.push ⟨key, operation, request⟩
      (next.size, next))
    if count == 2 then arrived.resolve ()
    let some () ← IO.wait release.result? | throw (IO.userError "lost authority gate")
    store.grant key operation request}
  let submitLeft ← BaseIO.asTask (prio := .dedicated) (PreparedGrant.run journal gated left)
  let submitRight ← BaseIO.asTask (prio := .dedicated) (PreparedGrant.run journal gated right)
  let some () ← IO.wait arrived.result? | throw (IO.userError "lost preparation barrier")
  try
    let staged ← journal.pending
    let proposals ← awaiting.atomically get
    let heldBefore ← store.held
    expect (staged.size == 2 && hasExact staged left && hasExact staged right &&
      proposals.size == 2 && hasExact proposals left && hasExact proposals right && heldBefore.isEmpty)
      "expected two exact committed preparations before either authority call"
  finally
    release.resolve ()
  let fromLeft ← classify (← IO.wait submitLeft)
  let fromRight ← classify (← IO.wait submitRight)
  let receipts := #[fromLeft, fromRight]
  expect (receipts.contains .granted && receipts.contains .refused)
    "the last slot must yield one grant and one capacity refusal"
  let (winner, loser) := if fromLeft == .granted then (left, right) else (right, left)
  let readsOnly := {store with grant := fun _ _ _ => throw (IO.userError "receipt lookup invoked grant")}
  let .historicalReceipt (.granted 0) ← PreparedGrant.recoverReceipt journal readsOnly winner
    | throw (IO.userError "winner's original receipt was not recoverable")
  let .lookedUp (.ok none) none ← PreparedGrant.recoverReceipt journal readsOnly loser
    | throw (IO.userError "capacity refusal recorded an assignment comparison")
  let #[unfinished] ← journal.pending | throw (IO.userError "expected one pending record")
  expect (decide (unfinished = loser) && (← store.held) == #[(winner.key, 0)])
    "loser's exact pending call or winner's exclusive slot was lost"
  IO.println s!"Live authority granted {winner.key.request}, refused {loser.key.request}, and preserved the exact pending call."

private def evaluationOffer : Snapshot.Alternative := ⟨"evaluate", "worker-a", #[1]⟩

private def peerSnapshot (id : String) : Snapshot :=
  ⟨id, #[⟨"shared slots", 1, 0⟩], #[⟨"evaluation", .evaluation, #[evaluationOffer]⟩,
    ⟨"realization", .realization, #[⟨"realize", "worker-b", #[1]⟩]⟩]⟩

private def checkInvalidReply (channel : UnaryChannel) (scenario reason : String) : IO Unit := do
  match ← Hydra.Scheduler.Grpc.planOn channel (peerSnapshot scenario) with
  | .error (.invalidReply actual) => expect (actual == reason) s!"{scenario}: {actual}"
  | .error error => throw (IO.userError s!"{scenario}: {plannerFailure (.plannerRejected error)}")
  | .ok _ => throw (IO.userError s!"accepted invalid scheduler reply for {scenario}")

private def checkPeer (host : String) (oraclePort noStatusPort : UInt16) : IO Unit := do
  UnaryChannel.withH2c host oraclePort fun oracle => do
    let .ok result ← Hydra.Scheduler.Grpc.planOn oracle (peerSnapshot "valid")
      | throw (IO.userError "the native client could not read the independent peer's valid plan")
    let expected : Snapshot.Plan := ⟨"valid", #[⟨"evaluation", .evaluation, evaluationOffer⟩]⟩
    expect (decide (result = expected)) "protobuf selections did not reconstruct the exact offer"
    checkInvalidReply oracle "cross-snapshot" "reply snapshot differs from request"
    checkInvalidReply oracle "wrong-machine" "reply selected an alternative outside the request's offers"
    checkInvalidReply oracle "overcapacity"
      "plan must select exact offered alternatives at most once per request and fit the resource limits"
  UnaryChannel.withH2c host noStatusPort fun noStatus => do
    let .error (.transport cause) ← Hydra.Scheduler.Grpc.planOn noStatus (peerSnapshot "status-missing")
      | throw (IO.userError "expected the transport to reject the missing status")
    expect (cause.toString == "unary reply requires a successful grpc-status trailer") cause.toString
  IO.println "The native client accepted an exact offer and rejected each invalid reply."

/-- Leave the scheduler's valid body and other metadata intact while omitting grpc-status. -/
private def serveWithoutStatus (host : String) (port : UInt16) : IO Unit := do
  let handle := Grpc.Server.handlerFor (Hydra.Scheduler.Grpc.register Grpc.Server.empty)
  H2.Server.listen { host, port } fun id headers body finished headersSent => do
    let response ← handle id headers body finished headersSent
    if !response.finished then return response
    let status := Grpc.Metadata.ascii "grpc-status"
    let statuses := response.trailers.filterMap fun trailer =>
      if trailer.name == status then some trailer.value else none
    expect (!response.body.isEmpty && statuses == #[Grpc.Metadata.ascii "0"])
      "the status omission fixture requires a successful planner response"
    return { response with trailers := response.trailers.filter (·.name != status) }

private def portNumber (value : String) : IO UInt16 := do
  let some port := value.toNat? | throw (IO.userError "expected a port number")
  expect (port > 0 && port < UInt16.size) "port number out of range"
  return port.toUInt16

def run : List String → IO Unit
  | ["check-bindings"] => checkBindings
  | ["race", host, port, sqlite, journal, authority] => do
    checkBindings
    checkReservationRace host (← portNumber port) sqlite journal authority
  | ["check-peer", host, oracle, noStatus] => do
    checkPeer host (← portNumber oracle) (← portNumber noStatus)
  | ["serve-no-status", host, port] => do
    serveWithoutStatus host (← portNumber port)
  | _ => throw (IO.userError "expected check-bindings, race, check-peer, or serve-no-status")

end HydraSchedulerGrantCompositionTest
