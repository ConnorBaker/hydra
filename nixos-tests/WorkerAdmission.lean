import Grpc
import Hydra.Completion.ReservedSQLite
import Std.Sync.Mutex

namespace HydraWorkerAdmissionTest

open Lean Hydra.Completion

private structure Permit where
  request : UInt64
  generation : UInt64
  operation : UInt64
  claimant : UInt64
  assignment : Nat
  descriptor : String
  deriving DecidableEq, FromJson, ToJson, Repr

private def Permit.key (permit : Permit) : Key := ⟨permit.request, permit.generation⟩

private def Permit.requestGrant (permit : Permit) : GrantRecovery.Request UInt64 String :=
  ⟨permit.claimant, none, permit.descriptor⟩

private structure Handle where
  index : Nat
  permit : Permit
  deriving DecidableEq, FromJson, ToJson, Repr

private inductive Stage where
  | pending
  | running
  | stopped
  | retired
  deriving DecidableEq, FromJson, ToJson, Repr

private inductive Command where
  | admit (permit : Permit) (pauseReply : Bool)
  | start (handle : Handle)
  | stop (handle : Handle)
  | join (handle : Handle)
  | retire (handle : Handle)
  | observe (handle : Handle)
  | allocate (permit : Permit)
  deriving FromJson, ToJson

private inductive Reply where
  | admitted (handle : Handle)
  | started
  | alreadyStarted
  | stopping
  | stopped
  | retired
  | busy
  | denied
  | conflict
  | allocated (success : Bool)
  | observed (stage : Stage) (starts : Nat) (held : Bool)
  deriving DecidableEq, FromJson, ToJson, Repr

private abbrev TaskProcess := IO.Process.Child { stdin := .piped, stdout := .piped, stderr := .inherit }

private structure Running where
  child : TaskProcess
  stopRequested : Bool := false

private structure Admission where
  permit : Permit
  stage : Stage := .pending
  running : Option Running := none

private structure Worker where
  capacities : ReservedStore
  admissions : Std.Mutex (Array Admission)
  executable : System.FilePath
  directory : System.FilePath

private def one : Permit := ⟨11, 0, 101, 5, 0, "first contained task"⟩
private def two : Permit := ⟨12, 0, 102, 5, 0, "second contained task"⟩
private def three : Permit := ⟨13, 0, 103, 5, 0, "third contained task"⟩

private def allocate (store : ReservedStore) (permit : Permit) : IO Bool := do
  match ← store.grant permit.key permit.operation permit.requestGrant with
  | .grant (.recorded (.granted stamp)) =>
    unless stamp == permit.assignment do throw (IO.userError "fixture lease has a different stamp")
    return true
  | .reservationRefused => return false
  | receipt => throw (IO.userError s!"unexpected reservation reply {repr receipt}")

private def admit (worker : Worker) (permit : Permit) : IO Reply := worker.admissions.atomically do
  let rows ← get
  if let some index := rows.findIdx? (fun row =>
      row.permit.key == permit.key && row.permit.assignment == permit.assignment) then
    let some row := rows[index]? | throw (IO.userError "admission index disappeared")
    if row.permit ≠ permit then return .conflict
    if decide (row.stage = .retired) then return .retired
    return .admitted ⟨index, permit⟩
  let some dispatch ← worker.capacities.dispatch permit.key | return .denied
  unless dispatch.operation == permit.operation && dispatch.claimant == permit.claimant &&
      dispatch.assignment == permit.assignment && dispatch.descriptor == permit.descriptor do
    return .denied
  let index := rows.size
  set (rows.push { permit })
  return .admitted ⟨index, permit⟩

private def Worker.taskFile (worker : Worker) (index : Nat) (suffix : String) : System.FilePath :=
  worker.directory / s!"task-{index}.{suffix}"

private def startTask (worker : Worker) (index : Nat) : IO Running := do
  let path := worker.taskFile index
  let child ← IO.Process.spawn {
    cmd := worker.executable.toString
    args := #[(path "starts").toString, (path "stopping").toString, (path "exit").toString]
    stdin := .piped
    stdout := .piped
    stderr := .inherit
  }
  unless (← child.stdout.getLine) == "started\n" do
    discard child.wait
    throw (IO.userError "external fixture task did not acknowledge its start")
  return { child }

private def start (worker : Worker) (handle : Handle) : IO Reply := worker.admissions.atomically do
  let rows ← get
  let some row := rows[handle.index]? | return .denied
  if row.permit ≠ handle.permit then return .denied
  match row.stage with
  | .retired | .stopped => return .denied
  | .running =>
    let some running := row.running | throw (IO.userError "running fixture task has no process")
    return if running.stopRequested then .denied else .alreadyStarted
  | .pending =>
    let task ← startTask worker handle.index
    set (rows.set! handle.index { row with stage := .running, running := some task })
    return .started

private def stop (worker : Worker) (handle : Handle) : IO Reply := worker.admissions.atomically do
  let rows ← get
  let some row := rows[handle.index]? | return .denied
  if row.permit ≠ handle.permit then return .denied
  let some running := row.running | return .denied
  unless running.stopRequested do
    running.child.stdin.putStr "stop\n"
    running.child.stdin.flush
    set (rows.set! handle.index { row with running := some { running with stopRequested := true } })
  return .stopping

private def join (worker : Worker) (handle : Handle) : IO Reply := worker.admissions.atomically do
  let rows ← get
  let some row := rows[handle.index]? | return .denied
  if row.permit ≠ handle.permit then return .denied
  if decide (row.stage = .stopped) then return .stopped
  let some running := row.running | return .denied
  let some status ← running.child.tryWait | return .busy
  unless status == 0 do throw (IO.userError s!"external fixture task exited with status {status}")
  set (rows.set! handle.index { row with stage := .stopped, running := none })
  return .stopped

private def retire (worker : Worker) (handle : Handle) : IO Reply := worker.admissions.atomically do
  let rows ← get
  let some row := rows[handle.index]? | return .denied
  if row.permit ≠ handle.permit then return .denied
  if decide (row.stage = .running) then return .busy
  -- Tombstone the exact handle before allowing its capacity to be reused.
  set (rows.set! handle.index { row with stage := .retired })
  discard <| worker.capacities.release handle.permit.key handle.permit.assignment
  return .retired

private def observe (worker : Worker) (handle : Handle) : IO Reply := worker.admissions.atomically do
  let some row := (← get)[handle.index]? | return .denied
  if row.permit ≠ handle.permit then return .denied
  let trace := worker.taskFile handle.index "starts"
  let contents ← if ← trace.pathExists then IO.FS.readFile trace else pure ""
  let starts := (contents.splitOn "\n").countP (fun line => !line.isEmpty)
  let held ← worker.capacities.held
  return .observed row.stage starts (held.contains (handle.permit.key, handle.permit.assignment))

private def handleCommand (worker : Worker) : Command → IO Reply
  | .admit permit _ => admit worker permit
  | .start handle => start worker handle
  | .stop handle => stop worker handle
  | .join handle => join worker handle
  | .retire handle => retire worker handle
  | .observe handle => observe worker handle
  | .allocate permit => do return .allocated (← allocate worker.capacities permit)

private def decode [FromJson α] (bytes : ByteArray) : Except String α := do
  let some text := String.fromUTF8? bytes | throw "expected a UTF-8 fixture message"
  fromJson? (← Json.parse text)

private def encode [ToJson α] (value : α) : ByteArray := (toJson value).compress.toUTF8

private def service := "hydra.lean.test.v1.WorkerAdmission"
private def method := "Command"

private def pauseReply (directory : System.FilePath) (marker gate : String) (handle : Handle) : IO Unit := do
  IO.FS.writeBinFile (directory / marker) (encode handle)
  let file ← IO.FS.Handle.mk (directory / gate) .read
  discard <| file.getLine

private def endpoint (worker : Worker) : Grpc.Server :=
  Grpc.Server.registerTyped .empty service method decode encode fun input => do
    let result ← handleCommand worker input
    -- The fault delays the transport response after its state change and outside the worker lock.
    match input, result with
    | .admit _ true, .admitted handle => pauseReply worker.directory "admitted" "reply-gate" handle
    | .start handle, .started =>
      if handle.permit = one then pauseReply worker.directory "started" "start-reply-gate" handle
    | _, _ => pure ()
    return (result, .ok)

private def call (channel : Grpc.Channel) (input : Command) : IO Reply := do
  let response ← Grpc.Channel.unary channel service method (encode input)
  unless response.status.code == .ok do throw (IO.userError response.status.message)
  IO.ofExcept ((decode response.message).mapError IO.userError)

private def expect (channel : Grpc.Channel) (input : Command) (expected : Reply) : IO Unit := do
  let reply ← call channel input
  unless reply = expected do throw (IO.userError s!"expected {repr expected}, got {repr reply}")

private def accept (channel : Grpc.Channel) (permit : Permit) (pause := false) : IO Handle := do
  let .admitted handle ← call channel (.admit permit pause)
    | throw (IO.userError "expected the held assignment's worker handle")
  unless handle.permit = permit do throw (IO.userError "admission changed the exact permit")
  return handle

private def recoverAdmission (channel : Grpc.Channel) : IO Handle := do
  let handle ← accept channel one
  expect channel (.observe handle) (.observed .pending 0 true)
  expect channel (.admit { one with descriptor := "changed" } false) .conflict
  expect channel (.allocate two) (.allocated false)
  return handle

private def recoverStart (channel : Grpc.Channel) : IO Unit := do
  let handle ← accept channel one
  expect channel (.start handle) .alreadyStarted
  expect channel (.observe handle) (.observed .running 1 true)
  expect channel (.retire { handle with index := handle.index + 100 }) .denied
  expect channel (.retire { handle with permit := { one with claimant := 299 } }) .denied
  expect channel (.retire handle) .busy
  expect channel (.observe handle) (.observed .running 1 true)
  expect channel (.stop handle) .stopping

private def beforeJoin (channel : Grpc.Channel) : IO Unit := do
  let handle ← accept channel one
  expect channel (.start handle) .denied
  expect channel (.join handle) .busy
  expect channel (.retire handle) .busy
  expect channel (.allocate two) (.allocated false)
  expect channel (.observe handle) (.observed .running 1 true)

private def joinTask (channel : Grpc.Channel) (handle : Handle) : IO Unit := do
  expect channel (.retire handle) .busy
  for _ in [0:200] do
    match ← call channel (.join handle) with
    | .stopped => return ()
    | .busy => IO.sleep 25
    | reply => throw (IO.userError s!"unexpected join response {repr reply}")
  throw (IO.userError "external fixture task did not exit after its gate opened")

private def finishFirst (channel : Grpc.Channel) : IO Unit := do
  let handle ← accept channel one
  joinTask channel handle
  expect channel (.observe handle) (.observed .stopped 1 true)
  expect channel (.allocate two) (.allocated false)
  expect channel (.retire handle) .retired
  expect channel (.retire handle) .retired
  expect channel (.observe handle) (.observed .retired 1 false)
  expect channel (.start handle) .denied

private def retirePending (channel : Grpc.Channel) : IO Handle := do
  expect channel (.allocate two) (.allocated true)
  let pending ← accept channel two
  expect channel (.observe pending) (.observed .pending 0 true)
  expect channel (.allocate three) (.allocated false)
  expect channel (.retire pending) .retired
  expect channel (.allocate three) (.allocated true)
  return pending

private def contendStart (channel : Grpc.Channel) (marker gate : System.FilePath) : IO Unit := do
  let current ← accept channel three
  IO.FS.writeFile marker "ready\n"
  let file ← IO.FS.Handle.mk gate .read
  unless (← file.getLine) == "start\n" do throw (IO.userError "expected a contender gate release")
  match ← call channel (.start current) with
  | .started => IO.println "started"
  | .alreadyStarted => IO.println "already-started"
  | reply => throw (IO.userError s!"unexpected contender response {repr reply}")

private def verifyRetired (channel : Grpc.Channel) (pending : Handle) : IO Unit := do
  let current ← accept channel three
  expect channel (.start pending) .denied
  expect channel (.observe pending) (.observed .retired 0 false)
  expect channel (.observe current) (.observed .running 1 true)
  expect channel (.stop current) .stopping

private def finishReused (channel : Grpc.Channel) : IO Unit := do
  let current ← accept channel three
  joinTask channel current
  expect channel (.retire current) .retired
  expect channel (.observe current) (.observed .retired 1 false)

private def portNumber (text : String) : IO UInt16 := do
  let some port := text.toNat? | throw (IO.userError "expected a port number")
  unless port > 0 && port < 65536 do throw (IO.userError "port must be in 1 through 65535")
  return port.toUInt16

private def serve (host port : String) (sqlite database executable directory : System.FilePath) : IO Unit := do
  let capacities ← ReservedSQLite.openStore sqlite database "one-contained-worker" 1
  for permit in [one, two, three] do capacities.reserve permit.key
  unless ← allocate capacities one do throw (IO.userError "fixture could not acquire its first slot")
  let worker : Worker := ⟨capacities, ← Std.Mutex.new #[], executable, directory⟩
  Grpc.Server.serveH2c (endpoint worker) { host, port := ← portNumber port }

private def client (host port : String) (scenario : Grpc.Channel → IO Unit) : IO Unit := do
  let channel ← Grpc.Channel.connectH2c host (← portNumber port)
  try scenario channel finally channel.close

def run : List String → IO Unit
  | ["serve", host, port, sqlite, database, executable, directory] =>
    serve host port sqlite database executable directory
  | ["lose-admission", host, port] => client host port fun channel => do
    let handle ← accept channel one true
    IO.println (toJson handle).compress
  | ["recover", host, port] => client host port fun channel => do
    let recovered ← recoverAdmission channel
    IO.println (toJson recovered).compress
  | ["lose-start", host, port] => client host port fun channel => do
    let handle ← accept channel one
    expect channel (.start handle) .started
    IO.println "start reply returned"
  | ["recover-start", host, port] => client host port recoverStart
  | ["before-join", host, port] => client host port beforeJoin
  | ["finish-first", host, port] => client host port finishFirst
  | ["retire-pending", host, port] => client host port fun channel => do
    let retired ← retirePending channel
    IO.println (toJson retired).compress
  | ["contend-start", host, port, marker, gate] => client host port fun channel =>
    contendStart channel marker gate
  | ["verify-retired", host, port, payload] => client host port fun channel => do
    verifyRetired channel (← IO.ofExcept ((decode payload.toUTF8).mapError IO.userError))
  | ["finish-reused", host, port] => client host port finishReused
  | _ => throw (IO.userError "expected a worker-admission test phase")

end HydraWorkerAdmissionTest

def main := HydraWorkerAdmissionTest.run
