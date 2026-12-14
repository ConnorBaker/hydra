import HydraWorkerRpc.Grpc
import HydraCompletionSQLite.Reserved
import HydraTransport.Grpc.Connection

open Hydra.Transport.Grpc (UnaryChannel)

open Hydra.Agent.Grpc Hydra.Completion

private def expect [DecidableEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  unless actual = expected do
    throw (IO.userError s!"{label}: expected {repr expected}, got {repr actual}")

private def handle : DispatchHandle := ⟨⟨22, 0⟩, ⟨31, 12, 0, "grpc-origin"⟩⟩

private def seed (sqlite path pool : String) : IO Unit := do
  let ledger ← ReservedSQLite.openStore sqlite path pool 1
  ledger.reserve handle.key
  expect "grant held profile"
    (← ledger.grant handle.key handle.dispatch.operation ⟨handle.dispatch.claimant, none, "grpc-origin"⟩)
    (.grant (.recorded (.granted 0)))

private def verify (sqlite path pool : String) : IO Unit := do
  let ledger ← ReservedSQLite.openStore sqlite path pool 1
  expect "committed success" (← ledger.read handle.key) (.terminal .succeeded)
  expect "physical reservation still held" (← ledger.held) #[(handle.key, handle.dispatch.assignment)]

private def command (channel : UnaryChannel) (op : Command) : IO Reply := do
  match ← callOn channel ⟨handle, op⟩ with
  | .ok reply => return reply
  | .error (.transport cause) => throw cause
  | .error (.status status) => throw (IO.userError status.message)
  | .error (.invalidRequest reason) | .error (.invalidReply reason) => throw (IO.userError reason)

private def awaitOutput (channel : UnaryChannel) : IO Evidence := do
  for _ in [0:1200] do
    match ← command channel .observe with
    | .observation (some ⟨_, some (.ok evidence)⟩) => return evidence
    | .observation (some ⟨_, none⟩) => IO.sleep 50
    | _ => throw (IO.userError "worker did not keep the bound realization")
  throw (IO.userError "timed out awaiting named Nix output")

private def drive (host : String) (port : UInt16) (drv output : String) : IO Unit := do
  UnaryChannel.withH2c host port fun channel => do
    expect "bind requested profile" (← command channel .bind) (.binding .bound)
    expect "start named realization" (← command channel .start) (.start .started)
    expect "observe exact repeated start" (← command channel .start) (.start .existing)
    let evidence ← awaitOutput channel
    expect "exact named output evidence" evidence ⟨drv, "out", output⟩
    expect "complete checked realization" (← command channel (.complete evidence))
      (.completion (.decided .committed))
    expect "replay exact logical completion" (← command channel (.complete evidence))
      (.completion (.decided .alreadyCommitted))
    expect "revocation preserves physical occupancy" (← command channel .revoke) (.phase (some .stopping))
    expect "local return supplies no positive quiescence observation"
      (← command channel .confirmQuiescence) (.phase (some .stopping))
    expect "settlement remains blocked" (← command channel .settle) (.settlement .busy)

def main : List String → IO Unit
  | ["seed", sqlite, path, pool] => seed sqlite path pool
  | ["verify", sqlite, path, pool] => verify sqlite path pool
  | ["drive", host, port, drv, output] => do
    let some number := port.toNat? | throw (IO.userError "expected a decimal worker port")
    drive host number.toUInt16 drv output
  | _ => throw (IO.userError "expected seed, verify, or drive arguments")
