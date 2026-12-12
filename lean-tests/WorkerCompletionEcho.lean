import Hydra.Controller.WorkerDispatch.Grpc

/-! Replay a successful transport observation against other worker commands.
The scope and handle alone do not distinguish two proposed output records. -/

open Hydra.Agent.Control (DispatchHandle Evidence Reply)
open Hydra.Controller.WorkerDispatch (Client)
open hydra_worker_v1 (ControlRequest ControlReply)

private def handle : DispatchHandle := ⟨⟨3, 5⟩, ⟨7, 11, 13, "profile"⟩⟩
private def output : Evidence := ⟨"/store/demo.drv", "out", "/store/demo"⟩

private def client (scope : String) (reply : ByteArray → IO ByteArray) : Client :=
  Client.viaGrpc (fun _ _ request => do
    return ⟨.ok, ← reply request, #[], Grpc.Metadata.trailersOnly .ok⟩) scope

private def echo (bytes : ByteArray) (result : UInt32) : IO ControlReply := do
  let request ← IO.ofExcept (ControlRequest.decode bytes)
  return { dispatch := request.dispatch, operation := request.operation, result := result,
           evidence := request.evidence, reservation_scope := request.reservation_scope }

private def reject (scope : String) (bytes : ByteArray) (dispatch := handle) (evidence := output) : IO Unit := do
  let route := client scope (fun _ => pure bytes)
  let .error (.unobserved _) ← route.send dispatch (.complete evidence)
    | throw (IO.userError "a mismatched completion response was usable")

private def checkStatus (scope : String) (code : UInt32) (expected : Reply) : IO Unit := do
  let captured ← IO.mkRef (none : Option ControlReply)
  let route := client scope fun request => do
    let reply ← echo request code
    captured.set (some reply)
    return reply.encode
  let .ok result ← route.send handle (.complete output)
    | throw (IO.userError "the exact completion response was rejected")
  unless result == expected do throw (IO.userError "completion status changed")
  let some reply ← captured.get | throw (IO.userError "missing recorded response")
  for changed in [{ output with derivationPath := "/store/other.drv" },
      { output with outputName := "dev" }, { output with outputPath := "/store/other" }] do
    reject scope reply.encode handle changed
  reject scope reply.encode { handle with dispatch.claimant := 29 }
  reject (if scope.isEmpty then String.ofList (List.replicate 64 'a') else "") reply.encode
  -- Earlier workers omitted the completion echo.
  reject scope { reply with evidence := ByteArray.empty }.encode
  -- An overflowing varint that truncates to this exact status on decode.
  let bytes := reply.encode
  let offset := reply.dispatch.size + 5
  unless bytes[offset]? == some code.toUInt8 do throw (IO.userError "unexpected fixture field order")
  reject scope (bytes.extract 0 offset ++ ByteArray.mk #[code.toUInt8 + 128,128,128,128,128,128,128,128,128,2]
    ++ bytes.extract (offset + 1) bytes.size)

private def checkLimit : IO Unit := do
  let large := { handle with dispatch.descriptor := String.ofList (List.replicate 16384 'x') }
  let path := String.ofList (List.replicate 16000 'y')
  let size ← IO.mkRef 0
  let route := client "" fun request => do
    size.set request.size
    return (← echo request 8).encode
  let send := fun path => route.send large (.complete { output with outputPath := path })
  let .ok (.completion (.decided .committed)) ← send path
    | throw (IO.userError "large completion failed")
  let full := path ++ String.ofList (List.replicate (32768 - (← size.get)) 'y')
  let .ok (.completion (.decided .committed)) ← send full
    | throw (IO.userError "maximum request lost its completion echo")
  unless (← size.get) == 32768 do throw (IO.userError "fixture missed the exact request limit")
  let .error (.invalidRequest _) ← send (full ++ "y")
    | throw (IO.userError "reply allowance increased the request limit")

def main : IO Unit := do
  for scope in ["", String.ofList (List.replicate 64 'b')] do
    for (code, reply) in ([(3, .completion (.decided .conflict)), (7, .completion .unknown),
        (8, .completion (.decided .committed)), (9, .completion (.decided .alreadyCommitted)),
        (10, .completion (.decided .stale)), (11, .completion .noReply), (12, .completion .abstained),
        (16, .completion (.decided .unknown))] : List (UInt32 × Reply)) do
      checkStatus scope code reply
  checkLimit
  IO.println "Worker completion responses matched the submitted evidence"
