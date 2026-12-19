import HydraPlacementHighs.Highs
import HydraPlacementRpc.Grpc
import HydraPlacementRpcLaws.Grpc

/-! Exercise one configured planner against changing addresses without an
external resolver. Each listening backend runs the pinned HiGHS solver. -/

open Hydra.Scheduler Std.Async Std.Net

private def serviceName := "planner.hydra.svc.cluster.local"

private def expect (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def requireError (result : Except String α) (text : String) : IO Unit := do
  let .error cause := result | throw (IO.userError s!"expected planner error: {text}")
  expect (cause.contains text) s!"expected {text}, received {cause}"

private def openSocket (host : UInt8) (port : UInt16) (listen : Bool)
    (use : TCP.Socket.Server → SocketAddress → IO α) : IO α := do
  let server ← TCP.Socket.Server.mk
  try
    server.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 host, port⟩)
    if listen then server.listen 2
    use server (← server.getSockName)
  finally
    server.close

private def snapshot (id : String) : Snapshot :=
  ⟨id, #[⟨"cpu", 1, 0⟩], #[⟨id, .realization, #[⟨"eligible", "worker", #[1]⟩]⟩]⟩

private def serve (solver : Highs.Config) (listener : TCP.Socket.Server) (backend : String)
    (authorities : Array String)
    (calls : IO.Ref (Array (String × String))) : IO Unit :=
  (do
    for expected in authorities do
      let socket ← listener.accept
      try
        let cut ← IO.mkRef false
        let server := Hydra.Scheduler.Grpc.registerWithPlanner _root_.Grpc.Server.empty fun input => do
          calls.modify (·.push (backend, input.id))
          if backend == "A" && input.id == "handler-refusal" then
            return .error (.unavailable "planner A observed this request")
          if backend == "A" && input.id == "reply-lost" then
            cut.set true
            return .error (.unavailable "fixture hides this response")
          let .ok (.candidate incumbent .optimal) ← Highs.solve solver input
            | return .error (.internal "expected an optimal fixture plan")
          return .ok incumbent.val
        let handle : H2.StreamHandler := fun stream headers data endStream sent => do
          unless headers.isEmpty do
            let authority := headers.filterMap fun header =>
              if header.name == ":authority".toUTF8 then some header.value else none
            expect (authority == #[expected.toUTF8]) "resolved address replaced the HTTP authority"
          let response ← server.handlerFor none false stream headers data endStream sent
          if response.finished && (← cut.get) then socket.close
          return response
        (try
          H2.serveTransportAsync (H2.tcpTransportAsync socket) handle
        catch cause =>
          unless ← cut.get do throw cause)
      finally
        socket.close : Async Unit).block

def main (args : List String) : IO Unit := do
  let [highs, timeout] := args | throw (IO.userError "expected pinned HiGHS and timeout executables")
  let solver : Highs.Config := ⟨highs, timeout, 3000⟩
  openSocket 1 0 true fun serverA addressA => do
    let .v4 bound := addressA | throw (IO.userError "expected an IPv4 fixture socket")
    openSocket 2 bound.port true fun serverB addressB => do
      openSocket 3 bound.port false fun _ closedAddress => do
        let remote : RemotePlanner := {
          host := serviceName, port := bound.port.toNat, timeoutMs := 5000 }
        for host in ["", "planner:50080", "127.0.0.1\x00other", "planner..svc"] do
          expect (!(Hydra.Scheduler.Grpc.plannerEndpoint { remote with host }).isOk)
            "invalid planner host passed configuration"
        for invalid in [{ remote with port := 0 }, { remote with port := 65536 },
            { remote with timeoutMs := 0 }, { remote with timeoutMs := 60001 }] do
          expect (!(Hydra.Scheduler.Grpc.plannerEndpoint invalid).isOk)
            "invalid planner port or deadline passed configuration"
        let answers := #[#[addressA], #[], #[addressB], #[addressA, addressB], #[addressA, addressB],
          #[closedAddress, addressB], #[addressB, addressA]]
        let lookups ← IO.mkRef (#[] : Array (String × UInt16))
        let calls ← IO.mkRef (#[] : Array (String × String))
        let resolve : Hydra.Transport.Grpc.AddressResolver := fun host port => do
          let prior ← lookups.get
          lookups.modify (·.push (host, port))
          let some addresses := answers[prior.size]? | throw (IO.userError "unexpected planner lookup")
          return addresses
        let plan ← Hydra.Scheduler.Grpc.configuredPlanner remote resolve
        let peerA ← IO.asTask (prio := .dedicated)
          (serve solver serverA "A" #[serviceName, serviceName, serviceName, "localhost"] calls)
        let peerB ← IO.asTask (prio := .dedicated)
          (serve solver serverB "B" #[serviceName, serviceName, serviceName] calls)
        let check := fun (adviser : Snapshot → IO (Except String Snapshot.Plan)) id => do
          let input := snapshot id
          let advice ← IO.ofExcept (← adviser input)
          IO.ofExcept (input.validate advice)
          expect (advice.snapshotId == id && advice.selected.map (·.requestId) == #[id])
            "planner changed the request or eligible offer"
        check plan "prior"
        requireError (← plan (snapshot "unknown")) "the endpoint resolver returned no addresses"
        check plan "replacement"
        requireError (← plan (snapshot "handler-refusal")) "planner A observed this request"
        let .error lost ← plan (snapshot "reply-lost")
          | throw (IO.userError "a lost reply fell through to another planner")
        expect (lost.contains "remote planner:" && !(lost.contains "fixture hides this response"))
          s!"expected a lost response, received {lost}"
        check plan "tcp-fallback"
        let cap ← IO.ofExcept (Envelope.Limits.checked Envelope.defaultBytes 1)
        let narrow ← Hydra.Scheduler.Grpc.configuredPlanner { remote with limits := cap } resolve
        requireError (← narrow (snapshot "reply-limit")) "too large"
        let localhost ← Hydra.Scheduler.Grpc.configuredPlanner { remote with host := "localhost" }
          fun _ _ => throw (IO.userError "localhost reached the resolver")
        check localhost "legacy-localhost"
        IO.ofExcept (← IO.wait peerA)
        IO.ofExcept (← IO.wait peerB)
        expect ((← lookups.get) == Array.replicate answers.size (remote.host, bound.port))
          "fresh requests did not resolve the original service name and port"
        expect ((← calls.get) == #[("A", "prior"), ("B", "replacement"),
          ("A", "handler-refusal"), ("A", "reply-lost"), ("B", "tcp-fallback"),
          ("B", "reply-limit"), ("A", "legacy-localhost")])
          "the planner reused an address or retried after a handler received the request"
        let budget ← IO.ofExcept (Envelope.Limits.checked 1 Envelope.defaultBytes)
        let small ← Hydra.Scheduler.Grpc.configuredPlanner { remote with limits := budget } resolve
        requireError (← small (snapshot "oversized")) "scheduler request is too large"
        expect ((← lookups.get).size == answers.size) "an oversized request entered resolution"
        let began ← IO.mkRef false
        let finished ← IO.mkRef false
        let delayed ← Hydra.Scheduler.Grpc.configuredPlanner { remote with timeoutMs := 200 }
          fun _ _ => do
            began.set true
            Std.Async.sleep (.ofNat 2000)
            finished.set true
            return #[addressA]
        requireError (← delayed (snapshot "late")) "gRPC deadline expired"
        expect ((← began.get) && !(← finished.get)) "the deadline did not interrupt address resolution"
