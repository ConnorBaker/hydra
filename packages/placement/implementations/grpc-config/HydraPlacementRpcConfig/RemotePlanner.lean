module

public import Std.Net.Addr
public import Lean.Data.Json.FromToJson.Basic
public import HydraPlacementRpcConfig.Envelope

namespace Hydra.Scheduler

open Lean (FromJson)

/-- An external placement service speaking Hydra's native scheduler protocol. -/
public structure RemotePlanner where
  /-- A numeric IPv4 address or localhost. -/
  host : String
  /-- The h2c listener port. -/
  port : Nat
  /-- The maximum time budget requested by the caller. -/
  timeoutMs : Nat := 10000
  /-- The caller's accepted request and reply payload sizes. -/
  limits : Envelope.Limits := .default

public instance : FromJson RemotePlanner where
  fromJson? json := do
    let timeout ← json.getObjValAs? (Option Nat) "timeoutMs"
    return ⟨← json.getObjValAs? String "host", ← json.getObjValAs? Nat "port", timeout.getD 10000,
      ← Lean.fromJson? json⟩

/-- Validate connection and time limits before configuring an advisory client. -/
public def RemotePlanner.address (remote : RemotePlanner) : Except String Std.Net.SocketAddressV4 := do
  let host := if remote.host == "localhost" then "127.0.0.1" else remote.host
  let some address := Std.Net.IPv4Addr.ofString host
    | throw "planner host requires a numeric IPv4 address or localhost"
  unless 0 < remote.port && remote.port < UInt16.size do
    throw "planner port requires a port in 1 through 65535"
  unless 0 < remote.timeoutMs && remote.timeoutMs ≤ 60000 do
    throw "planner timeoutMs requires milliseconds in 1 through 60000"
  return ⟨address, remote.port.toUInt16⟩

end Hydra.Scheduler
