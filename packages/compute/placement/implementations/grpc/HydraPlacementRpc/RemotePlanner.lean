module

public import Std.Net.Addr
import Std.Http.Data.URI.Basic
public import Lean.Data.Json.FromToJson.Basic
public import HydraPlacementRpc.Envelope
import HydraFoundation.Config

namespace Hydra.Scheduler

open Lean (FromJson)

/-- An external placement service speaking Hydra's native scheduler protocol. -/
public structure RemotePlanner where
  /-- A numeric IPv4 address or a DNS hostname. -/
  host : String
  /-- The h2c listener port. -/
  port : Nat
  /-- The maximum time budget requested by the caller. -/
  timeoutMs : Nat := 10000
  /-- The caller's accepted request and reply payload sizes. -/
  limits : Envelope.Limits := .default

public instance : FromJson RemotePlanner where
  fromJson? json := Hydra.Config.decodeObj json fun obj =>
    (fun host port timeout limits => ⟨host, port, timeout.getD 10000, limits⟩) <$>
      Hydra.Config.field obj "host" <*>
      Hydra.Config.field obj "port" <*>
      Hydra.Config.optField (α := Nat) obj "timeoutMs" <*>
      Hydra.Config.Validate.ofExcept (Lean.fromJson? json)

/-- Validate the configured host and limits without performing name resolution. -/
public def RemotePlanner.checkedPort (remote : RemotePlanner) : Except String UInt16 := do
  unless (Std.Net.IPv4Addr.ofString remote.host).isSome ||
      (Std.Http.URI.DomainName.ofString? remote.host).isSome do
    throw "planner host requires a numeric IPv4 address or DNS hostname"
  unless 0 < remote.port && remote.port < UInt16.size do
    throw "planner port requires a port in 1 through 65535"
  unless 0 < remote.timeoutMs && remote.timeoutMs ≤ 60000 do
    throw "planner timeoutMs requires milliseconds in 1 through 60000"
  return remote.port.toUInt16

end Hydra.Scheduler
