module

public import Lean.Data.Json.FromToJson.Basic
public import HydraFoundation.Config

/-! Application payload limits for the scheduler's protobuf exchange. The
transport has separate framing and buffering behavior. -/

namespace Hydra.Scheduler.Envelope

open Lean (FromJson)

/-- Default size of either encoded protobuf message. -/
public def defaultBytes : Nat := 256 * 1024

/-- The pinned native message decoder's default ceiling, before any narrower
application policy. -/
public def nativeMaxBytes : Nat := 4 * 1024 * 1024

/-- Per-endpoint limits for the decoded protobuf payloads, excluding gRPC
framing and compression. -/
public structure Limits where
  private mk ::
  /-- Maximum serialized request payload before framing and compression. -/
  requestBytes : Nat
  /-- Maximum serialized reply payload before framing and compression. -/
  replyBytes : Nat

/-- Keep both payloads within the supported native message ceiling. -/
public def Limits.checked (requestBytes replyBytes : Nat) : Except String Limits := do
  unless 0 < requestBytes && requestBytes ≤ nativeMaxBytes do
    throw s!"requestBytes must be in 1 through {nativeMaxBytes}"
  unless 0 < replyBytes && replyBytes ≤ nativeMaxBytes do
    throw s!"replyBytes must be in 1 through {nativeMaxBytes}"
  return ⟨requestBytes, replyBytes⟩

public def Limits.default : Limits := ⟨defaultBytes, defaultBytes⟩

/-- Default unary `Plan` payload window ceiling before falling back to positional upload. -/
public def Limits.plannerWindowBytes (limits : Limits) : Nat :=
  min limits.requestBytes defaultBytes

/-- Compressed request payload budget before the message frame. The wire
budget includes an allowance for compression overhead. -/
public def Limits.requestWireBytes (limits : Limits) : Nat :=
  min nativeMaxBytes (limits.requestBytes + 64 * 1024)

/-- Total HTTP/2 receive budget for one owned client connection, including
headers, control frames, message framing and compression overhead. -/
public def Limits.receiveWireBytes (limits : Limits) : Nat :=
  limits.replyBytes + 64 * 1024

public instance : FromJson Limits where
  fromJson? json := Hydra.Config.decodeObj json fun obj =>
    ((Prod.mk <$>
        Hydra.Config.optField (α := Nat) obj "requestBytes" <*>
        Hydra.Config.optField (α := Nat) obj "replyBytes").andThen fun (request, reply) =>
      Hydra.Config.Validate.ofExcept <|
        Limits.checked (request.getD defaultBytes) (reply.getD defaultBytes))

/-- Parse the two common scheduler server flags and preserve flags and
arguments belonging to the chosen executable. -/
public def Limits.parseOptions (arguments : List String) : Except String (Limits × List String) :=
  parse arguments none none []
where
  value (flag encoded : String) (prior : Option Nat) : Except String Nat := do
    unless prior.isNone do throw s!"duplicate {flag}"
    let some count := encoded.toNat? | throw s!"expected a decimal byte count after {flag}"
    return count
  parse : List String → Option Nat → Option Nat → List String →
      Except String (Limits × List String)
    | "--request-bytes" :: encoded :: rest, request, reply, other => do
      let request ← value "--request-bytes" encoded request
      parse rest (some request) reply other
    | "--reply-bytes" :: encoded :: rest, request, reply, other => do
      let reply ← value "--reply-bytes" encoded reply
      parse rest request (some reply) other
    | [flag], request, reply, other => do
      if flag == "--request-bytes" || flag == "--reply-bytes" then
        throw s!"expected a decimal byte count after {flag}"
      else
        parse [] request reply (flag :: other)
    | arg :: rest, request, reply, other => parse rest request reply (arg :: other)
    | [], request, reply, other => do
      let limits ← Limits.checked (request.getD defaultBytes) (reply.getD defaultBytes)
      return (limits, other.reverse)

end Hydra.Scheduler.Envelope
