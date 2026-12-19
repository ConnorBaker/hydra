module

public import Grpc.Server
public import HydraFoundation.Hex

/-! A per-invocation correlation field carried outside the durable Submit
or Observe input. Its use assumes a trusted listener and intact responses. -/

public section

namespace Hydra.Controller.BuildIngress.Native.Correlation

private def name := Grpc.Metadata.ascii "x-hydra-ingress-call"

/-- One independent challenge per socket, including retries. -/
def fresh : IO ByteArray := do
  return (Hydra.Hex.encode (← IO.getRandomBytes 32)).toUTF8

/-- The same field travels on the request and on its response. -/
def field (token : ByteArray) : Hpack.HeaderField := ⟨name, token⟩

/-- Only the fixed-width lowercase hexadecimal profile can be reflected. -/
def valid (token : ByteArray) : Bool :=
  token.size == 64 && token.data.all fun byte =>
    (48 ≤ byte && byte ≤ 57) || (97 ≤ byte && byte ≤ 102)

private def reserved (h : Hpack.HeaderField) : Bool :=
  h.name == name || (String.fromUTF8? h.name).any (·.toLower == "x-hydra-ingress-call")

private def strip (headers : Array Hpack.HeaderField) :=
  headers.filter fun h => !reserved h

/-- Distinguish a standard request with no challenge from invalid metadata.
Identical duplicates and mixed-case variants are invalid. -/
def check (headers : Array Hpack.HeaderField) : Option (Option ByteArray) :=
  match headers.toList.filter reserved with
  | [] => some none
  | [f] => if f.name == name && valid f.value then some (some f.value) else none
  | _ => none

/-- Preserve all other gRPC metadata and the complete response body. -/
def echo (token : ByteArray) (response : H2.StreamResponse) : H2.StreamResponse :=
  { response with headers := response.headers.push (field token) }

/-- The deployment accepts standard clients. A malformed challenge fails
before dispatch. A partial input must not cause premature response headers. -/
def serve (handler : H2.StreamHandler) : H2.StreamHandler :=
  fun stream headers data ended sent => do
    match check headers with
    | none =>
      let status := Grpc.Status.invalidArgument "invalid BuildIngress call metadata"
      return { headers := Grpc.Metadata.trailersOnly status }
    | some none => handler stream headers data ended sent
    | some (some token) =>
      let reply ← handler stream (strip headers) data ended sent
      return if ended || reply.finished then echo token reply else reply

/-- Require one matching header, including on service refusals, and no
second challenge in trailers. Retain all other fields for unary decoding. -/
def accept (token : ByteArray) (response : H2.Response) : Option H2.Response :=
  if check response.headers = some (some token) ∧ check response.trailers = some none then
    some { response with headers := strip response.headers }
  else none

end Hydra.Controller.BuildIngress.Native.Correlation
