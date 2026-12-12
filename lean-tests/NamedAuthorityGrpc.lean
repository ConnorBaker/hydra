import Hydra.Agent.NamedAuthority.Grpc

/-! Reuse the same dispatch across invocations, including the ambiguous
case in which the first claim committed and the worker retries. -/

open Hydra.Agent.NamedAuthority
open Hydra.Agent.NamedAuthority.Grpc
open Hydra.Agent.Control (DispatchHandle)

private def held : DispatchHandle := ⟨⟨2, 3⟩, ⟨4, 5, 2 ^ 80, "profile"⟩⟩
private def route : Route :=
  ⟨String.ofList (List.replicate 64 'a'), String.ofList (List.replicate 64 'b'), 5⟩
private def token (n : UInt8) := ByteArray.mk (Array.replicate 32 n)

private def casesByTag : List (Command × Reply) := [
  (.verify, .verified), (.permission held, .permission .unknown),
  (.permission held, .permission .unrecorded), (.permission held, .permission .claimed),
  (.permission held, .permission .retiredUnused), (.permission held, .permission .retiredClaimed),
  (.current held, .current true), (.current held, .current false),
  (.claim held, .claim .acquired), (.claim held, .claim .alreadyClaimed), (.claim held, .claim .refused),
  (.retire held, .retire .unused), (.retire held, .retire .claimed), (.retire held, .retire .unavailable),
  (.resolve held .succeeded, .resolve .committed), (.resolve held .failed, .resolve .alreadyCommitted),
  (.resolve held .cancelled, .resolve .conflict), (.resolve held .failed, .resolve .unknown),
  (.resolve held .succeeded, .resolve .stale), (.release held, .release true), (.release held, .release false)]

def main : IO Unit := do
  for (cmd, expected) in casesByTag, tag in [1:22] do
    let request := encodeRequest (token 0) route cmd
    let (bytes, status) ← handle (fun observed command => do
      unless (observed, command) = (route, cmd) do throw (IO.userError "changed request")
      return expected) request
    let decoded ← IO.ofExcept (decodeReply request bytes)
    let reply ← IO.ofExcept (hydra_authority_v1.AuthorityReply.decode bytes)
    unless status.code == .ok && decoded == expected && reply.result.toNat == tag do
      throw (IO.userError s!"changed authority result {tag}")
    for other in [encodeRequest (token 1) route cmd,
        encodeRequest (token 0) { route with scope := route.history } cmd,
        encodeRequest (token 0) { route with history := route.scope } cmd] do
      if let .ok _ := decodeReply other bytes then throw (IO.userError "replayed receipt")
  let claim := encodeRequest (token 0) route (.claim held)
  for bad in [claim ++ ByteArray.mk #[40, 4], encodeRequest (token 0) {route with claimant := 6} (.claim held)] do
    let called ← IO.mkRef false
    let (_, status) ← handle (fun _ _ => do called.set true; return .claim .acquired) bad
    if (← called.get) || status.code == .ok then throw (IO.userError "malformed claim admitted")
  let claimed ← IO.mkRef false
  let interrupted : Call := fun _ _ => do
    let prior ← claimed.modifyGet fun before => (before, true)
    unless prior do throw (IO.userError "reply lost after claim")
    return .claim .alreadyClaimed
  let (empty, lost) ← handle interrupted claim
  unless lost.code == .unavailable && empty.isEmpty do throw (IO.userError "ambiguous claim acknowledged")
  let retry := encodeRequest (token 1) route (.claim held)
  let (receipt, status) ← handle interrupted retry
  let .claim .alreadyClaimed ← IO.ofExcept (decodeReply retry receipt)
    | throw (IO.userError "lost reply enabled a second launch")
  unless status.code == .ok do throw (IO.userError "retry unconfirmed")
  let release := encodeRequest (token 0) route (.release held)
  for call in ([(fun _ _ => pure (.claim .acquired)), (fun _ _ => throw (IO.userError "lost"))] : List Call) do
    let (bytes, status) ← handle call release
    if status.code == .ok || !bytes.isEmpty then throw (IO.userError "unconfirmed release acknowledged")
  if let .ok _ := decodeReply release (encodeReply release (.claim .acquired)) then
    throw (IO.userError "wrong operation accepted")
  IO.println "Named authority checked all 21 result tags and rejected replay and ambiguous release"
