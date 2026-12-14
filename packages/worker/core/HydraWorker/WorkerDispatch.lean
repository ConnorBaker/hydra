module

public import HydraWorker.WorkerDispatch.Grant

/-!
Drive an exact reservation through the worker control interface. The
worker owns launch and settlement. The controller can reconstruct the handle
from a current dispatch or the authoritative receipt for a retained grant
proposal. Recovery observes the same worker authority, including a replacement
that shares its durable execution boundary.
-/

namespace Hydra.Controller.WorkerDispatch

open Hydra.Agent.ExecutionAuthority (BindResult Settlement)
open Hydra.WorkerExecution (Phase StartResult)
open Hydra.Agent.Control (Command CompletionReply DispatchHandle Evidence Failure Reply Snapshot)

/-- One callable route to the configured authority for the exact grant. Its
adapter must reach the same reservation ledger and protecting worker scope.
The lower-level `send` accepts a handle directly. A grant observed through a
caller-supplied store cannot authenticate that route or authorize an effect. -/
public structure Client where
  /-- Submit a logical command or return the adapter's observed failure. -/
  send : DispatchHandle → Command → BaseIO (Except Failure Reply)

/-- An unbound worker transport. A named consumer supplies the checked
reservation scope with each command. A client already bound to an unrelated
ledger cannot stand in for this interface. -/
public structure ScopedTransport where
  /-- Send and correlate the reply under the exact supplied scope. -/
  send : String → DispatchHandle → Command → BaseIO (Except Failure Reply)

/-- A cut may occur before or after the worker's effect. -/
public inductive Error where
  /-- The command result was unavailable or could not be validated. -/
  | command (sent : Command) (failure : Failure)
  /-- A reply mismatched the command or its reported phase. -/
  | unexpectedReply (sent : Command) (reply : Reply)
  /-- The caller's evidence policy raised an error before issuing completion. -/
  | evidencePolicy (cause : IO.Error)

private def Client.call (client : Client) (grant : Grant) (command : Command) :
    ExceptT Error IO Reply := ExceptT.mk do
  return (← client.send grant.handle command).mapError (.command command)

private def Client.bind (client : Client) (grant : Grant) : ExceptT Error IO BindResult := do
  let reply ← client.call grant .bind
  let .binding binding := reply | throw (.unexpectedReply .bind reply)
  return binding

private def Client.observe (client : Client) (grant : Grant) :
    ExceptT Error IO (Option Snapshot) := do
  let reply ← client.call grant .observe
  let .observation observed := reply | throw (.unexpectedReply .observe reply)
  if observed.all Snapshot.replyFitsPhase then return observed
  else throw (.unexpectedReply .observe reply)

/-- What a single advance of the grant observed. A returned local result
supplies no physical settlement evidence. -/
public inductive Progress where
  /-- The worker could not attach this grant. -/
  | unbound (binding : BindResult)
  /-- The latest snapshot and any replies from starting or proposing completion. -/
  | observed (snapshot : Option Snapshot) (start : Option StartResult)
      (completion : Option CompletionReply)
  deriving DecidableEq, Repr

private def Client.propose (client : Client) (grant : Grant) (accept : Evidence → IO Bool)
    (observed : Option Snapshot) (started : Option StartResult) : ExceptT Error IO Progress := do
  let some (.ok evidence) := observed.bind (·.localReply)
    | return .observed observed started none
  match ← (accept evidence).toBaseIO with
  | .error cause => throw (.evidencePolicy cause)
  | .ok false => return .observed observed started none
  | .ok true =>
    let reply ← client.call grant (.complete evidence)
    let .completion completion := reply | throw (.unexpectedReply (.complete evidence) reply)
    return .observed observed started (some completion)

/-- Advance a held grant once. Only a pending worker binding triggers a
start. An active binding recovered after replacement can have no local
result. A caller can retry a lost reply by recovering and advancing the exact
grant again. A local failure remains an observation for policy. -/
public def Client.advance (client : Client) (grant : Grant) (accept : Evidence → IO Bool) :
    IO (Except Error Progress) := ExceptT.run do
  let binding ← client.bind grant
  unless binding = .bound do return .unbound binding
  let mut observed ← client.observe grant
  let mut started := none
  if observed.any (fun snapshot => snapshot.phase == .pending) then
    let reply ← client.call grant .start
    let .start result := reply | throw (.unexpectedReply .start reply)
    started := some result
    observed ← client.observe grant
  client.propose grant accept observed started

/-- What an explicit retirement request observed. -/
public inductive Retirement where
  /-- The worker could not attach this grant. -/
  | unbound (binding : BindResult)
  /-- No positive quiescence or settlement was observed. -/
  | unconfirmed (phase : Option Phase)
  /-- The worker's response to settlement following a positive observation. -/
  | settlement (receipt : Settlement)
  deriving DecidableEq, Repr

/-- Disable future starts and ask the worker boundary to confirm the exact
attempt. Only an observed quiescent or settled phase authorizes a settlement
request. A failed or uncertain call leaves its later effects to exact replay. -/
public def Client.retire (client : Client) (grant : Grant) :
    IO (Except Error Retirement) := ExceptT.run do
  let binding ← client.bind grant
  unless binding = .bound do return .unbound binding
  let revoked ← client.call grant .revoke
  let .phase phase := revoked | throw (.unexpectedReply .revoke revoked)
  unless phase.isSome do return .unconfirmed phase
  let observed ← client.call grant .confirmQuiescence
  let .phase phase := observed | throw (.unexpectedReply .confirmQuiescence observed)
  match phase with
  | some .quiescent | some .settled =>
    let reply ← client.call grant .settle
    let .settlement result := reply | throw (.unexpectedReply .settle reply)
    return .settlement result
  | _ => return .unconfirmed phase

end Hydra.Controller.WorkerDispatch
