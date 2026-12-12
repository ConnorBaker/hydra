module

public import Hydra.Agent.Control
public import Hydra.Completion.Reserved
public import Hydra.Denotation.GrantProposal
import all Init.System.ST

/-!
Drive an exact reservation through the worker control interface. The
worker owns launch and settlement. The controller can reconstruct the handle
from a current dispatch or the authoritative receipt for a retained grant
proposal. Recovery observes the same worker authority, including a replacement
that shares its durable execution boundary.
-/

namespace Hydra.Controller.WorkerDispatch

open Hydra.Agent.ExecutionAuthority (BindResult Settlement)
open Hydra.Completion (Key ReservedStore)
open Hydra.Completion.GrantRecovery (Result)
open Hydra.WorkerExecution (Phase StartResult)
open Hydra.Agent.Control (Command CompletionReply DispatchHandle Evidence Failure Reply Snapshot)

-- A private structure constructor would still allow clients to fill
-- the fields by type with the constructor tactic.
private opaque representation : Σ carrier : Type, DispatchHandle ≃ carrier :=
  ⟨_, Equiv.refl _⟩

/-- The public API obtains a grant from a dispatch observation or a
winning receipt. The caller supplies the store and must pair it with
the correct worker scope. A historical observation supplies identity
only. The worker checks current permission before launch. -/
public def Grant := representation.1

private def observed (handle : DispatchHandle) : Grant :=
  representation.2 handle

/-- The exact dispatch obtained from the supplied store. -/
public def Grant.handle (grant : Grant) : DispatchHandle :=
  representation.2.symm grant

/-- Read the currently runnable grant for one known generation. -/
public def current (authority : ReservedStore UInt64 UInt64 String Decision Read) (key : Key) :
    IO (Option Grant) := do
  return (← authority.dispatch key).map fun dispatch => observed ⟨key, dispatch⟩

/-- The result of recovering a particular original grant proposal. -/
public inductive Recovery where
  /-- The authority has no visible receipt for this call. -/
  | unobserved
  /-- The authority responded without a successful receipt for the exact call. -/
  | refused (receipt : Result)
  /-- The recorded comparison granted this exact dispatch. -/
  | granted (grant : Grant)

/-- Rebuild the original handle from an exact read-only receipt lookup.
This works after logical completion or takeover, when the old dispatch no
longer appears in the current runnable inventory. -/
public def recover (authority : ReservedStore UInt64 UInt64 String Decision Read)
    (call : Hydra.GrantProposal.Call UInt64 UInt64 String) :
    IO Recovery := do
  match ← authority.lookupGrantReceipt call.key call.operation call.request with
  | none => return .unobserved
  | some (.recorded (.granted assignment)) =>
    return .granted (observed ⟨call.key,
      ⟨call.operation, call.request.claimant, assignment, call.request.descriptor⟩⟩)
  | some receipt => return .refused receipt

private theorem observed_eq (handle : DispatchHandle) (grant : Grant) :
    observed handle = grant ↔ grant.handle = handle := by
  exact representation.2.eq_symm_apply.symm.trans eq_comm

private theorem read_bind {α β : Type} (act : IO α) (next : α → IO β) (s : ST.Internal.Void IO.RealWorld) :
    (act >>= next) s = match act s with
      | .ok value u => next value u
      | .error cause u => .error cause u := by
  change EST.bind act next s = _
  unfold EST.bind
  cases act s <;> rfl

private theorem read_pure {α : Type} (a : α) (s : ST.Internal.Void IO.RealWorld) :
    (pure a : IO α) s = .ok a s := rfl

variable {s t : ST.Internal.Void IO.RealWorld}

/-- A positive current observation recovers exactly the dispatch and key
from the supplied store, with no additional IO effects. -/
public theorem current_iff (authority : ReservedStore UInt64 UInt64 String Decision Read)
    (key : Key) (grant : Grant) :
    current authority key s = .ok (some grant) t ↔
      ∃ dispatch, authority.dispatch key s = .ok (some dispatch) t ∧ grant.handle = ⟨key, dispatch⟩ := by
  unfold current
  rw [read_bind]
  cases authority.dispatch key s with
  | error => simp
  | ok result => cases result <;> simp [read_pure, observed_eq, and_comm]

/-- A positive recovery is exactly a winning receipt for the full proposal.
The recovered handle carries its original claimant, assignment and work.
This observation says nothing about whether the hold remains current. -/
public theorem recover_iff (authority : ReservedStore UInt64 UInt64 String Decision Read)
    (call : Hydra.GrantProposal.Call UInt64 UInt64 String) (grant : Grant) :
    recover authority call s = .ok (.granted grant) t ↔
      ∃ assignment, authority.lookupGrantReceipt call.key call.operation call.request s =
          .ok (some (.recorded (.granted assignment))) t ∧
        grant.handle = ⟨call.key, ⟨call.operation, call.request.claimant, assignment, call.request.descriptor⟩⟩ := by
  unfold recover
  rw [read_bind]
  cases authority.lookupGrantReceipt call.key call.operation call.request s with
  | error => simp
  | ok result =>
    rcases result with _ | ⟨(_ | _)⟩ | _ | _ <;> simp [read_pure, observed_eq, and_comm]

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
  /-- A client adapter supplied a reply for a different operation. -/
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
  return observed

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
