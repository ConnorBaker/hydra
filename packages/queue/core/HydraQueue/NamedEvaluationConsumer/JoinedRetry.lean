module

public import HydraQueue.NamedEvaluationConsumer

namespace Hydra.Controller.NamedEvaluationConsumer.JoinedRetry

open Hydra.Completion Hydra.Controller.RemoteEvaluationWork Hydra.Evaluator

/-- Retain these exact parameters across inspections in the same pinned
ledger and journal. The caller allocates the new identities across writers. -/
public structure Intent where
  /-- Original charged grant, including key, operation and claimant. -/
  old : GrantCall
  /-- Assignment from the original grant receipt. -/
  assignment : Authorized.Assignment
  /-- Higher attempt in the same invocation. -/
  nextAttempt : UInt64
  /-- Distinct grant operation. -/
  nextOperation : UInt64
  /-- Fresh producer token. -/
  nextToken : ByteArray

/-- A conditional successor always compares the predecessor stamp. -/
@[expose] public def Intent.call (intent : Intent) (descriptor : String) : GrantCall :=
  ⟨intent.old.key, intent.nextOperation,
    { intent.old.request with expected := some intent.assignment, descriptor }⟩

/-- Keep the named demand, profile and protected journal. A first-grant
descriptor would reuse the predecessor's already sealed journal attempt. -/
public def Intent.successor (intent : Intent) (prior : Descriptor) : Except String (Descriptor × String) := do
  let next ← Descriptor.create ⟨prior.attempt.invocation, intent.nextAttempt⟩ prior.authority
    prior.profile prior.profileBinding.toUTF8 intent.nextToken (requiresAuthority := true)
  unless validReplacement prior next intent.old.operation intent.nextOperation do
    throw "retry requires a higher attempt and distinct token and grant operation"
  let binding ← ResourceReservation.Binding.decode intent.old.request.descriptor
  return (next, ← ResourceReservation.Binding.encode { binding with work := next.encode })

/-- Distinguish historical recovery from a conditional proposal. Neither
outcome executes retirement, acquisition or Start. -/
public inductive Inspection where
  /-- An absent prerequisite or an incompatible receipt. -/
  | refused
  /-- Exact earlier grant receipt, without any assertion of current ownership. -/
  | recorded (assignment : Authorized.Assignment)
  /-- Candidate for retirement without resolution and subsequent comparison. -/
  | proposed (evidence : Seal) (successor : GrantCall)

/-- Inspect an opt-in command against one retained history. The caller's
authorization must independently approve retry and abstention for this
exact authenticated seal. A separate quiescence callback checks physical
evidence for the whole occurrence. Neither a diagnostic nor a decoded join
marker suffices. A historical receipt alone never authorizes a new effect.
Read and quiescence callbacks must be observational. The caller
must establish headless enrollment and coordinate ownership, capacity and
freshness with all writers. Ordinary one-shot settlement and replacement
remain unchanged. -/
public def inspect {id : JournalAuthority.Id} (decode : ExecutionDecoder)
    (store : ResourceReservation.Store) (route : Protected E id)
    (quiescent : Seal → IO Bool) (intent : Intent) (authorize : Intent → Seal → Bool) :
    IO Inspection := do
  let .ok (prior, recorded) ← NamedCapacity.confirm store (.bound route) intent.old
    | return .refused
  unless recorded = intent.assignment do return .refused
  let .ok (next, encoded) := intent.successor prior | return .refused
  let call := intent.call encoded
  match ← store.authority.lookupGrantReceipt call.key call.operation call.request with
  | some (.recorded (.granted n)) =>
    return if n = intent.assignment + 1 then .recorded n else .refused
  | some _ => return .refused
  | none =>
    unless (← store.authority.authority call.key) = .pending (some intent.assignment) do
      return .refused
    if exact : prior.authority = id.val then
      let .ok (some evidence) ← observeSeal decode (descriptor := prior) (.bound route exact)
          intent.old intent.assignment | return .refused
      let .commandFailed .. := evidence.terminal.outcome | return .refused
      unless evidence.joined.isSome && authorize intent evidence do return .refused
      unless ← quiescent evidence do return .refused
      let .unknown ← route.reader.reader.readPage next.attempt 0 1 | return .refused
      return .proposed evidence call
    else return .refused

end Hydra.Controller.NamedEvaluationConsumer.JoinedRetry
