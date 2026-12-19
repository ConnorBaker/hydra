module

public import HydraQueue.NamedEvaluationConsumer

public section

namespace Hydra.Controller.NamedEvaluationConsumer.JoinedRetry

open Hydra.Completion Hydra.Controller.RemoteEvaluationWork Hydra.Evaluator

/-- Retain these exact parameters across inspections in the same pinned
ledger and journal. The caller allocates the new identities across writers. -/
structure Intent where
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
@[expose] def Intent.call (intent : Intent) (descriptor : String) : GrantCall :=
  ⟨intent.old.key, intent.nextOperation,
    { intent.old.request with expected := some intent.assignment, descriptor }⟩

/-- Keep the named demand, profile and protected journal. A first-grant
descriptor would reuse the predecessor's already sealed journal attempt. -/
def Intent.successor (intent : Intent) (prior : Descriptor) : Except String (Descriptor × String) := do
  let next ← Descriptor.create ⟨prior.attempt.invocation, intent.nextAttempt⟩ prior.authority
    prior.profile prior.profileBinding.toUTF8 intent.nextToken (requiresAuthority := true)
  unless validReplacement prior next intent.old.operation intent.nextOperation do
    throw "retry requires a higher attempt and distinct token and grant operation"
  let binding ← ResourceReservation.Binding.decode intent.old.request.descriptor
  return (next, ← ResourceReservation.Binding.encode { binding with work := next.encode })

/-- Distinguish historical recovery from a conditional proposal. Neither
outcome executes retirement, acquisition or Start. -/
inductive Inspection where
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
def inspect {id : JournalAuthority.Id} (decode : ExecutionDecoder)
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

/-- Monadic callbacks for inspecting an opt-in joined-failure retry. -/
structure Ops (m : Type → Type) (authorityId : String) where
  /-- Confirm the predecessor grant and recover its descriptor and assignment. -/
  confirm : m (Option (Descriptor × Authorized.Assignment))
  /-- Look up any existing grant receipt for the conditional successor call. -/
  lookupReceipt : GrantCall → m (Option GrantRecovery.Result)
  /-- Observe the current reservation authority state for the parent key. -/
  authority : Key → m Authorized.Entry
  /-- Observe the attributed terminal seal on the predecessor journal. -/
  observeSeal : (prior : Descriptor) → prior.authority = authorityId → m (Option Seal)
  /-- Confirm physical quiescence for the attributed seal. -/
  quiescent : Seal → m Bool
  /-- Confirm the replacement attempt has not yet been used on the journal. -/
  unused : Journal.Attempt → m Bool

/-- Translate every callback of `JoinedRetry.Ops` along a natural transformation. -/
@[expose] def Ops.map {m n : Type → Type} (f : ∀ {α}, m α → n α)
    {authorityId : String} (ops : Ops m authorityId) : Ops n authorityId where
  confirm := f ops.confirm
  lookupReceipt := fun call => f (ops.lookupReceipt call)
  authority := fun key => f (ops.authority key)
  observeSeal := fun prior exact => f (ops.observeSeal prior exact)
  quiescent := fun x => f (ops.quiescent x)
  unused := fun attempt => f (ops.unused attempt)

/-- Polymorphic inspection over any effect monad `m`. -/
@[expose] def inspectM {m : Type → Type} [Monad m] {authorityId : String}
    (ops : Ops m authorityId) (intent : Intent) (authorize : Intent → Seal → Bool) :
    m Inspection := do
  let some (prior, recorded) ← ops.confirm | return .refused
  unless recorded = intent.assignment do return .refused
  let .ok (next, encoded) := intent.successor prior | return .refused
  let call := intent.call encoded
  match ← ops.lookupReceipt call with
  | some (.recorded (.granted n)) =>
    return if n = intent.assignment + 1 then .recorded n else .refused
  | some _ => return .refused
  | none =>
    unless (← ops.authority call.key) = .pending (some intent.assignment) do
      return .refused
    if exact : prior.authority = authorityId then
      let some evidence ← ops.observeSeal prior exact | return .refused
      let .commandFailed .. := evidence.terminal.outcome | return .refused
      unless evidence.joined.isSome && authorize intent evidence do return .refused
      unless ← ops.quiescent evidence do return .refused
      unless ← ops.unused next.attempt do return .refused
      return .proposed evidence call
    else return .refused

end Hydra.Controller.NamedEvaluationConsumer.JoinedRetry
