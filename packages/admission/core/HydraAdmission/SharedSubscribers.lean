module

public import HydraAuthority.SharedAdmission
public import HydraAuthority.Prelaunch
public import HydraSessions.AuthorityCall.Projection
import all HydraSessions.AuthorityCall
import all Init.System.ST
import HydraFoundation.EST

/-! Authority calls for a closed group. Authenticate every retry against
the retained execution and complete roster. A receipt needs its own verifier.
Neither a subscriber nor a delivery receipt attests to physical quiescence. -/

namespace Hydra.Controller.SharedSubscribers

open Completion SharedAdmission Protocol
open AuthorityCall (Projected projected_iff Value)

/-- Bind commands to one history and immutable terms, including the initial
assignment request. A new generation or a fresh history needs a new scope. -/
public structure Scope where
  history : String
  call : GrantProposal.Call UInt64 UInt64 String
  members : List (Subscriber String String)
  deriving DecidableEq

public inductive Change (Receipt : Type) where
  | register
  | withdraw (key : Key)
  | acknowledge (key : Key) (token : String) (receipt : Receipt)

public structure Request (Credential Receipt : Type) where
  scope : Scope
  credential : Credential
  change : Change Receipt

/-- Admission checks the principal's authority to register the complete
compatible roster and to permit cancellation of unused work. The receipt
verifier checks actual delivery for the exact key. -/
public structure Policy (Credential Receipt : Type) where
  authenticate : Request Credential Receipt → Option String
  admit : Scope → String → Bool
  interruptUnused : Scope → Bool
  /-- Lifetime permission for this closed scope to prevent a guarded offer
  before any producer wins. Ordinary leases cannot be prevented. -/
  preventOffered : Scope → Bool := fun _ => false
  delivered : Scope → String → Key → String → Receipt → Bool

variable {Credential Receipt : Type}

/-- Resolve the caller from the authenticated command. -/
@[expose] public def authorize (policy : Policy Credential Receipt) (scope : Scope)
    (q : Request Credential Receipt) : Option String := do
  guard (q.scope = scope)
  let principal ← policy.authenticate q
  match q.change with
  | .register => guard (policy.admit scope principal && policy.interruptUnused scope)
  | .withdraw key =>
    guard (scope.members.any fun m => decide (m.key = key ∧ m.owner = principal))
  | .acknowledge key token receipt =>
    guard (scope.members.any fun m => decide (m.key = key ∧ m.occurrence = token))
    guard (policy.delivered scope principal key token receipt)
  return principal

/-- Refusal makes no provider call. A lost reply to an authorized command
leaves its outcome unknown. The caller can retry the same request. -/
public def submit (policy : Policy Credential Receipt) (scope : Scope)
    (apply : String → Change Receipt → IO Unit) (q : Request Credential Receipt) : IO Bool :=
  match authorize policy scope q with
  | none => pure false
  | some principal => do
    apply principal q.change
    return true

variable (policy : Policy Credential Receipt) (scope : Scope)

public theorem withdraw_iff (credential : Credential) (requested : Scope)
    (key : Key) (principal : String) :
    authorize policy scope ⟨requested, credential, .withdraw key⟩ = some principal ↔
      requested = scope ∧
      policy.authenticate ⟨requested, credential, .withdraw key⟩ = some principal ∧
      ∃ member ∈ scope.members, member.key = key ∧ member.owner = principal := by
  simp [authorize, guard, Option.bind_eq_some_iff]

/-- A positive reply witnesses the exact authenticated provider call,
including its input and output state. -/
public theorem submit_success_iff (apply : String → Change Receipt → IO Unit)
    (q : Request Credential Receipt) (start finish : ST.Internal.Void IO.RealWorld) :
    submit policy scope apply q start = .ok true finish ↔
      ∃ principal, authorize policy scope q = some principal ∧
        apply principal q.change start = .ok () finish := by
  unfold submit
  cases authorized : authorize policy scope q with
  | none =>
    change EST.Out.ok (ε := IO.Error) false start = EST.Out.ok true finish ↔ _
    simp
  | some principal =>
    simp only [Option.some.injEq, exists_eq_left']
    constructor
    · intro returned
      obtain ⟨_, state, effect, value⟩ := EST.bind_ok.mp returned
      change EST.Out.ok (ε := IO.Error) true state = EST.Out.ok true finish at value
      cases value
      exact effect
    · intro effect
      exact EST.bind_ok.mpr ⟨(), finish, effect, rfl⟩

/-- Every returned authorization reply is a projected exchange. A provider
error has no such reply. Durability of a successful update is a provider law. -/
public theorem submit_projected (old : Value (Request Credential Receipt) Bool)
    {apply : String → Change Receipt → IO Unit} {q : Request Credential Receipt}
    {start finish : ST.Internal.Void IO.RealWorld} {reply : Bool}
    (returned : submit policy scope apply q start = .ok reply finish) :
    Projected (fun req r => (authorize policy scope req).isSome = r) q old
      [.request q, .response reply] := by
  apply projected_iff.mpr
  refine ⟨reply, RequestReply.response_trace ?_⟩
  unfold submit at returned
  cases accepted : authorize policy scope q with
  | none =>
    rw [accepted] at returned
    change EST.Out.ok (ε := IO.Error) false start = EST.Out.ok reply finish at returned
    cases returned
    rfl
  | some principal =>
    rw [accepted] at returned
    obtain ⟨_, state, _, value⟩ := EST.bind_ok.mp returned
    change EST.Out.ok (ε := IO.Error) true state = EST.Out.ok reply finish at value
    cases value
    rfl

public theorem register_iff (credential : Credential) (principal : String) :
    authorize policy scope ⟨scope, credential, .register⟩ = some principal ↔
      policy.authenticate ⟨scope, credential, .register⟩ = some principal ∧
      policy.admit scope principal ∧ policy.interruptUnused scope := by
  simp [authorize, guard, Option.bind_eq_some_iff]

public theorem acknowledge_iff (credential : Credential) (requested : Scope)
    (key : Key) (token : String) (receipt : Receipt) (principal : String) :
    authorize policy scope ⟨requested, credential, .acknowledge key token receipt⟩ = some principal ↔
      requested = scope ∧
      policy.authenticate ⟨requested, credential, .acknowledge key token receipt⟩ = some principal ∧
      (∃ member ∈ scope.members, member.key = key ∧ member.occurrence = token) ∧
      policy.delivered scope principal key token receipt := by
  simp [authorize, guard, Option.bind_eq_some_iff]

/-- The retained physical operation, including the history that issued it. -/
public structure Attempt where
  history : String
  key : Key
  dispatch : GrantRecovery.Dispatch UInt64 UInt64 String
  deriving DecidableEq

/-- An issued offer retains its launch permission inside the controller until
one of the two contenders wins. An ordinary issued lease has no such state. -/
public inductive Handoff where
  | offered
  | begun
  | prevented
  deriving DecidableEq, Repr

namespace Handoff

open Evaluation.Prelaunch

/-- The controller binds one dispatch per history and generation. The only
prelaunch outcome is cancellation. A producer may later finish normally. -/
@[expose] public def binding (attempt : Attempt) : Handoff → Option (Winner Attempt Unit)
  | .offered => none
  | .begun => some (.producer attempt)
  | .prevented => some (.stopped attempt ())

/-- Fresh Begin needs demand at creation. Replay observes the retained
winner. Permission to prevent an issued offer is separate from admission. -/
@[expose] public def choose (attempt : Attempt) (state : Handoff) (live permit : Bool)
    (proposal : Handoff) : Bool :=
  match proposal with
  | .offered => false
  | .begun => live && decide ((begin (binding attempt state) attempt).1 = .created)
  | .prevented => !live && permit &&
      decide ((prelaunch (binding attempt state) attempt ()).1 = .created)

public theorem choose_iff (attempt : Attempt) (state : Handoff) (live permit : Bool)
    (proposal : Handoff) :
    choose attempt state live permit proposal ↔ state = .offered ∧
      ((proposal = .begun ∧ live) ∨ (proposal = .prevented ∧ live = false ∧ permit)) := by
  cases state <;> cases proposal <;> simp [choose, binding, begin, prelaunch]

/-- No winner can grant a second permission, even if a command arrives
late or the permission policy changes. -/
public theorem exclusive {attempt : Attempt} {state next : Handoff} {live permit : Bool}
    (won : choose attempt state live permit next) (later : Attempt) (proposal : Handoff)
    (demand allowed : Bool) : choose later next demand allowed proposal = false := by
  obtain ⟨_, alternatives⟩ := (choose_iff ..).mp won
  rw [Bool.eq_false_iff, Ne, choose_iff]
  rcases alternatives with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp

end Handoff

/-- Quiescence must cover delayed starts as well as currently active use.
Accepting a result alone cannot free capacity. -/
public structure Executor (Evidence : Type) where
  start : Attempt → IO Unit
  inspect : Attempt → IO (Option Evidence)
  quiescent : Attempt → Evidence → Bool
  accept : Attempt → Evidence → Option (Evidenced.Decision ByteArray)

variable {Evidence : Type}

@[expose] public def Executor.decision (executor : Executor Evidence) (attempt : Attempt)
    (observation : Option Evidence) : Option (Evidenced.Decision ByteArray) := do
  let evidence ← observation
  guard (executor.quiescent attempt evidence)
  executor.accept attempt evidence

public theorem Executor.decision_iff (executor : Executor Evidence) (attempt : Attempt)
    (observation : Option Evidence) (decision : Evidenced.Decision ByteArray) :
    executor.decision attempt observation = some decision ↔
      ∃ evidence, observation = some evidence ∧ executor.quiescent attempt evidence ∧
        executor.accept attempt evidence = some decision := by
  simp [Executor.decision, guard, Option.bind_eq_some_iff]

/-- A closed scope authorizes the initial dispatch only. -/
@[expose] public def Scope.attempt (scope : Scope) : Attempt :=
  ⟨scope.history, scope.call.key, ⟨scope.call.operation, scope.call.request.claimant, 0,
    scope.call.request.descriptor⟩⟩

/-- Narrow existing withdrawal authority to one attempt. Actual occupancy
must be checked by the provider during the edit. -/
@[expose] public def authorizeHeld (requested : Scope) (credential : Credential)
    (key : Key) (attempt : Attempt) : Option String :=
  if attempt = scope.attempt then authorize policy scope ⟨requested, credential, .withdraw key⟩
  else none

public theorem authorizeHeld_iff (requested : Scope) (credential : Credential)
    (key : Key) (attempt : Attempt) (principal : String) :
    authorizeHeld policy scope requested credential key attempt = some principal ↔
      attempt = scope.attempt ∧ requested = scope ∧
      policy.authenticate ⟨requested, credential, .withdraw key⟩ = some principal ∧
      ∃ member ∈ scope.members, member.key = key ∧ member.owner = principal := by
  unfold authorizeHeld
  split <;> simp_all [withdraw_iff]

/-- Removal preserves the original grant call and exactly the ordered
list of reasons for the other generations, including on retries. -/
public theorem held_reasons {requested : Scope} {credential : Credential}
    {key : Key} {attempt : Attempt} {principal : String}
    (authorized : authorizeHeld policy scope requested credential key attempt = some principal)
    (ledger : Ledger String String UInt64 UInt64 String) (paid : List (Key × String))
    (roster : ledger.members = scope.members) :
    (ledger.withdraw key principal).execution = ledger.execution ∧
    (ledger.withdraw key principal).reasons paid =
      (ledger.reasons paid).filter fun r => decide (r.1 ≠ key) := by
  obtain ⟨_, _, _, member, mem, ownerKey, owner⟩ := (authorizeHeld_iff ..).mp authorized
  have own : (ledger.members.any fun m => decide (m.key = key ∧ m.owner = principal)) = true :=
    List.any_eq_true.mpr ⟨member, by rw [roster]; exact mem, by simp [ownerKey, owner]⟩
  unfold Ledger.withdraw
  split
  · refine ⟨rfl, ?_⟩
    simp only [Ledger.reasons, List.filter_filter]
    congr 1
    funext r
    apply Bool.eq_iff_iff.mpr
    simp [and_assoc]
  · rename_i gone
    have removed : key ∈ ledger.withdrawn := by
      by_contra h
      exact gone ⟨h, own⟩
    refine ⟨rfl, Eq.symm (List.filter_eq_self.mpr ?_)⟩
    intro r live
    simp only [Ledger.reasons, List.mem_filter, decide_eq_true_eq] at live
    exact decide_eq_true fun eq => live.2.1 (eq.symm ▸ removed)

end Hydra.Controller.SharedSubscribers
