module

public import HydraAdmission.SharedSubscribers
public import HydraEvaluationLaws.Prelaunch
public import HydraSessions.AuthorityCall.Projection
import all HydraAdmission.SharedSubscribers
import all HydraSessions.AuthorityCall
import HydraFoundationProof.WP

namespace Hydra.Controller.SharedSubscribers

open Completion SharedAdmission Protocol
open AuthorityCall (Projected projected_iff Value)
open Hydra.WP Std.WP

variable {Credential Receipt Evidence : Type}
variable (policy : Policy Credential Receipt) (scope : Scope)

public theorem withdraw_iff (credential : Credential) (requested : Scope)
    (key : Key) (principal : String) :
    authorize policy scope ⟨requested, credential, .withdraw key⟩ = some principal ↔
      requested = scope ∧
      policy.authenticate ⟨requested, credential, .withdraw key⟩ = some principal ∧
      ∃ member ∈ scope.members, member.key = key ∧ member.owner = principal := by
  simp [authorize, guard, Option.bind_eq_some_iff]

section
set_option experimental.vcgen true

/-- A positive reply witnesses the exact authenticated provider call,
including its input and output state. -/
public theorem submit_success_iff (apply : String → Change Receipt → IO Unit)
    (q : Request Credential Receipt) (start finish : ST.Internal.Void IO.RealWorld) :
    submit policy scope apply q start = .ok true finish ↔
      ∃ principal, authorize policy scope q = some principal ∧
        apply principal q.change start = .ok () finish := by
  apply Triple.iff_ok
  unfold submit
  vcgen <;> grind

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
  apply Triple.of_ok returned
  unfold submit
  vcgen <;> grind

end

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


namespace Handoff
open Evaluation.Prelaunch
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

variable {Evidence : Type}
public theorem Executor.decision_iff (executor : Executor Evidence) (attempt : Attempt)
    (observation : Option Evidence) (decision : Evidenced.Decision ByteArray) :
    executor.decision attempt observation = some decision ↔
      ∃ evidence, observation = some evidence ∧ executor.quiescent attempt evidence ∧
        executor.accept attempt evidence = some decision := by
  simp [Executor.decision, guard, Option.bind_eq_some_iff]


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
