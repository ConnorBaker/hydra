module

public import HydraWorker.Protocol.WorkerControl.Joint
import all HydraWorker.Protocol.WorkerControl.Joint
public import HydraCompletionApi.ReservedEvidence
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! One visit to an admitted family. A worker is the only party here
that can start, commit, hand off artifacts or release an assignment. -/

namespace Hydra.Controller.JointRealizationConsumer

open Hydra.Completion Hydra.Protocol.WorkerControl.Joint
open Hydra.Agent.Control (DispatchHandle)
open WorkerDispatch (Grant)

/-- The successor is durable on the caller side before seeking settlement.
The protected source and ledger must remain stable through each effect. -/
public structure Client (R T : Type) where
  authority : ReservedEvidenceStore UInt64 UInt64 String R
  route : Route
  port : Port R T
  valid : Request R → R → Bool
  retained : Request R → R → T → Bool
  verify : IO Unit
  save : DispatchHandle → R → T → IO Unit
  saved : DispatchHandle → R → IO (Option T)

/-- A missing reply can hide an effect. Historical success describes the
recorded handoff and absence of a hold, with no claim of present retention. -/
public inductive Result (R T : Type) where
  | waiting
  | refused
  | unobserved
  | settled (reference : R) (successor : T)
  | historical (reference : R) (successor : T)
  deriving DecidableEq

variable {R T : Type} [DecidableEq R] [DecidableEq T]

public def Client.call (c : Client R T) (g : Grant) (command : Command R) : IO (Option (Reply R T)) := do
  c.verify
  return (← c.port.call c.route g command c.valid c.retained).toOption

public def Client.held (c : Client R T) (g : Grant) : IO Bool := do
  return (← c.authority.held).contains (g.handle.key, g.handle.dispatch.assignment)

/-- Check both durable records before a settlement request, including after
a lost retention reply. Only the worker confirms quiescence. -/
private def Client.settle (c : Client R T) (g : Grant) (r : R) (successor : T) :
    IO (Result R T) := do
  let h := g.handle
  c.save h r successor
  unless (← c.saved h r) = some successor do return .refused
  unless (← c.authority.read h.key) = .terminal (.succeeded r) do return .refused
  match ← c.call g (.settle r) with
  | none => return .unobserved
  | some (.settlement _ (.settled _)) =>
    unless (← c.authority.read h.key) = .terminal (.succeeded r) do return .refused
    if ← c.held g then return .refused
    return .settled r successor
  | some (.settlement _ .busy) => return .waiting
  | _ => return .refused

private def Client.finish (c : Client R T) (g : Grant) (r : R) : IO (Result R T) := do
  let h := g.handle
  unless (← c.authority.read h.key) = .terminal (.succeeded r) do return .refused
  match ← c.call g .read with
  | none => return .unobserved
  | some (.historical actual) => unless r = actual do return .refused
  | _ => return .refused
  if !(← c.held g) then
    let some successor ← c.saved h r | return .refused
    unless c.retained ⟨c.route, h, .retain r⟩ r successor do return .refused
    return .historical r successor
  match ← c.call g (.retain r) with
  | none => return .unobserved
  | some (.retained _ successor) => c.settle g r successor
  | _ => return .refused

private def Client.advance (c : Client R T) (g : Grant) : IO (Result R T) := do
  unless ← c.held g do return .refused
  unless (← c.authority.dispatch g.handle.key) = some g.handle.dispatch do
    return .refused
  match ← c.call g .advance with
  | none => return .unobserved
  | some .waiting => return .waiting
  | some (.ready r) =>
    match ← c.call g (.commit r) with
    | none => return .unobserved
    | some (.accepted _) => c.finish g r
    | _ => return .refused
  | _ => return .refused

/-- Reconstruct exactly one original grant, even after its runnable dispatch
has disappeared. Terminal recovery never asks for a new launch or commit. -/
public def Client.visit (c : Client R T) (call : Hydra.GrantProposal.Call UInt64 UInt64 String) :
    IO (Result R T) := do
  c.verify
  unless call.request.expected.isNone && call.request.claimant == c.route.claimant do return .refused
  match ← WorkerDispatch.recover c.authority call with
  | .unobserved => return .unobserved
  | .refused _ => return .refused
  | .granted g =>
    match ← c.authority.read g.handle.key with
    | .pending => c.advance g
    | .terminal (.succeeded r) => c.finish g r
    | _ => return .refused

local notation "World" => ST.Internal.Void IO.RealWorld

private theorem bind_base {α β : Type} (a : BaseIO α) (f : α → BaseIO β) (s : World) :
    (a >>= f) s = f (a s).val (a s).state := rfl

omit [DecidableEq T] in
public theorem Client.correlated {c : Client R T} {g cmd reply s t}
    (ok : c.call g cmd s = .ok (some reply) t) :
    accepts c.valid c.retained ⟨c.route, g.handle, cmd⟩ reply = true := by
  unfold call at ok
  obtain ⟨_, u, _, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨answer, _, issued, ok⟩ := EST.bind_ok.mp ok
  cases answer with
  | error => cases ok
  | ok raw =>
    cases ok
    let action := c.port.call c.route g cmd c.valid c.retained
    change EST.Out.ok (action u).val (action u).state = _ at issued
    have h := congrArg (fun z => match z with
      | .ok x _ => x
      | .error .. => .ok reply) issued
    change (action u).val = .ok reply at h
    unfold action Port.call at h
    split at h
    case isFalse => cases h
    cases sent : c.port.send ⟨c.route, g.handle, cmd⟩ u with
    | mk answer state =>
      simp only [bind_base, sent] at h
      cases answer with
      | error => cases h
      | ok got =>
        dsimp only at h
        split at h
        case isFalse => cases h
        cases h
        assumption

/-- The request only returned a slot after saving the same successor and
observing the same committed reference on both sides of the worker reply. -/
public def Client.Settled (c : Client R T) (g : Grant) (r : R) (successor : T)
    (s t : World) : Prop :=
  ∃ a b d e f released,
    c.save g.handle r successor s = .ok () a ∧
    c.saved g.handle r a = .ok (some successor) b ∧
    c.authority.read g.handle.key b = .ok (.terminal (.succeeded r)) d ∧
    c.call g (.settle r) d = .ok (some (.settlement r (.settled released))) e ∧
    c.authority.read g.handle.key e = .ok (.terminal (.succeeded r)) f ∧
    c.held g f = .ok false t

private theorem Client.settled {c : Client R T} {g r successor s t r' t'}
    (ok : c.settle g r successor s = .ok (.settled r' t') t) :
    r = r' ∧ successor = t' ∧ c.Settled g r successor s t := by
  unfold settle at ok
  obtain ⟨_, _, saved, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨seen, _, read, ok⟩ := EST.bind_ok.mp ok
  split at ok
  case isFalse => cases ok
  rename_i exact
  subst seen
  obtain ⟨before, _, first, ok⟩ := EST.bind_ok.mp ok
  split at ok
  case isFalse => cases ok
  rename_i same
  subst before
  obtain ⟨answer, _, replied, ok⟩ := EST.bind_ok.mp ok
  split at ok <;> try cases ok
  obtain ⟨after, _, last, ok⟩ := EST.bind_ok.mp ok
  split at ok
  case isFalse => cases ok
  rename_i same
  subst after
  obtain ⟨held, _, released, ok⟩ := EST.bind_ok.mp ok
  cases held <;> cases ok
  have echo := Client.correlated replied
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at echo
  rw [← echo.2.1] at replied
  exact ⟨rfl, rfl, _, _, _, _, _, _, saved, read, first, replied, last, released⟩

/-- A live handoff requires an independent check of the terminal ledger
and a correlated historical reply before retention and settlement. -/
public def Client.Handoff (c : Client R T) (g : Grant) (r : R) (successor : T)
    (s t : World) : Prop :=
  ∃ a b d e,
    c.authority.read g.handle.key s = .ok (.terminal (.succeeded r)) a ∧
    c.call g .read a = .ok (some (.historical r)) b ∧
    c.held g b = .ok true d ∧
    c.call g (.retain r) d = .ok (some (.retained r successor)) e ∧
    c.Settled g r successor e t

private theorem Client.handoff {c : Client R T} {g r s t r' t'}
    (ok : c.finish g r s = .ok (.settled r' t') t) :
    r = r' ∧ c.Handoff g r t' s t := by
  unfold finish at ok
  obtain ⟨seen, _, read, ok⟩ := EST.bind_ok.mp ok
  split at ok
  case isFalse => cases ok
  rename_i same
  subst seen
  obtain ⟨answer, _, historical, ok⟩ := EST.bind_ok.mp ok
  split at ok <;> try cases ok
  split at ok
  case isFalse => cases ok
  rename_i same
  cases same
  obtain ⟨held, _, current, ok⟩ := EST.bind_ok.mp ok
  cases held
  · simp only [Bool.not_false, ↓reduceIte] at ok
    obtain ⟨_, _, _, ok⟩ := EST.bind_ok.mp ok
    split at ok <;> try cases ok
    split at ok <;> cases ok
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
  obtain ⟨answer, _, retained, ok⟩ := EST.bind_ok.mp ok
  split at ok <;> try cases ok
  obtain ⟨rfl, rfl, settled⟩ := Client.settled ok
  have echo := Client.correlated retained
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at echo
  rw [← echo.2.1.1] at retained
  exact ⟨rfl, _, _, _, _, read, historical, current, retained, settled⟩

/-- The fresh branch checks a held, runnable dispatch and proposes exactly
the reference returned ready. Recovery may instead observe the terminal
record directly, without discarding the original grant. -/
public def Client.Committed (c : Client R T) (g : Grant) (r : R) (s t : World) : Prop :=
  c.authority.read g.handle.key s = .ok (.terminal (.succeeded r)) t ∨
  ∃ a b d e,
    c.authority.read g.handle.key s = .ok .pending a ∧
    c.held g a = .ok true b ∧
    c.authority.dispatch g.handle.key b = .ok (some g.handle.dispatch) d ∧
    c.call g .advance d = .ok (some (.ready r)) e ∧
    c.call g (.commit r) e = .ok (some (.accepted r)) t

private theorem Client.fresh {c : Client R T} {g s a t r successor}
    (pending : c.authority.read g.handle.key s = .ok .pending a)
    (ok : c.advance g a = .ok (.settled r successor) t) :
    ∃ u, c.Committed g r s u ∧ c.Handoff g r successor u t := by
  unfold advance at ok
  obtain ⟨held, _, current, ok⟩ := EST.bind_ok.mp ok
  cases held
  · cases ok
  simp only [↓reduceIte] at ok
  obtain ⟨dispatch, _, visible, ok⟩ := EST.bind_ok.mp ok
  split at ok
  case isFalse => cases ok
  rename_i same
  subst dispatch
  obtain ⟨answer, _, ready, ok⟩ := EST.bind_ok.mp ok
  split at ok <;> try cases ok
  obtain ⟨answer, _, accepted, ok⟩ := EST.bind_ok.mp ok
  split at ok <;> try cases ok
  obtain ⟨rfl, handoff⟩ := Client.handoff ok
  have echo := Client.correlated accepted
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at echo
  rw [← echo.2.1] at accepted
  exact ⟨_, .inr ⟨_, _, _, _, pending, current, visible, ready, accepted⟩, handoff⟩

/-- One winning receipt connects both branches of a successful visit to
the same dispatch, exact terminal reference and saved successor. -/
public theorem Client.visit_settled {c : Client R T} {call s t r successor}
    (ok : c.visit call s = .ok (.settled r successor) t) :
    ∃ g a b d, c.verify s = .ok () a ∧
      WorkerDispatch.recover c.authority call a = .ok (.granted g) b ∧
      c.Committed g r b d ∧ c.Handoff g r successor d t := by
  unfold visit at ok
  obtain ⟨_, _, verified, ok⟩ := EST.bind_ok.mp ok
  split at ok
  case isFalse => cases ok
  obtain ⟨answer, _, receipt, ok⟩ := EST.bind_ok.mp ok
  split at ok <;> try cases ok
  obtain ⟨phase, _, observed, ok⟩ := EST.bind_ok.mp ok
  split at ok
  · obtain ⟨_, committed, handoff⟩ := Client.fresh observed ok
    exact ⟨_, _, _, _, verified, receipt, committed, handoff⟩
  · obtain ⟨rfl, handoff⟩ := Client.handoff ok
    exact ⟨_, _, _, _, verified, receipt, .inl observed, handoff⟩
  · cases ok

end Hydra.Controller.JointRealizationConsumer
