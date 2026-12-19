module

public import HydraWorker.Protocol.WorkerControl.Joint
public import HydraCompletionApi.ReservedEvidence

/-! One visit to an admitted family. A worker is the only party here
that can start, commit, hand off artifacts or release an assignment. -/

public section

namespace Hydra.Controller.JointRealizationConsumer

open Hydra.Completion Hydra.Protocol.WorkerControl.Joint

open Hydra.Agent.Control (DispatchHandle)

open WorkerDispatch (Grant)

/-- The successor is durable on the caller side before seeking settlement.
The protected source and ledger must remain stable through each effect. -/
structure Client (R T : Type) where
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
inductive Result (R T : Type) where
  | waiting
  | refused
  | unobserved
  | settled (reference : R) (successor : T)
  | historical (reference : R) (successor : T)
  deriving DecidableEq

variable {R T : Type} [DecidableEq R] [DecidableEq T]

def Client.call (c : Client R T) (g : Grant) (command : Command R) : IO (Option (Reply R T)) := do
  c.verify
  return (← c.port.call c.route g command c.valid c.retained).toOption

def Client.held (c : Client R T) (g : Grant) : IO Bool := do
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
def Client.visit (c : Client R T) (call : Hydra.GrantProposal.Call UInt64 UInt64 String) :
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

private def Result.Positive : Result R T → Prop
  | .settled .. | .historical .. => True
  | _ => False

end Hydra.Controller.JointRealizationConsumer
