import Batteries.Tactic.OpenPrivate
import HydraFoundation.EST
import HydraWeb.Jobsets.Remote

/-! The unreserved direct gateway uses a scalar decision history. Follow
its call to the assigned worker and distinguish an inconclusive observation
from a proposal to the completion authority. -/

namespace Hydra.Web.Jobsets.UnreservedResolution

open Hydra.Controller Hydra.Completion
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open private RemoteService RemoteService.dispatcher RemoteService.stores
  RemoteService.build RemoteService.buildUnreserved RemoteService.observeBuild RemoteService.withBuildActivity
  RemoteService.noteBuild Stores.publication Stores.completion Stores.worker Stores.reservedPublication Stores.shared
  BuildObservation BuildObservation.mk BuildObservation.active BuildObservation.result
  from HydraWeb.Jobsets.Remote

local notation "Token" => ST.Internal.Void IO.RealWorld

private def admission (run : DurableReceipt) (intent : SelectedIntent)
    (evidence : WorkEvidence) : Admission :=
  ⟨⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩,
    ⟨intent.origin.name, intent.origin.selection⟩, ⟨evidence.derivationPath, evidence.outputs⟩⟩

private theorem lift {α} {f : BaseIO α} {a : α} {s t : Token} (h : f s = ⟨a,t⟩) :
    (liftM f : IO α) s = .ok a t := by
  change EST.Out.ok (f s).val (f s).state = _
  rw [h]

private theorem through {α β} {f : IO α} {a : α} {s t : Token}
    (k : α → IO β) (cleanup : IO Unit) (h : f s = .ok a t) :
    tryFinally (f >>= k) cleanup s = tryFinally (k a) cleanup t := by
  let finish (r : EST.Out IO.Error IO.RealWorld β) :=
    tryFinally' (fun _ => r : IO β) (fun _ => cleanup) s
  have done (call : IO β) (u : Token) :
      tryFinally' call (fun _ => cleanup) u = finish (call u) := rfl
  change EST.bind _ _ s = EST.bind _ _ t
  unfold EST.bind
  rw [done, done]
  erw [Hydra.EST.bind_of_ok _ h]

private theorem associate {α β γ : Type} (call : IO α) (next : α → IO β)
    (last : β → IO γ) : ((call >>= next) >>= last) = (call >>= fun a => next a >>= last) := by
  funext state
  erw [Hydra.EST.bind_apply, Hydra.EST.bind_apply, Hydra.EST.bind_apply]
  cases call state with
  | error => rfl
  | ok a u =>
    dsimp only
    exact (Hydra.EST.bind_apply (next a) last u).symm

variable {service : RemoteService} {run : DurableReceipt} {intent : SelectedIntent}
  {key : Key} {runtime : Runtime} {evidence : WorkEvidence} {origin : String}
  {assignment : Authorized.Assignment} {s u v w x y z : Token}

variable (direct : RemoteService.dispatcher service s = .ok (runtime, origin) u)
  (decoded : WorkEvidence.decode intent u = .ok evidence v)
  (plain : Stores.publication (RemoteService.stores service) = none)
  (reserved : (Stores.completion (RemoteService.stores service)).reserve key v = .ok () w)

include direct decoded plain reserved in
/-- With no first assignment, the replacement returns after the reservation
and assignment calls. It makes no worker or terminal decision call. -/
theorem no_assignment
    (existing : (Stores.completion (RemoteService.stores service)).assign key none w = .ok none x) :
    RemoteService.buildUnreserved service run intent key s = .ok () x := by
  unfold RemoteService.buildUnreserved
  erw [Hydra.EST.bind_of_ok _ direct]
  dsimp only
  erw [Hydra.EST.bind_of_ok _ decoded]
  simp only [plain]
  erw [Hydra.EST.bind_of_ok _ reserved, Hydra.EST.bind_of_ok _ existing]
  rfl

include direct decoded plain reserved in
/-- The branch acknowledgment only says that dispatch handling returned.
A retry rejected at first assignment can return true without dispatch. -/
theorem retry_acknowledged
    (localOnly : Stores.worker (RemoteService.stores service) = none)
    (unreserved : Stores.reservedPublication (RemoteService.stores service) = none)
    (unshared : Stores.shared (RemoteService.stores service) = none)
    (existing : (Stores.completion (RemoteService.stores service)).assign key none w = .ok none x) :
    RemoteService.build service run intent key s = .ok true x := by
  unfold RemoteService.build
  simp only [localOnly, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, unreserved, unshared]
  erw [Hydra.EST.bind_of_ok _ (no_assignment direct decoded plain reserved existing)]
  rfl

variable (assigned : (Stores.completion (RemoteService.stores service)).assign key none w =
    .ok (some assignment) x)
  (active : RemoteService.noteBuild service run key (fun _ => BuildObservation.mk true none) x =
    ⟨(), y⟩)

private def note (service : RemoteService) (run : DurableReceipt) (key : Key)
    (message : String) : IO Unit :=
  liftM (RemoteService.noteBuild service run key fun b =>
    BuildObservation.mk (BuildObservation.active b) (some (.error message)))

private def clear (service : RemoteService) (run : DurableReceipt) (key : Key) : IO Unit :=
  liftM (RemoteService.noteBuild service run key fun b =>
    BuildObservation.mk false (BuildObservation.result b))

/-- Display an inconclusive diagnostic and clear the activity marker. -/
def noteUnconfirmed (service : RemoteService) (run : DurableReceipt) (key : Key)
    (message : String) : IO Unit :=
  tryFinally (note service run key message) (clear service run key)

include direct decoded plain reserved assigned active in
/-- An unconfirmed worker read contributes a diagnostic only, even after
acquiring the first assignment. The remaining branch makes no resolve call. -/
theorem unconfirmed {message : String}
    (seen : runtime.observeBundleFrom evidence.originStore (admission run intent evidence) none y =
      ⟨.error (.unconfirmed message), z⟩) :
    RemoteService.buildUnreserved service run intent key s =
      noteUnconfirmed service run key message z := by
  unfold RemoteService.buildUnreserved
  erw [Hydra.EST.bind_of_ok _ direct]
  dsimp only
  erw [Hydra.EST.bind_of_ok _ decoded]
  simp only [plain]
  erw [Hydra.EST.bind_of_ok _ reserved, Hydra.EST.bind_of_ok _ assigned]
  dsimp only
  unfold RemoteService.observeBuild RemoteService.withBuildActivity
  erw [Hydra.EST.bind_of_ok _ (lift active)]
  rw [associate]
  erw [through _ _ (lift seen)]
  rfl

/-- Offer an explicit refusal for the acquired assignment. Acknowledgment
and the currentness of the assignment are the authority's responsibility. -/
def recordRefusal (service : RemoteService) (run : DurableReceipt) (key : Key)
    (assignment : Authorized.Assignment) (message : String) : IO Unit :=
  tryFinally
    (do
      let result ← (Stores.completion (RemoteService.stores service)).resolve key assignment .failed
      if result == .committed || result == .alreadyCommitted then note service run key message)
    (clear service run key)

include direct decoded plain reserved assigned active in
/-- A typed refusal goes to the scalar authority as a failure proposal for
this key and assignment. Its diagnostic is visible only after acknowledgement. -/
theorem refused {message : String}
    (seen : runtime.observeBundleFrom evidence.originStore (admission run intent evidence) none y =
      ⟨.error (.failed message), z⟩) :
    RemoteService.buildUnreserved service run intent key s =
      recordRefusal service run key assignment message z := by
  unfold RemoteService.buildUnreserved
  erw [Hydra.EST.bind_of_ok _ direct]
  dsimp only
  erw [Hydra.EST.bind_of_ok _ decoded]
  simp only [plain]
  erw [Hydra.EST.bind_of_ok _ reserved, Hydra.EST.bind_of_ok _ assigned]
  dsimp only
  unfold RemoteService.observeBuild RemoteService.withBuildActivity
  erw [Hydra.EST.bind_of_ok _ (lift active)]
  rw [associate]
  erw [through _ _ (lift seen)]
  unfold recordRefusal clear
  simp only [Except.map, Except.mapError, JobsetDispatch.Failure.message]
  rw [associate]
  apply congrArg (fun (action : IO Unit) => tryFinally action (clear service run key) z)
  funext state
  erw [Hydra.EST.bind_apply, Hydra.EST.bind_apply]
  cases ((Stores.completion (RemoteService.stores service)).resolve key assignment .failed state) with
  | error => rfl
  | ok =>
    dsimp only
    split <;> rfl

/-- The scalar provider's retained pending assignment cannot be reopened as
an unassigned generation by reserve followed by first assignment. Combined
with the gateway branch proofs, uncertainty alone cannot resume this work. -/
theorem retained_first_assignment (state : Authorized.State) (key : Key)
    (winner : Authorized.Assignment) (pending : state key = .pending (some winner)) :
    ((state.reserve key).assign key none) = (none, state) := by
  simp [Authorized.State.reserve, Authorized.State.assign, pending]

end Hydra.Web.Jobsets.UnreservedResolution
