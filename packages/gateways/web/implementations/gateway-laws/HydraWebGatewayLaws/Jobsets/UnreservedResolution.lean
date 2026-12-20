module

public import HydraWebGatewayLaws.Jobsets.Remote
import all HydraDirect.JobsetDispatch
import all HydraWeb.Jobsets.Remote.Execution
import all Init.Control.Except

/-! The unreserved direct gateway uses a scalar decision history. Follow
its call to the assigned worker and distinguish an inconclusive observation
from a proposal to the completion authority. -/


namespace Hydra.Web.Jobsets.UnreservedResolution

open Hydra.Controller Hydra.Completion
open Hydra.Controller.RealizationHandoff (SelectedIntent)

open Hydra.WP

/-- Build the admission key passed to the runtime observer for this attempt and selection. -/
@[expose] public def admission (run : DurableReceipt) (intent : SelectedIntent)
    (evidence : WorkEvidence) : Admission :=
  ⟨⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩,
    ⟨intent.origin.name, intent.origin.selection⟩, ⟨evidence.derivationPath, evidence.outputs⟩⟩

private theorem tryFinally_cleanup_err {β : Type} {x : IO β} {cleanup : IO Unit}
    {s u v : World} {e : IO.Error}
    (hx : (∃ b, x s = .ok b u) ∨ (∃ e', x s = .error e' u)) (hc : cleanup u = .error e v) :
    tryFinally x cleanup s = .error e v := by
  open Hydra.WP Std.WP in
  apply Triple.error_of
  refine Triple.intro fun w hw => ?_
  cases hw
  refine (Spec.tryFinally x cleanup (fun _ _ => False) (fun err z => err = e ∧ z = v)).le_wp s ?_
  refine (Spec.tryFinally'_EIO x (fun _ => cleanup) (fun _ _ => False) (fun err z => err = e ∧ z = v)).le_wp s ?_
  rw [EIO.wp_apply_eq]
  rcases hx with ⟨b, hxb⟩ | ⟨e', hxe⟩
  · rw [hxb]; dsimp only; rw [EIO.wp_apply_eq, hc]; exact ⟨rfl, rfl⟩
  · rw [hxe]; dsimp only; rw [EIO.wp_apply_eq, hc]; exact ⟨rfl, rfl⟩

private theorem through {α β} {f : IO α} {a : α} {s t : World}
    (k : α → IO β) (cleanup : IO Unit) (h : f s = .ok a t) :
    tryFinally (f >>= k) cleanup s = tryFinally (k a) cleanup t := by
  have hb := EIO.bind_of_ok k h
  cases hk : k a t with
  | ok b u => cases hc : cleanup u with
    | ok _ v => exact (EIO.tryFinally_ok_of (hb.trans hk) hc).trans (EIO.tryFinally_ok_of hk hc).symm
    | error e v =>
      exact (tryFinally_cleanup_err (.inl ⟨b, hb.trans hk⟩) hc).trans
        (tryFinally_cleanup_err (.inl ⟨b, hk⟩) hc).symm
  | error e u => cases hc : cleanup u with
    | ok _ v => exact (EIO.tryFinally_error_of (hb.trans hk) hc).trans (EIO.tryFinally_error_of hk hc).symm
    | error e' v =>
      exact (tryFinally_cleanup_err (.inr ⟨e, hb.trans hk⟩) hc).trans
        (tryFinally_cleanup_err (.inr ⟨e, hk⟩) hc).symm

variable {service : RemoteService} {run : DurableReceipt} {intent : SelectedIntent}
  {key : Key} {runtime : Runtime} {evidence : WorkEvidence} {origin : String}
  {assignment : Authorized.Assignment} {s u v w x y z : World}

variable (direct : RemoteService.dispatcher service s = .ok (runtime, origin) u)
  (decoded : WorkEvidence.decode intent u = .ok evidence v)
  (plain : Hydra.Web.Jobsets.Stores.publication (RemoteService.stores service) = none)
  (reserved : (Hydra.Web.Jobsets.Stores.completion (RemoteService.stores service)).reserve key v = .ok () w)

include direct decoded plain reserved in
/-- With no first assignment, the replacement returns after the reservation
and assignment calls. It makes no worker or terminal decision call. -/
public theorem no_assignment
    (existing : (Hydra.Web.Jobsets.Stores.completion (RemoteService.stores service)).assign key none w = .ok none x) :
    Hydra.Web.Jobsets.RemoteService.buildUnreserved service run intent key s = .ok () x := by
  unfold Hydra.Web.Jobsets.RemoteService.buildUnreserved
  rw [Hydra.WP.EIO.bind_of_ok _ direct]
  dsimp only
  rw [Hydra.WP.EIO.bind_of_ok _ decoded]
  simp only [plain]
  erw [EIO.bind_of_ok _ reserved, EIO.bind_of_ok _ existing]
  exact EIO.pure_eq _ _

include direct decoded plain reserved in
/-- The branch acknowledgment only says that dispatch handling returned.
A retry rejected at first assignment can return true without dispatch. -/
public theorem retry_acknowledged
    (localOnly : Hydra.Web.Jobsets.Stores.worker (RemoteService.stores service) = none)
    (unreserved : Hydra.Web.Jobsets.Stores.reservedPublication (RemoteService.stores service) = none)
    (unshared : Hydra.Web.Jobsets.Stores.shared (RemoteService.stores service) = none)
    (existing : (Hydra.Web.Jobsets.Stores.completion (RemoteService.stores service)).assign key none w = .ok none x) :
    RemoteService.build service run intent key s = .ok true x := by
  unfold RemoteService.build
  simp only [localOnly, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, unreserved, unshared]
  rw [EIO.bind_of_ok _ (no_assignment direct decoded plain reserved existing)]
  exact EIO.pure_eq _ _

variable (assigned : (Hydra.Web.Jobsets.Stores.completion (RemoteService.stores service)).assign key none w =
    .ok (some assignment) x)
  (active : Hydra.Web.Jobsets.RemoteService.noteBuild service run key (fun _ => Hydra.Web.Jobsets.BuildObservation.mk true none) x =
    ⟨(), y⟩)

private def note (service : RemoteService) (run : DurableReceipt) (key : Key)
    (message : String) : IO Unit :=
  liftM (Hydra.Web.Jobsets.RemoteService.noteBuild service run key fun b =>
    Hydra.Web.Jobsets.BuildObservation.mk (Hydra.Web.Jobsets.BuildObservation.active b) (some (.error message)))

private def clear (service : RemoteService) (run : DurableReceipt) (key : Key) : IO Unit :=
  liftM (Hydra.Web.Jobsets.RemoteService.noteBuild service run key fun b =>
    Hydra.Web.Jobsets.BuildObservation.mk false (Hydra.Web.Jobsets.BuildObservation.result b))

/-- Display an inconclusive diagnostic and clear the activity marker. -/
public def noteUnconfirmed (service : RemoteService) (run : DurableReceipt) (key : Key)
    (message : String) : IO Unit :=
  tryFinally (note service run key message) (clear service run key)

/-- Offer an explicit refusal for the acquired assignment. Acknowledgment
and the currentness of the assignment are the authority's responsibility. -/
public def recordRefusal (service : RemoteService) (run : DurableReceipt) (key : Key)
    (assignment : Authorized.Assignment) (message : String) : IO Unit :=
  tryFinally
    (do
      let result ← (Hydra.Web.Jobsets.Stores.completion (RemoteService.stores service)).resolve key assignment .failed
      if result == .committed || result == .alreadyCommitted then note service run key message)
    (clear service run key)

include direct decoded plain reserved assigned active in
private theorem buildUnreserved_observed {failure : JobsetDispatch.Failure}
    (seen : runtime.observeBundleFrom evidence.originStore (admission run intent evidence) none y =
      ⟨.error failure, z⟩) :
    match failure with
    | .unconfirmed message =>
      Hydra.Web.Jobsets.RemoteService.buildUnreserved service run intent key s =
        noteUnconfirmed service run key message z
    | .failed message =>
      Hydra.Web.Jobsets.RemoteService.buildUnreserved service run intent key s =
        recordRefusal service run key assignment message z := by
  unfold Hydra.Web.Jobsets.RemoteService.buildUnreserved
  rw [EIO.bind_of_ok _ direct]
  dsimp only
  rw [EIO.bind_of_ok _ decoded]
  simp only [plain]
  rw [EIO.bind_of_ok _ reserved, EIO.bind_of_ok _ assigned]
  dsimp only
  unfold Hydra.Web.Jobsets.RemoteService.observeBuild Hydra.Web.Jobsets.RemoteService.withBuildActivity
  rw [EIO.bind_of_ok _ (a := ()) (t := y) (by rw [EIO.lift_BaseIO_eq, active]), bind_assoc]
  erw [through _ _ (a := .error failure) (t := z) (by erw [EIO.lift_BaseIO_eq, seen]; rfl)]
  cases failure with
  | unconfirmed message =>
    unfold noteUnconfirmed note
    apply congrArg (tryFinally · (clear service run key) z)
    funext state
    simp only [Except.map, Except.mapError]
    exact EIO.bind_of_ok _ (EIO.pure_eq _ state)
  | failed message =>
    unfold recordRefusal note
    apply congrArg (tryFinally · (clear service run key) z)
    funext state
    simp only [Except.map, Except.mapError, JobsetDispatch.Failure.message]
    rw [bind_assoc]
    cases hres : (Hydra.Web.Jobsets.Stores.completion (RemoteService.stores service)).resolve key assignment .failed state with
    | error => rw [EIO.bind_of_error _ hres, EIO.bind_of_error _ hres]
    | ok r =>
      rw [EIO.bind_of_ok _ hres, EIO.bind_of_ok _ hres]
      split <;> simp only [pure_bind]

include direct decoded plain reserved assigned active in
/-- An unconfirmed worker read contributes a diagnostic only, even after
acquiring the first assignment. The remaining branch makes no resolve call. -/
public theorem unconfirmed {message : String}
    (seen : runtime.observeBundleFrom evidence.originStore (admission run intent evidence) none y =
      ⟨.error (.unconfirmed message), z⟩) :
    Hydra.Web.Jobsets.RemoteService.buildUnreserved service run intent key s =
      noteUnconfirmed service run key message z :=
  buildUnreserved_observed direct decoded plain reserved assigned active seen

include direct decoded plain reserved assigned active in
/-- A typed refusal goes to the scalar authority as a failure proposal for
this key and assignment. Its diagnostic is visible only after acknowledgement. -/
public theorem refused {message : String}
    (seen : runtime.observeBundleFrom evidence.originStore (admission run intent evidence) none y =
      ⟨.error (.failed message), z⟩) :
    Hydra.Web.Jobsets.RemoteService.buildUnreserved service run intent key s =
      recordRefusal service run key assignment message z :=
  buildUnreserved_observed direct decoded plain reserved assigned active seen

/-- The scalar provider's retained pending assignment cannot be reopened as
an unassigned generation by reserve followed by first assignment. Combined
with the gateway branch proofs, uncertainty alone cannot resume this work. -/
public theorem retained_first_assignment (state : Authorized.State) (key : Key)
    (winner : Authorized.Assignment) (pending : state key = .pending (some winner)) :
    ((state.reserve key).assign key none) = (none, state) := by
  simp [Authorized.State.reserve, Authorized.State.assign, pending]

end Hydra.Web.Jobsets.UnreservedResolution
