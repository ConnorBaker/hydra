module
public import HydraWeb.Jobsets.Publication
public import HydraWeb.Jobsets.DurableEvaluator
public import HydraWeb.Jobsets.Remote
public import HydraWebGatewayLaws.Jobsets.Remote
public import HydraEvaluationLaws.Execution.SharedAdmission
public import HydraWebLocalLaws.Jobsets
public import HydraFoundationProof.WP
import HydraWebGatewayLaws.Jobsets.IOBridge
import HydraFoundationProof.Distinct
import all HydraAdmission.SharedRealization
import all HydraAuthority.WorkerExecution
import all HydraCompletionApi.AuthorizedCompletion
import all HydraDirect.JobsetDispatch
import all HydraJobsetApi.Service.Types
import all HydraWeb.Jobsets.Remote
import all HydraWeb.Jobsets.Publication
import all HydraWeb.Jobsets.DurableEvaluator
import all HydraWebGatewayLaws.Jobsets.Remote

/-! Calls made by the shared gateway when recording a checked realization,
plus verdict, unreserved-resolution, decision-status, and scoped-lane laws. -/

namespace Hydra.Controller.SharedRealization
open Hydra.Completion Hydra.WP Hydra.Web.Jobsets

section Interrupt
open Hydra.SharedAdmission Hydra.WorkerExecution Hydra.StandingObligation
variable {Principal Occurrence Decision Read : Type} {pool : Pool Decision Read}
    {lease : Lease Decision Read} {key : Key} {descriptor : String} {s t : World}
    (acquired : pool.acquire key descriptor s = .ok (.acquired lease) t)
    (group : Ledger Principal Occurrence UInt64 UInt64 String)

end Interrupt
end Hydra.Controller.SharedRealization

namespace Hydra.Web.Jobsets.SharedResult
open Hydra.Controller.SharedRealization Hydra.WP

private def resolveReceipt (lease : Lease) {admission : Admission}
    (observed : ObservedRealization admission) : IO Hydra.Completion.Authorized.ResolveResult :=
  let receipt : Receipt := ⟨Binding.forDispatch lease.key lease.dispatch,
    observed.bundle.client.store, observed.result.path, observed.result.worker⟩
  lease.pool.store.resolve lease.key lease.dispatch.claimant lease.dispatch.assignment
    (.succeeded (Lean.toJson receipt).compress.toUTF8)
/-- The authority reported a commit or replay for the checked receipt.
Release of that exact assignment then returned either Boolean. -/
public def CompletionCalls (lease : Lease) {admission : Admission}
    (observed : ObservedRealization admission) (s t : World) : Prop :=
  ∃ observation u changed,
    resolveReceipt lease observed s = .ok observation u ∧
    (observation = .committed ∨ observation = .alreadyCommitted) ∧
    lease.pool.store.release lease.key lease.dispatch.assignment u = .ok changed t
/-- Resolve raised an error, or reported a commit and the exact release raised it. -/
public def CompletionCallError (lease : Lease) {admission : Admission}
    (observed : ObservedRealization admission) (s t : World) (err : IO.Error) : Prop :=
  resolveReceipt lease observed s = .error err t ∨
    ∃ observation u, resolveReceipt lease observed s = .ok observation u ∧
      (observation = .committed ∨ observation = .alreadyCommitted) ∧
      lease.pool.store.release lease.key lease.dispatch.assignment u = .error err t

open Hydra.Completion Hydra.Controller
local notation "Dispatch" => GrantRecovery.Dispatch UInt64 UInt64 String
variable {pool : Pool} {key : Key} {expected : PublicationDispatch.Description}
  {s t : World} {dispatch : Dispatch} {bytes : ByteArray} {result : Realized}

/-- Historical evidence accepted for this dispatch. The stored worker store
is descriptive. It does not authenticate a gateway or a reservation history. -/
public def Matches (key : Key) (dispatch : Dispatch) (bytes : ByteArray) (result : Realized) : Prop :=
  ∃ raw receipt, String.fromUTF8? bytes = some raw ∧
    (Lean.Json.parse raw >>= Lean.fromJson?).toOption = some (receipt : Receipt) ∧
    receipt.binding = Binding.forDispatch key dispatch ∧
    result = ⟨receipt.outputPath, receipt.worker⟩
/-- A terminal read and a grant receipt for operation zero of the same
generation report the same assignment, even after a successful release. -/
public def Winning (pool : Pool) (key : Key) (expected : PublicationDispatch.Description)
    (dispatch : Dispatch) (s t : World) : Prop :=
  ∃ assignment outcome u, dispatch = ⟨0, 0, assignment, expected.encode⟩ ∧
    pool.store.authority key s = .ok (.terminal assignment outcome) u ∧
    pool.store.lookupGrantReceipt key 0 ⟨0, none, expected.encode⟩ u =
      .ok (some (.recorded (.granted assignment))) t
/-- The dispatch had a durable claim. Retiring it after a launch does
not erase that fact. An unused retirement cannot stand in for it. -/
public def Claimed (pool : Pool) (key : Key) (expected : PublicationDispatch.Description)
    (dispatch : Dispatch) (s t : World) : Prop :=
  ∃ assignment u permission, dispatch = ⟨0, 0, assignment, expected.encode⟩ ∧
    pool.store.lookupGrantReceipt key 0 ⟨0, none, expected.encode⟩ s =
      .ok (some (.recorded (.granted assignment))) u ∧
    pool.launches.read key dispatch u = .ok permission t ∧
    (permission = .claimed ∨ permission = .retiredClaimed)
/-- A replay can return true after the exact slot was already released.
The final Boolean distinguishes a fresh release from this repeated call. -/
public def Settled (pool : Pool) (key : Key) (dispatch : Dispatch)
    (decision : Evidenced.Decision ByteArray) (changed : Bool) (s t : World) : Prop :=
  ∃ u answer, pool.store.resolve key dispatch.claimant dispatch.assignment decision s =
      .ok answer u ∧
    (answer = .committed ∨ answer = .alreadyCommitted) ∧
    pool.store.release key dispatch.assignment u = .ok changed t
/-- The direct gateway replays only a failure or a bound success.
An uncertain, pending or cancelled result supplies no recovery evidence. -/
public def Replayable (key : Key) (dispatch : Dispatch) : Evidenced.Decision ByteArray → Prop
  | .succeeded bytes => ∃ result, Matches key dispatch bytes result
  | .failed => True
  | .cancelled => False
end Hydra.Web.Jobsets.SharedResult

namespace Hydra.Web.Jobsets.DecisionStatus
open Hydra.Completion Hydra.Jobset Hydra.WP
open Hydra.Controller.RealizationHandoff (SelectedIntent)
/-- Classify terminal observations without consulting a cache or inferring
a failure from absent work. -/
public theorem direct (history : Observation) (active : Bool) :
    (directStatus history active = .failed ↔ history = .terminal .failed) ∧
    (directStatus history active = .cancelled ↔ history = .terminal .cancelled) ∧
    (directStatus history active = .succeeded ↔ history = .terminal .succeeded) := by
  rcases history with _ | _ | (_ | _ | _) <;> cases active <;> simp [directStatus]
variable {service : RemoteService} {intent : SelectedIntent} {key : Key}
  {s u t : World} {observed : Option RunObservation}
/-- An ordinary completion read supplies the status even when the process
still remembers a successful worker call for this key. -/
public theorem ordinary {evidence history build}
    (localOnly : (Hydra.Web.Jobsets.Stores.worker (RemoteService.stores service)) = none)
    (unshared : (Hydra.Web.Jobsets.Stores.shared (RemoteService.stores service)) = none)
    (plain : (Hydra.Web.Jobsets.Stores.publication (RemoteService.stores service)) = none)
    (decoded : WorkEvidence.decode intent s = .ok evidence u)
    (read : (Hydra.Web.Jobsets.Stores.completion (RemoteService.stores service)).read key u = .ok history t)
    (shown : RemoteService.readUnreserved service observed intent key s = .ok build t) :
    (build.status = .failed ↔ history = .terminal .failed) ∧
    (build.status = .cancelled ↔ history = .terminal .cancelled) ∧
    (history ≠ .terminal .succeeded → build.outputPath = none ∧ build.worker = none) := by
  rw [Hydra.Web.Jobsets.RemoteService.readUnreserved_ordinary localOnly unshared plain decoded read observed] at shown
  cases shown
  exact ⟨(direct _ _).1, (direct _ _).2.1, fun h => by simp [directBuild, Realized.confirm, mt (direct history _).2.2.mp h]⟩
/-- For a failed or cancelled scheduled build there is no result probe
or publication read. The row keeps the exact selection and status. -/
public theorem scheduled {gateway started context winner outcome message evidence}
    (configured : RemoteService.scheduled service = some gateway)
    (progress : gateway.progress key s = .ok (.terminal winner outcome, message) u)
    (decoded : WorkEvidence.decode intent u = .ok evidence t) (negative : outcome ≠ .succeeded) :
    Hydra.Web.Jobsets.RemoteService.readBuild service observed started intent key context s =
      .ok { finish := fun _ => pure {
        selection := ⟨intent.origin.name, intent.origin.selection⟩
        status := if outcome = .cancelled then .cancelled else .failed
        derivationPath := evidence.derivationPath } } t := by
  simp only [Hydra.Web.Jobsets.RemoteService.readBuild, configured, scheduledBuild]
  rw [Hydra.WP.EIO.bind_of_ok _ progress, Hydra.WP.EIO.bind_of_ok _ decoded]
  cases outcome <;> [contradiction; skip; skip] <;> exact Hydra.WP.EIO.pure_eq _ _
/-- Only a complete accounted inventory with a successful evaluation
can report an aggregate cancellation. The other rows must all have a
successful or cancelled decision. -/
public theorem cancelled_iff (selections : Array Selection) (evaluation : EvaluationStatus)
    (builds : Array Build) (accounting : DurableEvaluator.Accounting) :
    (verdict selections evaluation builds accounting).1 = .cancelled ↔
      accounting = .accounted ∧ evaluation.status = .succeeded ∧
      (builds.toList.map Build.selection).Perm selections.toList ∧
      (∃ b ∈ builds, b.status = .cancelled) ∧
      ∀ b ∈ builds, b.status = .succeeded ∨ b.status = .cancelled := by
  have hasC : builds.any (·.status == .cancelled) = true ↔ ∃ b ∈ builds, b.status = .cancelled := by
    simp [Array.any_eq_true, Array.mem_iff_getElem]
  cases accounting with | pending => simp [verdict] | rejected => simp [verdict]; split <;> simp | accounted =>
    simp only [verdict, true_and]; split <;> rename_i h1
    · simp only [Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, beq_iff_eq] at h1
      exact iff_of_false (by simp) fun ⟨_, _, ⟨b, mem, hb⟩, _⟩ => by rw [h1.1.2 b mem] at hb; contradiction
    · split <;> rename_i h2 <;> simp only [Bool.and_eq_true, hasC, Array.all_eq_true_iff_forall_mem,
        beq_iff_eq, exactSelections_iff, Bool.or_eq_true] at h2
      · exact iff_of_true rfl ⟨h2.1.1.1, h2.2, h2.1.1.2, h2.1.2⟩
      · exact iff_of_false (by split_ifs <;> simp) fun ⟨ok, perm, any, all⟩ => h2 ⟨⟨⟨ok, any⟩, all⟩, perm⟩
end Hydra.Web.Jobsets.DecisionStatus

namespace Hydra.Web.Jobsets.UnreservedResolution
open Hydra.Controller Hydra.Completion Hydra.WP
open Hydra.Controller.RealizationHandoff (SelectedIntent)
/-- Build the admission key passed to the runtime observer for this attempt and selection. -/
@[expose] public def admission (run : DurableReceipt) (intent : SelectedIntent)
    (evidence : WorkEvidence) : Admission :=
  ⟨⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩,
    ⟨intent.origin.name, intent.origin.selection⟩, ⟨evidence.derivationPath, evidence.outputs⟩⟩

variable {service : RemoteService} {run : DurableReceipt} {intent : SelectedIntent}
  {key : Key} {runtime : Runtime} {evidence : WorkEvidence} {origin : String}
  {assignment : Authorized.Assignment} {s u v w x y z : World}
variable (direct : RemoteService.dispatcher service s = .ok (runtime, origin) u)
  (decoded : WorkEvidence.decode intent u = .ok evidence v)
  (plain : Hydra.Web.Jobsets.Stores.publication (RemoteService.stores service) = none)
  (reserved : (Hydra.Web.Jobsets.Stores.completion (RemoteService.stores service)).reserve key v = .ok () w)
variable (assigned : (Hydra.Web.Jobsets.Stores.completion (RemoteService.stores service)).assign key none w =
    .ok (some assignment) x)
  (active : Hydra.Web.Jobsets.RemoteService.noteBuild service run key (fun _ => Hydra.Web.Jobsets.BuildObservation.mk true none) x =
    ⟨(), y⟩)
private def note (service : RemoteService) (run : DurableReceipt) (key : Key) (message : String) : IO Unit :=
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
  rw [EIO.bind_of_ok _ direct]; dsimp only; rw [EIO.bind_of_ok _ decoded]; simp only [plain]
  rw [EIO.bind_of_ok _ reserved, EIO.bind_of_ok _ assigned]; dsimp only
  unfold Hydra.Web.Jobsets.RemoteService.observeBuild Hydra.Web.Jobsets.RemoteService.withBuildActivity
  rw [EIO.bind_of_ok _ (a := ()) (t := y) (by rw [EIO.lift_BaseIO_eq, active]), bind_assoc]
  erw [IOBridge.tryFinally_bind_ok _ _ (a := .error failure) (t := z) (by erw [EIO.lift_BaseIO_eq, seen]; rfl)]
  cases failure with
  | unconfirmed _ =>
    unfold noteUnconfirmed note; apply congrArg (tryFinally · (clear service run key) z)
    funext state; simp only [Except.map, Except.mapError]; exact EIO.bind_of_ok _ (EIO.pure_eq _ state)
  | failed _ =>
    unfold recordRefusal note; apply congrArg (tryFinally · (clear service run key) z)
    funext state; simp only [Except.map, Except.mapError, JobsetDispatch.Failure.message]; rw [bind_assoc]
    cases hres : (Hydra.Web.Jobsets.Stores.completion (RemoteService.stores service)).resolve key assignment .failed state with
    | error => rw [EIO.bind_of_error _ hres, EIO.bind_of_error _ hres]
    | ok _ => rw [EIO.bind_of_ok _ hres, EIO.bind_of_ok _ hres]; split <;> simp only [pure_bind]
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
end Hydra.Web.Jobsets.UnreservedResolution

namespace Hydra.Web.Jobsets
open Hydra.Jobset
open DurableEvaluator (Accounting)
/-- Only order may differ between the successful displayed builds and the
registered selection. This does not require a currently retained output. -/
public theorem displayRun_succeeded_iff (receipt : DurableReceipt) (evaluation : EvaluationStatus)
    (builds : Array Build) (accounting : Accounting) (message : Option String) :
    (displayRun receipt evaluation builds accounting message).val.status = .succeeded ↔
      accounting = .accounted ∧ evaluation.status = .succeeded ∧
      (∀ b ∈ builds, b.status = .succeeded) ∧
      (builds.toList.map Build.selection).Perm receipt.binding.selections.toList := by
  change (verdict _ _ _ _).1 = .succeeded ↔ _
  cases accounting with | pending => simp [verdict] | rejected => simp [verdict]; split <;> simp | accounted =>
    simp only [verdict, true_and]
    split <;> rename_i h <;> simp only [Bool.and_eq_true, Array.all_eq_true_iff_forall_mem,
      beq_iff_eq, exactSelections_iff, and_assoc] at h
    · exact iff_of_true rfl h
    · rw [iff_false_intro h]; split_ifs <;> simp
end Hydra.Web.Jobsets

namespace Hydra.Web.Jobsets.Scoped
end Hydra.Web.Jobsets.Scoped
