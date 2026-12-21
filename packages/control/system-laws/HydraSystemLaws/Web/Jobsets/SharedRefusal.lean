module

public import HydraAuthorityLaws.Execution.RequestResolution.Refinement
public import HydraWebLocalLaws.Jobsets.DirectProfile
public import HydraWebGatewayLaws.Jobsets.SharedResult
public import HydraWeb.Jobsets.Remote
public import HydraWebGatewayLaws.Jobsets.Remote
import all HydraWeb.Jobsets.Remote
import all HydraWeb.Jobsets.Publication
import all HydraWeb.Jobsets.SharedResult
import all HydraWebGatewayLaws.Jobsets.SharedResult
import all HydraAdmission.SharedRealization
import all HydraDelivery.PublicationDispatch
import all HydraDirect.JobsetDispatch
import all HydraAuthorityLaws.Execution.RequestResolution
public import HydraFoundationProof.WP

/-! Refusal policy at the acquired direct gateway, before the caller's
activity closes. Provider fidelity and the original request remain explicit. -/
namespace Hydra.Web.Jobsets.SharedRefusal
open Hydra.Controller Hydra.Completion Hydra.Jobset Hydra.Evaluator Hydra.RequestResolution Hydra.WP Std.WP
open Hydra.Controller.RealizationHandoff (SelectedIntent)

/-- Reconstruct the admission used by the acquired shared branch. -/
public def selection (run : DurableReceipt) (intent : SelectedIntent) (e : WorkEvidence) : Admission :=
  ⟨⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩,
    ⟨intent.origin.name, intent.origin.selection⟩, ⟨e.derivationPath, e.outputs⟩⟩

variable {service : RemoteService} {pool : SharedResult.Pool} {run : DurableReceipt}
  {intent : SelectedIntent} {key : Key} {r : Runtime} {e : WorkEvidence} {store : String}
  {lease : SharedResult.Lease} {s u v w x y z t : World} {m : String}
variable (direct : RemoteService.dispatcher service s = .ok (r, store) u)
  (decoded : WorkEvidence.decode intent u = .ok e v) (picked : selectedForShared run intent e = true)
  (live : IO.checkCanceled v = ⟨false, w⟩)
  (held : pool.acquire key (sharedWork store intent e).encode w = .ok (.acquired lease) x)
  (active : Hydra.Web.Jobsets.RemoteService.noteBuild service run key (fun _ => Hydra.Web.Jobsets.BuildObservation.mk true none) x = ⟨(), y⟩)

include direct decoded in
/-- A crossed parent or absent selection stops before pool acquisition. -/
public theorem not_selected (rejected : selectedForShared run intent e = false) :
    Hydra.Web.Jobsets.RemoteService.buildShared service pool run intent key s = .ok false v := by
  apply Triple.ok_of; unfold Hydra.Web.Jobsets.RemoteService.buildShared; set_option experimental.vcgen true in vcgen <;> simp_all

/-- After the observation the remaining work is exactly the diagnostic and
activity cleanup. The diagnostic may also occur on the terminal branch. -/
public def noted (service : RemoteService) (run : DurableReceipt) (key : Key)
    (m : String) (result : Bool) : IO Bool :=
  tryFinally (do
    Hydra.Web.Jobsets.RemoteService.noteBuild service run key (fun b =>
      Hydra.Web.Jobsets.BuildObservation.mk (Hydra.Web.Jobsets.BuildObservation.active b) (some (.error m)))
    pure result)
    (liftM (Hydra.Web.Jobsets.RemoteService.noteBuild service run key (fun b =>
      Hydra.Web.Jobsets.BuildObservation.mk false (Hydra.Web.Jobsets.BuildObservation.result b))) : IO Unit)

private theorem noted_ok (service : RemoteService) (run : DurableReceipt) (key : Key)
    (m : String) (result : Bool) (z : World) :
    ∃ t, noted service run key m result z = .ok result t := by
  let f1 := RemoteService.noteBuild service run key (fun b => ⟨b.active, some (.error m)⟩)
  let f2 := RemoteService.noteBuild service run key (fun b => ⟨false, b.result⟩)
  cases h1 : f1 z with | mk _ s1 => cases h2 : f2 s1 with | mk _ s2 =>
    exact ⟨s2, Triple.ok_of (by unfold noted; set_option experimental.vcgen true in vcgen; simp_all [f1, f2])⟩

private theorem pending_of_noted {f : IO Bool}
    {service : RemoteService} {run : DurableReceipt} {key : Key} {m : String} {z s : World}
    (hf : ∀ t, noted service run key m false z = .ok false t → f s = .ok false t) :
    f s = noted service run key m false z ∧ ∃ t, f s = .ok false t :=
  let ⟨t, ht⟩ := noted_ok service run key m false z
  ⟨(hf t ht).trans ht.symm, t, hf t ht⟩

include direct decoded picked live held active in
/-- After an unconfirmed observation the acquired caller records the diagnostic
and finishes activity with false. There is no terminal or release step here. -/
public theorem pending (seen : r.observeBundleFrom e.originStore (selection run intent e) none y =
    ⟨.error (.unconfirmed m), z⟩) :
    Hydra.Web.Jobsets.RemoteService.buildShared service pool run intent key s =
      noted service run key m false z ∧
    ∃ t, Hydra.Web.Jobsets.RemoteService.buildShared service pool run intent key s = .ok false t := by
  refine pending_of_noted fun t ht => ?_
  apply Triple.of_ok ht; unfold noted; set_option experimental.vcgen true in vcgen
  apply Triple.ok_of; unfold RemoteService.buildShared RemoteService.withBuildActivity
  set_option experimental.vcgen true in vcgen <;> grind [selection, sharedWork, JobsetDispatch.Failure.message]

include direct decoded picked live held active in
private theorem terminal (seen : r.observeBundleFrom e.originStore (selection run intent e) none y =
    ⟨.error (.failed m), z⟩) :
    Hydra.Web.Jobsets.RemoteService.buildShared service pool run intent key s = .ok true t ↔
      ∃ a, lease.complete .failed z = .ok true a ∧ noted service run key m true a = .ok true t := by
  refine ⟨fun hOk => ?_, fun ⟨a, _, hNoted⟩ => by
    apply Triple.of_ok hNoted; unfold noted; set_option experimental.vcgen true in vcgen
    apply Triple.ok_of; unfold RemoteService.buildShared RemoteService.withBuildActivity
    set_option experimental.vcgen true in vcgen <;> grind [selection, sharedWork, JobsetDispatch.Failure.message]⟩
  rcases hComp : lease.complete .failed z with ⟨b, a⟩ | ⟨_, _⟩
  · have ⟨rfl, hNoted⟩ : b = true ∧ noted service run key m true a = .ok true t := by
      apply Triple.of_ok hOk; unfold RemoteService.buildShared RemoteService.withBuildActivity
      set_option experimental.vcgen true in vcgen <;>
        first | grind [selection, sharedWork] | (apply Triple.ok_of; unfold noted; set_option experimental.vcgen true in vcgen; grind [selection, sharedWork, JobsetDispatch.Failure.message])
    exact ⟨a, rfl, hNoted⟩
  · exfalso; apply Triple.of_ok hOk; unfold RemoteService.buildShared RemoteService.withBuildActivity
    set_option experimental.vcgen true in vcgen <;> grind [selection, sharedWork]

include direct decoded picked live held active in
/-- A positive acknowledgement after a checked observation requires both
the admitted output path and completion calls for this exact lease. -/
public theorem succeeded {result : ObservedRealization (selection run intent e)}
    (seen : r.observeBundleFrom e.originStore (selection run intent e) none y =
      ⟨.ok result, z⟩)
    (done : Hydra.Web.Jobsets.RemoteService.buildShared service pool run intent key s = .ok true t) :
    result.result.worker = r.workerName result.bundle ∧
    result.bundle.interpretation.output e.derivationPath intent.origin.selection = some result.result.path ∧
    OutputPath.agrees e.outputs intent.origin.selection result.result.path = true ∧
    (sharedWork store intent e).encode = lease.dispatch.descriptor ∧
    ∃ a, SharedResult.CompletionCalls lease result z a := by
  obtain ⟨_, worker, path, agrees⟩ := Runtime.observeBundleFrom_sound seen
  have _ := picked; refine ⟨worker, path, agrees, ?_⟩
  rcases hComp : SharedResult.complete lease (sharedWork store intent e).origin intent.ordinal
      (selection run intent e) result z with ⟨b, a⟩ | ⟨_, _⟩
  · have hb : b = true := by
      apply Triple.of_ok done; unfold RemoteService.buildShared RemoteService.withBuildActivity
      set_option experimental.vcgen true in vcgen <;> grind [selection, sharedWork]
    subst hb; obtain ⟨mW, calls⟩ := (SharedResult.complete_iff result).mp hComp; exact ⟨mW, a, calls⟩
  · exfalso; apply Triple.of_ok done; unfold RemoteService.buildShared RemoteService.withBuildActivity
    set_option experimental.vcgen true in vcgen <;> grind [selection, sharedWork]

private theorem acquired (held : pool.acquire key (sharedWork store intent e).encode w =
    .ok (.acquired lease) x) :
    lease.key = key ∧ lease.dispatch.descriptor = (sharedWork store intent e).encode ∧
      Hydra.Controller.SharedRealization.Lease.pool lease = pool := by
  apply Triple.of_ok held; unfold SharedRealization.Pool.acquire
  set_option experimental.vcgen true in vcgen <;> simp_all
  all_goals (subst_vars; rfl)

/-- The particular request facts needed for a pre-launch refusal. -/
public structure Demand where
  /-- The parent evaluation, including its attempt number. -/
  parent : Journal.Attempt
  /-- Invocation, output and evaluated job. -/
  admission : Admission
  /-- Resolved store from which the requirement was read. -/
  origin : String
  /-- Retained report ordinal. -/
  ordinal : Nat

/-- A refusal-only policy. The cited system must come from this origin read.
The original inventory determines whether the answer is definitive. -/
public def policy (workers : Array JobsetDispatch.Worker) (tools : Tools) (s t : World) :
    Policy Unit Demand UInt64 (Demand × Journal.Attempt × String) Nat ByteArray String where
  acceptsOutput _ _ _ := False
  establishesFailure request attempt system :=
    let d := attempt.provenance.1
    d = request.intent ∧
    attempt.provenance.2.1 = d.parent ∧
    attempt.provenance.2.2 = (Publication.describe d.origin d.ordinal d.admission).encode ∧
    Agent.requiredSystem tools.nix ⟨tools.nixStore, d.origin⟩
      tools.storeDir d.admission.job d.admission.selection.output s = .ok system t ∧
    workers.any (·.systems.contains system) = false

/-- The lease supplies the claimant, assignment and retained descriptor.
Refusal before launch supplies no execution start. -/
public def citation (lease : SharedResult.Lease) (d : Demand) (parent : Journal.Attempt) (atTime : Nat) :
    RequestResolution.Attempt UInt64 (Demand × Journal.Attempt × String) Nat :=
  ⟨lease.key, lease.dispatch.claimant, lease.dispatch.assignment,
    (d, parent, lease.dispatch.descriptor), atTime, none⟩

/-- Resolve an omitted origin against the configured store. -/
public def selected (run : DurableReceipt) (intent : SelectedIntent) (e : WorkEvidence) (store : String) :
    Demand := ⟨run.attempt, selection run intent e, e.originStore.getD store, intent.ordinal⟩

/-- A failure resolution and subsequent release for the same grant.
The release reply can report an unchanged slot. -/
public def Acknowledged (pool : SharedResult.Pool) (key : Key) (lease : SharedResult.Lease)
    (s t : World) : Prop :=
  let authority := Hydra.Controller.SharedRealization.Pool.store pool
  ∃ reply u changed,
    authority.resolve key lease.dispatch.claimant lease.dispatch.assignment .failed s = .ok reply u ∧
    (reply = .committed ∨ reply = .alreadyCommitted) ∧
    authority.release key lease.dispatch.assignment u = .ok changed t

include direct decoded picked live held active in
/-- The observed refusal identifies a system at the selected origin. Returning
true then requires exactly the resolve, release and local bookkeeping calls.
The original demand and inventory independently determine admissibility. -/
public theorem classified {c : Config} {processes : Option Iets.Processes}
    {planner : Option JobsetDispatch.Planner} {workers : Array JobsetDispatch.Worker}
    {p q : World} (configured : c.workers = some workers)
    (started : c.runtime processes planner p = .ok r q) (origin : store = c.tools.store)
    (seen : r.observeBundleFrom e.originStore (selection run intent e) none y =
      ⟨.error (.failed m), z⟩) (request : Request Unit Demand Nat)
    (accepted : Array JobsetDispatch.Worker) (atTime : Nat) :
    ∃ system,
      Agent.requiredSystem c.tools.nix ⟨c.tools.nixStore, e.originStore.getD store⟩
        c.tools.storeDir (selection run intent e).job intent.origin.selection y = .ok system z ∧
      workers.any (·.systems.contains system) = false ∧
      m = s!"no configured realization worker supports {system}" ∧
      (Hydra.Web.Jobsets.RemoteService.buildShared service pool run intent key s = .ok true t ↔
        ∃ a, Acknowledged pool key lease z a ∧ noted service run key m true a = .ok true t) ∧
      (request.propose (policy accepted c.tools y z)
          (citation lease (selected run intent e store) intent.origin.attempt atTime)
          (.failure system) = some .failed ↔
        key = request.key ∧ selected run intent e store = request.intent ∧
          intent.origin.attempt = run.attempt ∧ accepted.any (·.systems.contains system) = false) := by
  subst store
  obtain ⟨system, read, unsupported, message⟩ :=
    (Config.runtime_failed_iff c processes planner workers configured r p q started _ _ none y z m).mp seen
  obtain ⟨same, descriptor, authority⟩ := acquired held
  refine ⟨system, read, unsupported, message, ?_, ?_⟩
  · rw [terminal direct decoded picked live held active seen]
    simp only [Hydra.Controller.SharedRealization.completed, Acknowledged, authority, same]
  · rw [Request.propose_eq_some_iff]
    simp only [Request.admits, citation, policy, same, descriptor, WorkerObservation.proposal, and_true]
    exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, rfl, read, h.2.2.2⟩⟩

include held in
/-- With the same read and held lease, changing only one worker's advertised
systems turns inadmissible evidence into a failure proposal. Version one of the
store binding omitted inventory. -/
public theorem lost_support (tools : Tools) (atTime : Nat)
    (parent : intent.origin.attempt = run.attempt)
    (read : Agent.requiredSystem tools.nix ⟨tools.nixStore, e.originStore.getD store⟩
        tools.storeDir (selection run intent e).job intent.origin.selection y = .ok "x86_64-linux" z) :
    let d := selected run intent e store
    let request : Request Unit Demand Nat := ⟨key, (), d, none, none⟩
    let proposal := fun workers => request.propose (policy workers tools y z)
      (citation lease d intent.origin.attempt atTime) (.failure "x86_64-linux")
    proposal #[⟨"worker", "daemon", #["x86_64-linux"], 1⟩] = none ∧
    proposal #[⟨"worker", "daemon", #["aarch64-linux"], 1⟩] = some .failed := by
  obtain ⟨same, descriptor, _⟩ := acquired held; dsimp only
  exact ⟨by simp [Request.propose, Request.admits, policy],
    (Request.propose_eq_some_iff ..).mpr ⟨⟨same, rfl, parent, descriptor, read, by simp⟩, rfl⟩⟩

/-- With the same requirement observation, an inventory replacement admits no
additional refusal precisely when it preserves support for this demand. -/
public theorem noExtra_iff (request : Request Unit Demand Nat) (tools : Tools) (s t : World)
    (original replacement : Array JobsetDispatch.Worker) :
    request.NoExtra (policy replacement tools s t) request (policy original tools s t) ↔
      ∀ system, Agent.requiredSystem tools.nix ⟨tools.nixStore, request.intent.origin⟩
          tools.storeDir request.intent.admission.job request.intent.admission.selection.output s =
            .ok system t →
        original.any (·.systems.contains system) = true →
        replacement.any (·.systems.contains system) = true := by
  rw [Request.noExtra_iff]
  refine ⟨fun restrict system read supported => ?_, fun keep => ⟨rfl, rfl, fun a _ =>
      ⟨fun _ _ h => False.elim h, fun system ⟨same, parent, desc, read, unsup⟩ =>
        ⟨same, parent, desc, read, by
          cases h : original.any (·.systems.contains system) with
          | false => rfl | true => rw [same] at read; exact Bool.noConfusion ((keep system read h).symm.trans unsup)⟩⟩⟩⟩
  let d := request.intent
  let citation : RequestResolution.Attempt UInt64 (Demand × Journal.Attempt × String) Nat :=
    ⟨request.key, 0, 0, (d, d.parent, (Publication.describe d.origin d.ordinal d.admission).encode), 0, none⟩
  cases h : replacement.any (·.systems.contains system) with
  | true => rfl | false => exact Bool.noConfusion (supported.symm.trans ((restrict.2.2 citation rfl).2 system ⟨rfl, rfl, rfl, read, h⟩).2.2.2.2)

section Bound
variable {old c : Config} {bytes : ByteArray} {first next : Array JobsetDispatch.Worker}
  (original : SharedResult.binding old = .ok bytes) (reopened : SharedResult.binding c = .ok bytes)
  (before : old.workers = some first) (after : c.workers = some next)
  {processes : Option Iets.Processes} {planner : Option JobsetDispatch.Planner} {p q : World}
  (started : c.runtime processes planner p = .ok r q) (origin : store = c.tools.store)

include original reopened before after in
/-- Every replacement that opens the same policy admits no additional
refusal for the same provider observation. -/
public theorem noExtra (request : Request Unit Demand Nat) (s t : World) :
    request.NoExtra (policy next c.tools s t) request (policy first c.tools s t) := by
  apply (noExtra_iff ..).mpr; intro system _ supported
  rw [← (SharedResult.same_support original reopened before after).2.2 system]; exact supported

include direct decoded picked live held active after started origin in
/-- A failed requirement call reaches the pending branch even when the
diagnostic coincides with the text of a policy refusal. -/
public theorem unavailable {cause : IO.Error}
    (missing : Agent.requiredSystem c.tools.nix ⟨c.tools.nixStore, e.originStore.getD store⟩
      c.tools.storeDir (selection run intent e).job intent.origin.selection y = .error cause z) :
    Hydra.Web.Jobsets.RemoteService.buildShared service pool run intent key s =
      noted service run key cause.toString false z ∧
    ∃ t, Hydra.Web.Jobsets.RemoteService.buildShared service pool run intent key s = .ok false t := by
  subst store
  exact pending direct decoded picked live held active
    (Config.requirement_error c processes planner next after r p q started _ _ _ _ _ _ missing)

include direct decoded picked live held active original reopened before after started origin in
/-- A definitive unsupported result admits refusal under the original
support policy for the retained key and demand. Returning true additionally
requires the matching authority calls and local cleanup. -/
public theorem retained_refusal {system : String}
    (read : Agent.requiredSystem c.tools.nix ⟨c.tools.nixStore, e.originStore.getD store⟩
      c.tools.storeDir (selection run intent e).job intent.origin.selection y = .ok system z)
    (unsupported : next.any (·.systems.contains system) = false)
    (request : Request Unit Demand Nat) (atTime : Nat) :
    (request.propose (policy first c.tools y z)
        (citation lease (selected run intent e store) intent.origin.attempt atTime)
        (.failure system) = some .failed ↔
      key = request.key ∧ selected run intent e store = request.intent) ∧
    (Hydra.Web.Jobsets.RemoteService.buildShared service pool run intent key s = .ok true t ↔
      ∃ a, Acknowledged pool key lease z a ∧
        noted service run key s!"no configured realization worker supports {system}" true a = .ok true t) := by
  subst store
  have seen := (Config.runtime_failed_iff c processes planner next after r p q started
    (selection run intent e) e.originStore none y z _).mpr ⟨system, read, unsupported, rfl⟩
  obtain ⟨_, same, _, _, done, admissible⟩ :=
    classified (t := t) direct decoded picked live held active after started rfl seen request first atTime
  rw [read] at same; cases same
  have parent : intent.origin.attempt = run.attempt := of_decide_eq_true (Bool.and_eq_true_iff.mp picked).1
  rw [admissible, parent, (SharedResult.same_support original reopened before after).2.2, unsupported]
  exact ⟨by simp, done⟩
end Bound
end Hydra.Web.Jobsets.SharedRefusal

namespace Hydra.Web.Jobsets.ReservedPublicationRecovery
open Hydra.Controller Hydra.Completion Hydra.WP Std.WP
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open SharedRefusal (selection noted)

variable {service : RemoteService} {pub : Hydra.Web.Jobsets.ReservedPublication} {run : DurableReceipt}
  {intent : SelectedIntent} {key : Key} {r : Runtime} {e : WorkEvidence} {store : String}
  {lease : SharedResult.Lease} {s u v w x y z t : World} {m : String}
variable (localRoute : Hydra.Web.Jobsets.Stores.worker (RemoteService.stores service) = none)
  (reserved : Hydra.Web.Jobsets.Stores.reservedPublication (RemoteService.stores service) = some pub)
  (direct : RemoteService.dispatcher service s = .ok (r, store) u) (decoded : WorkEvidence.decode intent u = .ok e v)
  (picked : selectedForShared run intent e = true) (live : IO.checkCanceled v = ⟨false, w⟩)

include localRoute reserved in
/-- Forward the exact completion bit, including an inconclusive observation. -/
public theorem forwards :
    RemoteService.build service run intent key =
      Hydra.Web.Jobsets.RemoteService.buildReservedPublication service pub run intent key := by
  simp only [RemoteService.build, localRoute, reserved, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]

include localRoute reserved direct decoded picked live in
/-- Previously accounted work goes only to exact recovery. Missing evidence
returns its negative reply to the caller without another realization. -/
public theorem revisit
    (held : (Hydra.Web.Jobsets.ReservedPublication.pool pub).acquire key (sharedWork store intent e).encode w =
      .ok .alreadyAccounted x) :
    RemoteService.build service run intent key s =
      (Hydra.Web.Jobsets.ReservedPublication.destination pub).recover (Hydra.Web.Jobsets.ReservedPublication.pool pub) key
        (sharedWork store intent e) x := by
  rw [forwards localRoute reserved]
  unfold RemoteService.buildReservedPublication
  erw [EIO.bind_of_ok _ direct]; dsimp only; erw [EIO.bind_of_ok _ decoded]
  simp only [picked, ↓reduceIte]; erw [EIO.bind_of_ok _ (BaseIO.toEIO_eq_ok.mpr live)]
  simp only [Bool.false_eq_true, ↓reduceIte]; erw [EIO.bind_of_ok _ held]; rfl

variable (held : (Hydra.Web.Jobsets.ReservedPublication.pool pub).acquire key (sharedWork store intent e).encode w =
    .ok (.acquired lease) x)
  (active : Hydra.Web.Jobsets.RemoteService.noteBuild service run key (fun _ => Hydra.Web.Jobsets.BuildObservation.mk true none) x = ⟨(), y⟩)

include localRoute reserved direct decoded picked live held active in
/-- After an unconfirmed observation the acquired caller records the diagnostic
and finishes activity with false. There is no terminal or release step here. -/
public theorem pending (seen : r.observeBundleFrom e.originStore (selection run intent e) none y =
    ⟨.error (.unconfirmed m), z⟩) :
    RemoteService.build service run intent key s = noted service run key m false z ∧
    ∃ t, RemoteService.build service run intent key s = .ok false t := by
  rw [forwards localRoute reserved]
  refine SharedRefusal.pending_of_noted fun t ht => ?_
  apply Triple.of_ok ht; unfold noted; set_option experimental.vcgen true in vcgen
  apply Triple.ok_of; unfold RemoteService.buildReservedPublication RemoteService.withBuildActivity
  set_option experimental.vcgen true in vcgen <;> grind [selection, sharedWork, Publication.describe, JobsetDispatch.Failure.message]

include localRoute reserved direct decoded picked live held active in
/-- The terminal reply for a refusal requires acknowledgement of the failure. -/
public theorem refused (seen : r.observeBundleFrom e.originStore (selection run intent e) none y =
    ⟨.error (.failed m), z⟩) :
    RemoteService.build service run intent key s = .ok true t ↔
      ∃ a, lease.complete .failed z = .ok true a ∧ noted service run key m true a = .ok true t := by
  rw [forwards localRoute reserved]
  refine ⟨fun hOk => ?_, fun ⟨a, _, hNoted⟩ => by
    apply Triple.of_ok hNoted; unfold noted; set_option experimental.vcgen true in vcgen
    apply Triple.ok_of; unfold RemoteService.buildReservedPublication RemoteService.withBuildActivity
    set_option experimental.vcgen true in vcgen <;> grind [selection, sharedWork, Publication.describe, JobsetDispatch.Failure.message]⟩
  rcases hComp : lease.complete .failed z with ⟨b, a⟩ | ⟨_, _⟩
  · have ⟨rfl, hNoted⟩ : b = true ∧ noted service run key m true a = .ok true t := by
      apply Triple.of_ok hOk; unfold RemoteService.buildReservedPublication RemoteService.withBuildActivity
      set_option experimental.vcgen true in vcgen <;>
        first | grind [selection, sharedWork, Publication.describe] | (apply Triple.ok_of; unfold noted; set_option experimental.vcgen true in vcgen; grind [selection, sharedWork, Publication.describe, JobsetDispatch.Failure.message])
    exact ⟨a, rfl, hNoted⟩
  · exfalso; apply Triple.of_ok hOk; unfold RemoteService.buildReservedPublication RemoteService.withBuildActivity
    set_option experimental.vcgen true in vcgen <;> grind [selection, sharedWork, Publication.describe]

include localRoute reserved direct decoded picked live held active in
/-- A prepared reference alone does not settle the caller. After a successful
proposal the exact lease must acknowledge its decision. -/
public theorem prepared {result : ObservedRealization (selection run intent e)}
    {decision : Evidenced.Decision ByteArray} {a : World}
    (seen : r.observeBundleFrom e.originStore (selection run intent e) none y = ⟨.ok result, z⟩)
    (proposal : ((Hydra.Web.Jobsets.ReservedPublication.destination pub).propose lease (e.originStore.getD store)
      intent.ordinal (selection run intent e) result).toBaseIO z = ⟨.ok (some decision), a⟩) :
    (∃ t, RemoteService.build service run intent key s = .ok true t) ↔
      ∃ t, lease.complete decision a = .ok true t := by
  rw [forwards localRoute reserved]
  have _ := picked; have _ := active; have _ := seen; have _ := proposal
  refine ⟨fun ⟨t, done⟩ => ?_, fun ⟨c, hComp⟩ => ?_⟩
  · apply Triple.of_ok done; unfold RemoteService.buildReservedPublication RemoteService.withBuildActivity
    set_option experimental.vcgen true in vcgen <;> grind [selection, sharedWork, Publication.describe]
  · let f1 := RemoteService.noteBuild service run key (fun x => ⟨x.active, some (.ok result.result)⟩)
    let f2 := RemoteService.noteBuild service run key (fun x => ⟨false, x.result⟩)
    cases h1 : f1 c with | mk _ c1 => cases h2 : f2 c1 with | mk _ c2 =>
      exact ⟨c2, Triple.ok_of (by unfold RemoteService.buildReservedPublication RemoteService.withBuildActivity; set_option experimental.vcgen true in vcgen <;> grind [selection, sharedWork, Publication.describe])⟩

include localRoute reserved direct decoded picked live in
/-- A positive revisit requires the original claim and an acknowledged decision
with a release reply. Pending work needs a recovered proposal without production.
A terminal read reuses the original determination under writer continuity. -/
public theorem confirmed
    (held : (Hydra.Web.Jobsets.ReservedPublication.pool pub).acquire key (sharedWork store intent e).encode w =
      .ok .alreadyAccounted x) :
    RemoteService.build service run intent key s = .ok true t ↔
      let pool := Hydra.Web.Jobsets.ReservedPublication.pool pub
      let dest := Hydra.Web.Jobsets.ReservedPublication.destination pub
      let work := sharedWork store intent e
      ∃ dispatch a b c decision changed,
        SharedResult.Claimed pool key work dispatch x a ∧
        ((pool.read key a = .ok .pending b ∧
          PublicationDispatch.propose (Publication.Destination.retention dest) key dispatch work
            (pure none) b = .ok (some decision) c) ∨
         (pool.read key a = .ok (.terminal decision) b ∧ b = c ∧ decision ≠ .cancelled)) ∧
        SharedResult.Settled pool key dispatch decision changed c t := by
  rw [revisit localRoute reserved direct decoded picked live held]
  unfold Publication.Destination.recover; rw [SharedResult.recovery_iff]
  refine ⟨fun ⟨d, a, c, dec, chg, claimed, insp, settled⟩ => ?_,
    fun ⟨d, a, b, c, dec, chg, claimed, h, settled⟩ => ⟨d, a, c, dec, chg, claimed, ?_, settled⟩⟩
  · obtain ⟨status, b, read, done⟩ := EIO.bind_ok insp
    refine ⟨d, a, b, c, dec, chg, claimed, ?_, settled⟩
    cases status with
    | unknown => cases (EIO.pure_ok done).1
    | pending => exact .inl ⟨read, done⟩
    | terminal dec' => cases dec' with
      | cancelled => cases (EIO.pure_ok done).1
      | _ => obtain ⟨hEq, rfl⟩ := EIO.pure_ok done; cases hEq; exact .inr ⟨read, rfl, by simp⟩
  · rcases h with ⟨read, proposed⟩ | ⟨read, rfl, valid⟩ <;> rw [EIO.bind_of_ok _ read]
    · exact proposed
    · cases dec with | cancelled => contradiction | _ => exact EIO.pure_eq (some _) b

include localRoute reserved direct decoded in
/-- A crossed parent attempt or absent selection stops before a grant read. -/
public theorem not_selected (rejected : selectedForShared run intent e = false) :
    RemoteService.build service run intent key s = .ok false v := by
  rw [forwards localRoute reserved]
  apply Triple.ok_of; unfold RemoteService.buildReservedPublication
  set_option experimental.vcgen true in vcgen <;> simp_all

variable {old c : Config} {bytes target destination : ByteArray}

/-- Each accepted encoding decodes independently to the exact destination
and direct policy bytes. -/
public theorem read_binding (encoded : SharedResult.reservedBinding c destination = .ok bytes) :
    ∃ direct, SharedResult.binding c = .ok direct ∧
      SharedResult.ReservedPolicy.read bytes = some (1, destination, direct) := by
  unfold SharedResult.reservedBinding at encoded
  cases h : SharedResult.binding c with | error => rw [h] at encoded; cases encoded | ok _ =>
    rw [h] at encoded; refine ⟨_, rfl, ?_⟩; dsimp only [Bind.bind, Except.bind] at encoded
    repeat (split at encoded <;> try cases encoded)
    assumption

variable (original : SharedResult.reservedBinding old target = .ok bytes)
  (reopened : SharedResult.reservedBinding c destination = .ok bytes)
  {first next : Array JobsetDispatch.Worker} (before : old.workers = some first) (after : c.workers = some next)

include original reopened in
/-- The destination check cannot be traded for a change of direct policy. -/
public theorem same_binding :
    target = destination ∧ ∃ direct,
      SharedResult.binding old = .ok direct ∧ SharedResult.binding c = .ok direct := by
  obtain ⟨_, initial, once⟩ := read_binding original
  obtain ⟨_, now, twice⟩ := read_binding reopened
  rw [once] at twice; cases twice; exact ⟨rfl, _, initial, now⟩

open Hydra.RequestResolution SharedRefusal Hydra.Evaluator

include original reopened before after in
/-- Replacements preserving this binding admit no extra refusal for the
same requirement observation. Names, placement and slots may change. -/
public theorem noExtra (request : Request Unit SharedRefusal.Demand Nat) (s t : World) :
    request.NoExtra (policy next c.tools s t) request (policy first c.tools s t) := by
  obtain ⟨_, _, initial, now⟩ := same_binding original reopened
  exact SharedRefusal.noExtra initial now before after request s t

include localRoute reserved direct decoded picked live held active original before after in
/-- A definitive fresh refusal cites a requirement observed at the selected
origin and absent from the original declared support. Admissibility still
requires the retained generation and demand. The acknowledgement uses the
same lease and authority as acquisition. -/
public theorem retained_refusal {processes : Option Iets.Processes}
    {planner : Option JobsetDispatch.Planner} {p q : World}
    (reopened : SharedResult.reservedBinding c (Hydra.Web.Jobsets.ReservedPublication.destination pub).binding = .ok bytes)
    (started : c.runtime processes planner p = .ok r q) (origin : store = c.tools.store)
    (seen : r.observeBundleFrom e.originStore (selection run intent e) none y =
      ⟨.error (.failed m), z⟩)
    (request : Request Unit SharedRefusal.Demand Nat) (atTime : Nat) :
    ∃ system,
      Agent.requiredSystem c.tools.nix ⟨c.tools.nixStore, e.originStore.getD store⟩
        c.tools.storeDir (selection run intent e).job intent.origin.selection y = .ok system z ∧
      first.any (·.systems.contains system) = false ∧
      (request.propose (policy first c.tools y z)
          (citation lease (selected run intent e store) intent.origin.attempt atTime)
          (.failure system) = some .failed ↔
        key = request.key ∧ selected run intent e store = request.intent) ∧
      (RemoteService.build service run intent key s = .ok true t ↔
        ∃ a, Acknowledged (Hydra.Web.Jobsets.ReservedPublication.pool pub) key lease z a ∧
          noted service run key m true a = .ok true t) := by
  subst store
  obtain ⟨_, _, initial, now⟩ := same_binding original reopened
  obtain ⟨system, read, unsupported, _⟩ := (Config.runtime_failed_iff c processes planner next
    after r p q started _ _ none y z m).mp seen
  rw [← (SharedResult.same_support initial now before after).2.2] at unsupported
  obtain ⟨same, descriptor, authority⟩ := SharedRefusal.acquired held
  have parent : intent.origin.attempt = run.attempt := of_decide_eq_true (Bool.and_eq_true_iff.mp picked).1
  refine ⟨system, read, unsupported, ?_, ?_⟩
  · rw [Request.propose_eq_some_iff]
    simp only [Request.admits, citation, policy, same, descriptor, WorkerObservation.proposal, and_true]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, parent, rfl, read, unsupported⟩⟩
  · rw [refused localRoute reserved direct decoded picked live held active seen]
    simp only [Hydra.Controller.SharedRealization.completed, Acknowledged, authority, same]
end Hydra.Web.Jobsets.ReservedPublicationRecovery
