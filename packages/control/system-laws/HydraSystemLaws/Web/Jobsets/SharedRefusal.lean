module

public import HydraAuthorityLaws.Execution.RequestResolution.Refinement
public import HydraWebLocalLaws.Jobsets.Refusal
public import HydraWebGatewayLaws.Jobsets.SharedResult
public import HydraWeb.Jobsets.Remote
public import HydraWebGatewayLaws.Jobsets.Remote
import all HydraWeb.Jobsets.Remote
import all HydraWeb.Jobsets.Publication
import all HydraWebGatewayLaws.Jobsets.SharedResult
import all HydraAdmission.SharedRealization
import all HydraDelivery.PublicationDispatch
import all HydraDirect.JobsetDispatch
import all HydraAuthorityLaws.Execution.RequestResolution
import HydraFoundationProof.WP

/-! Refusal policy at the acquired direct gateway, before the caller's
activity closes. Provider fidelity and the original request remain explicit. -/


namespace Hydra.Web.Jobsets.SharedRefusal

open Hydra.Controller Hydra.Completion Hydra.Jobset Hydra.Evaluator
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Hydra.RequestResolution

open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- Reconstruct the admission used by the acquired shared branch. -/
public def selection (run : DurableReceipt) (intent : SelectedIntent) (e : WorkEvidence) : Admission :=
  ⟨⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩,
    ⟨intent.origin.name, intent.origin.selection⟩, ⟨e.derivationPath, e.outputs⟩⟩

variable {service : RemoteService} {pool : SharedResult.Pool} {run : DurableReceipt}
  {intent : SelectedIntent} {key : Key} {r : Runtime} {e : WorkEvidence} {store : String}
  {lease : SharedResult.Lease} {s u v w x y z t : Token} {m : String}

variable (direct : RemoteService.dispatcher service s = .ok (r, store) u)
  (decoded : WorkEvidence.decode intent u = .ok e v)
  (picked : selectedForShared run intent e = true)
  (live : IO.checkCanceled v = ⟨false, w⟩)
  (held : pool.acquire key (sharedWork store intent e).encode w = .ok (.acquired lease) x)
  (active : Hydra.Web.Jobsets.RemoteService.noteBuild service run key (fun _ => Hydra.Web.Jobsets.BuildObservation.mk true none) x = ⟨(), y⟩)

private theorem lift {α} {f : BaseIO α} {a : α} (h : f s = ⟨a,t⟩) :
    (liftM f : IO α) s = .ok a t := by
  apply Triple.ok_of
  set_option experimental.vcgen true in vcgen <;>
    (rename_i h'; rw [h] at h'; cases h'; rfl)

private theorem eio_bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {s t : Token} (h : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen
  subst_vars
  exact ⟨_, _, by assumption, by assumption⟩

private theorem eio_pure_eq {ε α : Type} (a : α) (s : Token) :
    (pure a : EIO ε α) s = .ok a s := by
  apply Triple.ok_of
  set_option experimental.vcgen true in vcgen

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Token}
    (h : (pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen <;> assumption

private theorem eio_throw_ok {ε α : Type} {e : ε} {b : α} {s t : Token}
    (h : (throw e : EIO ε α) s = .ok b t) : False := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen

private theorem tryFinally_throw {α β : Type} {e : IO.Error} {cleanup : IO β}
    {r : α} {s t : Token} (h : tryFinally (throw e : IO α) cleanup s = .ok r t) : False := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen

include direct decoded in
/-- A crossed parent or absent selection stops before pool acquisition. -/
public theorem not_selected (rejected : selectedForShared run intent e = false) :
    Hydra.Web.Jobsets.RemoteService.buildShared service pool run intent key s = .ok false v := by
  unfold Hydra.Web.Jobsets.RemoteService.buildShared
  erw [EIO.bind_of_ok _ direct]
  dsimp only
  erw [EIO.bind_of_ok _ decoded]
  simp only [rejected, Bool.false_eq_true, ↓reduceIte]
  exact eio_pure_eq false v

private theorem through {α} {f : IO α} {a : α} (k : α → IO Bool) (cleanup : IO Unit)
    (h : f s = .ok a t) : tryFinally (f >>= k) cleanup s = tryFinally (k a) cleanup t := by
  cases hOut : tryFinally (k a) cleanup t with
  | ok r u =>
    apply Triple.of_ok hOut
    set_option experimental.vcgen true in vcgen
    subst_vars
    apply Triple.ok_of
    set_option experimental.vcgen true in vcgen <;> simp_all
  | error e u =>
    apply Triple.of_error hOut
    set_option experimental.vcgen true in vcgen
    all_goals
      subst_vars
      apply Triple.error_of
      set_option experimental.vcgen true in vcgen <;> simp_all

private theorem throughError {α} {f : IO α} {a : IO.Error} (k : α → IO Bool) (cleanup : IO Unit)
    (h : f s = .error a t) : tryFinally (f >>= k) cleanup s = tryFinally (throw a : IO Bool) cleanup t := by
  cases hOut : tryFinally (throw a : IO Bool) cleanup t with
  | ok r u =>
    apply Triple.of_ok hOut
    set_option experimental.vcgen true in vcgen
  | error e u =>
    apply Triple.of_error hOut
    set_option experimental.vcgen true in vcgen
    all_goals
      subst_vars
      apply Triple.error_of
      set_option experimental.vcgen true in vcgen <;> simp_all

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
    (m : String) (result : Bool) (z : Token) :
    ∃ t, noted service run key m result z = .ok result t := by
  let f1 := Hydra.Web.Jobsets.RemoteService.noteBuild service run key (fun b =>
    Hydra.Web.Jobsets.BuildObservation.mk (Hydra.Web.Jobsets.BuildObservation.active b) (some (.error m)))
  let f2 := Hydra.Web.Jobsets.RemoteService.noteBuild service run key (fun b =>
    Hydra.Web.Jobsets.BuildObservation.mk false (Hydra.Web.Jobsets.BuildObservation.result b))
  cases h1 : f1 z with
  | mk _ s1 =>
    cases h2 : f2 s1 with
    | mk _ s2 =>
      refine ⟨s2, ?_⟩
      apply Triple.ok_of
      unfold noted
      set_option experimental.vcgen true in vcgen
      simp_all [f1, f2]

include direct decoded picked live held active in
/-- After an unconfirmed observation the acquired caller records the diagnostic
and finishes activity with false. There is no terminal or release step here. -/
public theorem pending (seen : r.observeBundleFrom e.originStore (selection run intent e) none y =
    ⟨.error (.unconfirmed m), z⟩) :
    Hydra.Web.Jobsets.RemoteService.buildShared service pool run intent key s =
      noted service run key m false z ∧
    ∃ t, Hydra.Web.Jobsets.RemoteService.buildShared service pool run intent key s = .ok false t := by
  unfold Hydra.Web.Jobsets.RemoteService.buildShared
  erw [EIO.bind_of_ok _ direct]
  dsimp only
  erw [EIO.bind_of_ok _ decoded]
  simp only [picked, ↓reduceIte]
  erw [EIO.bind_of_ok _ (lift live)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  erw [EIO.bind_of_ok _ held]
  dsimp only
  erw [EIO.bind_of_ok _ (eio_pure_eq lease x)]
  unfold Hydra.Web.Jobsets.RemoteService.withBuildActivity
  erw [EIO.bind_of_ok _ (lift active), through _ _ (lift seen)]
  obtain ⟨t, ht⟩ := noted_ok service run key m false z
  refine ⟨?_, t, ?_⟩
  all_goals
    dsimp only [JobsetDispatch.Failure.message]
    try rw [ht]
    apply Triple.ok_of
    set_option experimental.vcgen true in vcgen
    apply Triple.of_ok ht
    unfold noted
    set_option experimental.vcgen true in vcgen
    simp_all

include direct decoded picked live held active in
private theorem terminal (seen : r.observeBundleFrom e.originStore (selection run intent e) none y =
    ⟨.error (.failed m), z⟩) :
    Hydra.Web.Jobsets.RemoteService.buildShared service pool run intent key s = .ok true t ↔
      ∃ a, lease.complete .failed z = .ok true a ∧ noted service run key m true a = .ok true t := by
  unfold Hydra.Web.Jobsets.RemoteService.buildShared
  erw [EIO.bind_of_ok _ direct]
  dsimp only
  erw [EIO.bind_of_ok _ decoded]
  simp only [picked, ↓reduceIte]
  erw [EIO.bind_of_ok _ (lift live)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  erw [EIO.bind_of_ok _ held]
  dsimp only
  erw [EIO.bind_of_ok _ (eio_pure_eq lease x)]
  unfold Hydra.Web.Jobsets.RemoteService.withBuildActivity
  erw [EIO.bind_of_ok _ (lift active), through _ _ (lift seen)]
  dsimp only
  cases h : lease.complete .failed z with
  | error err a =>
    erw [throughError _ _ h]
    constructor
    · intro hOk; exact (tryFinally_throw hOk).elim
    · rintro ⟨_, hComp, _⟩; cases hComp
  | ok b a =>
    erw [through _ _ h]
    cases b
    · constructor
      · intro hOk
        exfalso
        apply Triple.of_ok hOk
        set_option experimental.vcgen true in vcgen
      · rintro ⟨_, hComp, _⟩; cases hComp
    · simp only [EST.Out.ok.injEq, true_and, exists_eq_left']
      simp only [ite_true]
      constructor
      · intro hOk
        apply Triple.of_ok hOk
        set_option experimental.vcgen true in vcgen
        subst_vars
        apply Triple.ok_of
        unfold noted
        set_option experimental.vcgen true in vcgen
        dsimp only [JobsetDispatch.Failure.message] at *
        simp_all
      · intro hOk
        apply Triple.of_ok hOk
        unfold noted
        set_option experimental.vcgen true in vcgen
        subst_vars
        apply Triple.ok_of
        set_option experimental.vcgen true in vcgen
        dsimp only [JobsetDispatch.Failure.message] at *
        simp_all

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
  refine ⟨worker, path, agrees, ?_⟩
  unfold Hydra.Web.Jobsets.RemoteService.buildShared at done
  erw [EIO.bind_of_ok _ direct] at done
  dsimp only at done
  erw [EIO.bind_of_ok _ decoded] at done
  simp only [picked, ↓reduceIte] at done
  erw [EIO.bind_of_ok _ (lift live)] at done
  simp only [Bool.false_eq_true, ↓reduceIte] at done
  erw [EIO.bind_of_ok _ held] at done
  dsimp only at done
  erw [EIO.bind_of_ok _ (eio_pure_eq lease x)] at done
  unfold Hydra.Web.Jobsets.RemoteService.withBuildActivity at done
  erw [EIO.bind_of_ok _ (lift active), through _ _ (lift seen)] at done
  dsimp only at done
  cases h : SharedResult.complete lease (sharedWork store intent e).origin intent.ordinal
      (selection run intent e) result z with
  | error err a =>
    erw [throughError _ _ h] at done
    exact (tryFinally_throw done).elim
  | ok b a =>
    erw [through _ _ h] at done
    cases b
    · exfalso
      apply Triple.of_ok done
      set_option experimental.vcgen true in vcgen
    · obtain ⟨matchesWork, calls⟩ := (SharedResult.complete_iff result).mp h
      exact ⟨matchesWork, a, calls⟩


private theorem acquired (held : pool.acquire key (sharedWork store intent e).encode w =
    .ok (.acquired lease) x) :
    lease.key = key ∧ lease.dispatch.descriptor = (sharedWork store intent e).encode ∧
      Hydra.Controller.SharedRealization.Lease.pool lease = pool := by
  unfold SharedRealization.Pool.acquire at held
  obtain ⟨_, _, _, next⟩ := eio_bind_ok held
  obtain ⟨_, _, _, grant⟩ := eio_bind_ok next
  split at grant
  · cases (eio_pure_ok grant).1
  · cases (eio_pure_ok grant).1
  · exact (eio_throw_ok grant).elim
  · exact (eio_throw_ok grant).elim
  · obtain ⟨_, _, _, launch⟩ := eio_bind_ok grant
    split at launch
    · obtain ⟨hEq, _⟩ := eio_pure_ok launch
      cases hEq
      exact ⟨rfl, rfl, rfl⟩
    · cases (eio_pure_ok launch).1
    · cases (eio_pure_ok launch).1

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
public def policy (workers : Array JobsetDispatch.Worker) (tools : Tools) (s t : Token) :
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
    (s t : Token) : Prop :=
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
    {p q : Token} (configured : c.workers = some workers)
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
    (Config.runtime_failed_iff c processes planner workers configured r p q started
      _ _ none y z m).mp seen
  obtain ⟨same, descriptor, authority⟩ := acquired held
  refine ⟨system, read, unsupported, message, ?_, ?_⟩
  · rw [terminal direct decoded picked live held active seen]
    simp only [Hydra.Controller.SharedRealization.completed, Acknowledged, authority, same]
  · rw [Request.propose_eq_some_iff]
    simp only [Request.admits, citation, policy, same, descriptor, WorkerObservation.proposal, and_true]
    exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩,
      fun h => ⟨h.1, h.2.1, h.2.2.1, rfl, read, h.2.2.2⟩⟩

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
  obtain ⟨same, descriptor, _⟩ := acquired held
  dsimp only
  constructor
  · simp [Request.propose, Request.admits, policy]
  · rw [Request.propose_eq_some_iff]
    exact ⟨⟨same, rfl, parent, descriptor, read, by simp⟩, rfl⟩

/-- With the same requirement observation, an inventory replacement admits no
additional refusal precisely when it preserves support for this demand. -/
public theorem noExtra_iff (request : Request Unit Demand Nat) (tools : Tools) (s t : Token)
    (original replacement : Array JobsetDispatch.Worker) :
    request.NoExtra (policy replacement tools s t) request (policy original tools s t) ↔
      ∀ system, Agent.requiredSystem tools.nix ⟨tools.nixStore, request.intent.origin⟩
          tools.storeDir request.intent.admission.job request.intent.admission.selection.output s =
            .ok system t →
        original.any (·.systems.contains system) = true →
        replacement.any (·.systems.contains system) = true := by
  rw [Request.noExtra_iff]
  constructor
  · intro restrict system read supported
    let d := request.intent
    let citation : RequestResolution.Attempt UInt64 (Demand × Journal.Attempt × String) Nat :=
      ⟨request.key, 0, 0, (d, d.parent, (Publication.describe d.origin d.ordinal d.admission).encode),
        0, none⟩
    cases h : replacement.any (·.systems.contains system) with
    | true => rfl
    | false =>
      have earlier := (restrict.2.2 citation rfl).2 system ⟨rfl, rfl, rfl, read, h⟩
      exact Bool.noConfusion (supported.symm.trans earlier.2.2.2.2)
  · intro keep
    refine ⟨rfl, rfl, fun a _ => ⟨fun _ _ h => False.elim h, ?_⟩⟩
    rintro system ⟨same, parent, descriptor, read, unsupported⟩
    refine ⟨same, parent, descriptor, read, ?_⟩
    cases h : original.any (·.systems.contains system) with
    | false => rfl
    | true =>
      rw [same] at read
      exact Bool.noConfusion ((keep system read h).symm.trans unsupported)

section Bound

variable {old c : Config} {bytes : ByteArray}
  {first next : Array JobsetDispatch.Worker}
  (original : SharedResult.binding old = .ok bytes)
  (reopened : SharedResult.binding c = .ok bytes)
  (before : old.workers = some first) (after : c.workers = some next)
  {processes : Option Iets.Processes} {planner : Option JobsetDispatch.Planner} {p q : Token}
  (started : c.runtime processes planner p = .ok r q) (origin : store = c.tools.store)

include original reopened before after in
/-- Every replacement that opens the same policy admits no additional
refusal for the same provider observation. -/
public theorem noExtra (request : Request Unit Demand Nat) (s t : Token) :
    request.NoExtra (policy next c.tools s t) request (policy first c.tools s t) := by
  apply (noExtra_iff ..).mpr
  intro system _ supported
  rw [← (SharedResult.same_support original reopened before after).2.2 system]
  exact supported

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
  obtain ⟨other, same, _, _, done, admissible⟩ :=
    classified (t := t) direct decoded picked live held active after started rfl seen request first atTime
  rw [read] at same
  cases same
  have parent : intent.origin.attempt = run.attempt := of_decide_eq_true (Bool.and_eq_true_iff.mp picked).1
  rw [admissible, parent, (SharedResult.same_support original reopened before after).2.2, unsupported]
  exact ⟨by simp, done⟩

end Bound

end Hydra.Web.Jobsets.SharedRefusal
