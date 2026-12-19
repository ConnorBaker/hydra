module

public import HydraSystemLaws.Web.Jobsets.SharedRefusal
import all HydraSystemLaws.Web.Jobsets.SharedRefusal
import all HydraWeb.Jobsets.Remote
import all HydraWeb.Jobsets.Publication
import all HydraWeb.Jobsets.SharedResult
import all HydraWebGatewayLaws.Jobsets.SharedResult
import all HydraAdmission.SharedRealization
import HydraFoundationProof.WP

/-! What the direct reserved publication gateway reports to recovery.
A confirmed replay accounts for the retained decision. Availability of
published paths at read time requires a separate receiving-store check. -/


namespace Hydra.Web.Jobsets.ReservedPublicationRecovery

open Hydra.Controller Hydra.Completion
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open SharedRefusal (selection noted)
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {service : RemoteService} {pub : Hydra.Web.Jobsets.ReservedPublication} {run : DurableReceipt}
  {intent : SelectedIntent} {key : Key} {r : Runtime} {e : WorkEvidence} {store : String}
  {lease : SharedResult.Lease} {s u v w x y z t : Token} {m : String}

variable (localRoute : Hydra.Web.Jobsets.Stores.worker (RemoteService.stores service) = none)
  (reserved : Hydra.Web.Jobsets.Stores.reservedPublication (RemoteService.stores service) = some pub)
  (direct : RemoteService.dispatcher service s = .ok (r, store) u)
  (decoded : WorkEvidence.decode intent u = .ok e v)
  (picked : selectedForShared run intent e = true)
  (live : IO.checkCanceled v = ⟨false, w⟩)

include localRoute reserved in
/-- Forward the exact completion bit, including an inconclusive observation. -/
public theorem forwards :
    RemoteService.build service run intent key =
      Hydra.Web.Jobsets.RemoteService.buildReservedPublication service pub run intent key := by
  simp only [RemoteService.build, localRoute, reserved, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte]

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
  unfold Hydra.Web.Jobsets.RemoteService.buildReservedPublication
  erw [EIO.bind_of_ok _ direct]
  dsimp only
  erw [EIO.bind_of_ok _ decoded]
  simp only [picked, ↓reduceIte]
  erw [EIO.bind_of_ok _ (SharedRefusal.lift live)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  erw [EIO.bind_of_ok _ held]
  rfl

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
  unfold Hydra.Web.Jobsets.RemoteService.buildReservedPublication
  erw [EIO.bind_of_ok _ direct]
  dsimp only
  erw [EIO.bind_of_ok _ decoded]
  simp only [picked, ↓reduceIte]
  erw [EIO.bind_of_ok _ (SharedRefusal.lift live)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  erw [EIO.bind_of_ok _ held]
  dsimp only
  erw [EIO.bind_of_ok _ (SharedRefusal.eio_pure_eq lease x)]
  unfold Hydra.Web.Jobsets.RemoteService.withBuildActivity
  erw [EIO.bind_of_ok _ (SharedRefusal.lift active), SharedRefusal.through _ _ (SharedRefusal.lift seen)]
  obtain ⟨t, ht⟩ := SharedRefusal.noted_ok service run key m false z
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

include localRoute reserved direct decoded picked live held active in
/-- The terminal reply for a refusal requires acknowledgement of the failure. -/
public theorem refused (seen : r.observeBundleFrom e.originStore (selection run intent e) none y =
    ⟨.error (.failed m), z⟩) :
    RemoteService.build service run intent key s = .ok true t ↔
      ∃ a, lease.complete .failed z = .ok true a ∧ noted service run key m true a = .ok true t := by
  rw [forwards localRoute reserved]
  unfold Hydra.Web.Jobsets.RemoteService.buildReservedPublication
  erw [EIO.bind_of_ok _ direct]
  dsimp only
  erw [EIO.bind_of_ok _ decoded]
  simp only [picked, ↓reduceIte]
  erw [EIO.bind_of_ok _ (SharedRefusal.lift live)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  erw [EIO.bind_of_ok _ held]
  dsimp only
  erw [EIO.bind_of_ok _ (SharedRefusal.eio_pure_eq lease x)]
  unfold Hydra.Web.Jobsets.RemoteService.withBuildActivity
  erw [EIO.bind_of_ok _ (SharedRefusal.lift active), SharedRefusal.through _ _ (SharedRefusal.lift seen)]
  dsimp only
  cases h : lease.complete .failed z with
  | error err a =>
    erw [SharedRefusal.throughError _ _ h]
    constructor
    · intro hOk; exact (SharedRefusal.tryFinally_throw hOk).elim
    · rintro ⟨_, hComp, _⟩; cases hComp
  | ok b a =>
    erw [SharedRefusal.through _ _ h]
    cases b
    · constructor
      · intro hOk
        exfalso
        apply Triple.of_ok hOk
        set_option experimental.vcgen true in vcgen
      · rintro ⟨_, hComp, _⟩; cases hComp
    · simp only [EST.Out.ok.injEq, true_and, exists_eq_left']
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

include localRoute reserved direct decoded picked live held active in
/-- A prepared reference alone does not settle the caller. After a successful
proposal the exact lease must acknowledge its decision. -/
public theorem prepared {result : ObservedRealization (selection run intent e)}
    {decision : Evidenced.Decision ByteArray} {a : Token}
    (seen : r.observeBundleFrom e.originStore (selection run intent e) none y = ⟨.ok result, z⟩)
    (proposal : ((Hydra.Web.Jobsets.ReservedPublication.destination pub).propose lease (e.originStore.getD store)
      intent.ordinal (selection run intent e) result).toBaseIO z = ⟨.ok (some decision), a⟩) :
    (∃ t, RemoteService.build service run intent key s = .ok true t) ↔
      ∃ t, lease.complete decision a = .ok true t := by
  rw [forwards localRoute reserved]
  unfold Hydra.Web.Jobsets.RemoteService.buildReservedPublication
  erw [EIO.bind_of_ok _ direct]
  dsimp only
  erw [EIO.bind_of_ok _ decoded]
  simp only [picked, ↓reduceIte]
  erw [EIO.bind_of_ok _ (SharedRefusal.lift live)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  erw [EIO.bind_of_ok _ held]
  dsimp only
  erw [EIO.bind_of_ok _ (SharedRefusal.eio_pure_eq lease x)]
  unfold Hydra.Web.Jobsets.RemoteService.withBuildActivity
  erw [EIO.bind_of_ok _ (SharedRefusal.lift active), SharedRefusal.through _ _ (SharedRefusal.lift seen)]
  dsimp only
  erw [SharedRefusal.through _ _ (SharedRefusal.lift proposal)]
  dsimp only
  cases h : lease.complete decision a with
  | error err b =>
    erw [SharedRefusal.throughError _ _ h]
    constructor
    · rintro ⟨_, done⟩; exact (SharedRefusal.tryFinally_throw done).elim
    · rintro ⟨_, done⟩; cases done
  | ok reply b =>
    erw [SharedRefusal.through _ _ h]
    cases reply
    · constructor
      · rintro ⟨_, done⟩
        exfalso
        apply Triple.of_ok done
        set_option experimental.vcgen true in vcgen
      · rintro ⟨_, done⟩; cases done
    · let f1 := Hydra.Web.Jobsets.RemoteService.noteBuild service run key (fun x =>
        { active := x.active, result := some (Except.ok result.result) })
      let f2 := Hydra.Web.Jobsets.RemoteService.noteBuild service run key (fun x =>
        { active := false, result := x.result })
      cases h1 : f1 b with
      | mk _ c1 =>
        cases h2 : f2 c1 with
        | mk _ c2 =>
          refine iff_of_true ⟨c2, ?_⟩ ⟨_, rfl⟩
          apply Triple.ok_of
          set_option experimental.vcgen true in vcgen
          simp_all [f1, f2]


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
  unfold Publication.Destination.recover
  rw [SharedResult.recovery_iff]
  constructor
  · rintro ⟨d, a, c, decision, changed, claimed, inspect, settled⟩
    obtain ⟨status, b, read, done⟩ := SharedRefusal.eio_bind_ok inspect
    refine ⟨d, a, b, c, decision, changed, claimed, ?_, settled⟩
    cases status with
    | unknown => cases (SharedRefusal.eio_pure_ok done).1
    | pending => exact .inl ⟨read, done⟩
    | terminal dec =>
      cases dec with
      | succeeded _ =>
        obtain ⟨hEq, rfl⟩ := SharedRefusal.eio_pure_ok done
        cases hEq
        exact .inr ⟨read, rfl, by simp⟩
      | failed =>
        obtain ⟨hEq, rfl⟩ := SharedRefusal.eio_pure_ok done
        cases hEq
        exact .inr ⟨read, rfl, by simp⟩
      | cancelled => cases (SharedRefusal.eio_pure_ok done).1
  · rintro ⟨d, a, b, c, decision, changed, claimed, h, settled⟩
    refine ⟨d, a, c, decision, changed, claimed, ?_, settled⟩
    rcases h with ⟨read, proposed⟩ | ⟨read, rfl, valid⟩
    · rw [EIO.bind_of_ok _ read]; exact proposed
    · rw [EIO.bind_of_ok _ read]
      cases decision with
      | succeeded reference => exact SharedRefusal.eio_pure_eq (some (Evidenced.Decision.succeeded reference)) b
      | failed => exact SharedRefusal.eio_pure_eq (some Evidenced.Decision.failed) b
      | cancelled => contradiction

include localRoute reserved direct decoded in
/-- A crossed parent attempt or absent selection stops before a grant read. -/
public theorem not_selected (rejected : selectedForShared run intent e = false) :
    RemoteService.build service run intent key s = .ok false v := by
  rw [forwards localRoute reserved]
  unfold Hydra.Web.Jobsets.RemoteService.buildReservedPublication
  erw [EIO.bind_of_ok _ direct]
  dsimp only
  erw [EIO.bind_of_ok _ decoded]
  simp only [rejected, Bool.false_eq_true, ↓reduceIte]
  exact SharedRefusal.eio_pure_eq false v


variable {old c : Config} {bytes target destination : ByteArray}

/-- Each accepted encoding decodes independently to the exact destination
and direct policy bytes. -/
public theorem read_binding (encoded : SharedResult.reservedBinding c destination = .ok bytes) :
    ∃ direct, SharedResult.binding c = .ok direct ∧
      SharedResult.ReservedPolicy.read bytes = some (1, destination, direct) := by
  unfold SharedResult.reservedBinding at encoded
  cases h : SharedResult.binding c with
  | error err => rw [h] at encoded; cases encoded
  | ok direct =>
    rw [h] at encoded
    refine ⟨_, rfl, ?_⟩
    dsimp only [Bind.bind, Except.bind] at encoded
    split at encoded <;> try cases encoded
    split at encoded <;> try cases encoded
    split at encoded <;> cases encoded
    assumption

variable (original : SharedResult.reservedBinding old target = .ok bytes)
  (reopened : SharedResult.reservedBinding c destination = .ok bytes)
  {first next : Array JobsetDispatch.Worker}
  (before : old.workers = some first) (after : c.workers = some next)

include original reopened in
/-- The destination check cannot be traded for a change of direct policy. -/
public theorem same_binding :
    target = destination ∧ ∃ direct,
      SharedResult.binding old = .ok direct ∧ SharedResult.binding c = .ok direct := by
  obtain ⟨a, initial, once⟩ := read_binding original
  obtain ⟨b, now, twice⟩ := read_binding reopened
  rw [once] at twice
  cases twice
  exact ⟨rfl, _, initial, now⟩

open Hydra.RequestResolution SharedRefusal

include original reopened before after in
/-- Replacements preserving this binding admit no extra refusal for the
same requirement observation. Names, placement and slots may change. -/
public theorem noExtra (request : Request Unit SharedRefusal.Demand Nat) (s t : Token) :
    request.NoExtra (policy next c.tools s t) request (policy first c.tools s t) := by
  obtain ⟨_, _, initial, now⟩ := same_binding original reopened
  exact SharedRefusal.noExtra initial now before after request s t

open Hydra.Evaluator

include localRoute reserved direct decoded picked live held active original before after in
/-- A definitive fresh refusal cites a requirement observed at the selected
origin and absent from the original declared support. Admissibility still
requires the retained generation and demand. The acknowledgement uses the
same lease and authority as acquisition. -/
public theorem retained_refusal {processes : Option Iets.Processes}
    {planner : Option JobsetDispatch.Planner} {p q : Token}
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
