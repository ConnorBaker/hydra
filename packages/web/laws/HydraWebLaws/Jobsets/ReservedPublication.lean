import Batteries.Tactic.OpenPrivate
import HydraWebLaws.Jobsets.SharedRefusal

/-! What the direct reserved publication gateway reports to recovery.
A confirmed replay accounts for the retained decision. Availability of
published paths at read time requires a separate receiving-store check. -/

namespace Hydra.Web.Jobsets.ReservedPublicationRecovery

open Hydra.Controller Hydra.Completion
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open SharedRefusal (selection noted)
open private SharedRefusal.lift SharedRefusal.through SharedRefusal.throughError
  from HydraWebLaws.Jobsets.SharedRefusal
open private RemoteService RemoteService.build RemoteService.stores RemoteService.dispatcher
  RemoteService.buildReservedPublication RemoteService.withBuildActivity RemoteService.noteBuild
  Stores.worker Stores.reservedPublication ReservedPublication ReservedPublication.pool
  ReservedPublication.destination BuildObservation.mk sharedWork from HydraWeb.Jobsets.Remote

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {service : RemoteService} {pub : ReservedPublication} {run : DurableReceipt}
  {intent : SelectedIntent} {key : Key} {r : Runtime} {e : WorkEvidence} {store : String}
  {lease : SharedResult.Lease} {s u v w x y z t : Token} {m : String}

variable (localRoute : Stores.worker (RemoteService.stores service) = none)
  (reserved : Stores.reservedPublication (RemoteService.stores service) = some pub)
  (direct : RemoteService.dispatcher service s = .ok (r, store) u)
  (decoded : WorkEvidence.decode intent u = .ok e v)
  (live : IO.checkCanceled v = ⟨false, w⟩)

include localRoute reserved in
/-- Forward the exact completion bit, including an inconclusive observation. -/
theorem forwards :
    RemoteService.build service run intent key =
      RemoteService.buildReservedPublication service pub run intent key := by
  simp only [RemoteService.build, localRoute, reserved, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte]

include localRoute reserved direct decoded live in
/-- Previously accounted work goes only to exact recovery. Missing evidence
returns its negative reply to the caller without another realization. -/
theorem revisit
    (held : (ReservedPublication.pool pub).acquire key (sharedWork store intent e).encode w =
      .ok .alreadyAccounted x) :
    RemoteService.build service run intent key s =
      (ReservedPublication.destination pub).recover (ReservedPublication.pool pub) key
        (sharedWork store intent e) x := by
  rw [forwards localRoute reserved]
  unfold RemoteService.buildReservedPublication
  erw [Hydra.EST.bind_of_ok _ direct]
  dsimp only
  erw [Hydra.EST.bind_of_ok _ decoded]
  erw [Hydra.EST.bind_of_ok _ (SharedRefusal.lift live)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  erw [Hydra.EST.bind_of_ok _ held]
  rfl

variable (held : (ReservedPublication.pool pub).acquire key (sharedWork store intent e).encode w =
    .ok (.acquired lease) x)
  (active : RemoteService.noteBuild service run key (fun _ => BuildObservation.mk true none) x = ⟨(), y⟩)

include localRoute reserved direct decoded live held active in
/-- After an unconfirmed observation the acquired caller records the diagnostic
and finishes activity with false. There is no terminal or release step here. -/
theorem pending (seen : r.observeBundleFrom e.originStore (selection run intent e) none y =
    ⟨.error (.unconfirmed m), z⟩) :
    RemoteService.build service run intent key s = noted service run key m false z ∧
    ∃ t, RemoteService.build service run intent key s = .ok false t := by
  rw [forwards localRoute reserved]
  unfold RemoteService.buildReservedPublication
  erw [Hydra.EST.bind_of_ok _ direct]
  dsimp only
  erw [Hydra.EST.bind_of_ok _ decoded]
  erw [Hydra.EST.bind_of_ok _ (SharedRefusal.lift live)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  erw [Hydra.EST.bind_of_ok _ held]
  dsimp only
  erw [Hydra.EST.bind_of_ok _ (show (pure lease : IO _) x = .ok lease x from rfl)]
  unfold RemoteService.withBuildActivity
  erw [Hydra.EST.bind_of_ok _ (SharedRefusal.lift active), SharedRefusal.through _ _ (SharedRefusal.lift seen)]
  exact ⟨rfl, _, rfl⟩

include localRoute reserved direct decoded live held active in
/-- The terminal reply for a refusal requires acknowledgement of the failure. -/
theorem refused (seen : r.observeBundleFrom e.originStore (selection run intent e) none y =
    ⟨.error (.failed m), z⟩) :
    RemoteService.build service run intent key s = .ok true t ↔
      ∃ a, lease.complete .failed z = .ok true a ∧ noted service run key m true a = .ok true t := by
  rw [forwards localRoute reserved]
  unfold RemoteService.buildReservedPublication
  erw [Hydra.EST.bind_of_ok _ direct]
  dsimp only
  erw [Hydra.EST.bind_of_ok _ decoded]
  erw [Hydra.EST.bind_of_ok _ (SharedRefusal.lift live)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  erw [Hydra.EST.bind_of_ok _ held]
  dsimp only
  erw [Hydra.EST.bind_of_ok _ (show (pure lease : IO _) x = .ok lease x from rfl)]
  unfold RemoteService.withBuildActivity
  erw [Hydra.EST.bind_of_ok _ (SharedRefusal.lift active), SharedRefusal.through _ _ (SharedRefusal.lift seen)]
  dsimp only
  cases h : lease.complete .failed z with
  | error err a =>
    erw [SharedRefusal.throughError _ _ h]
    simp
    exact fun h => by cases h
  | ok b a =>
    erw [SharedRefusal.through _ _ h]
    cases b <;> simp
    · exact fun h => by cases h
    · rfl

include localRoute reserved direct decoded live held active in
/-- A prepared reference alone does not settle the caller. After a successful
proposal the exact lease must acknowledge its decision. -/
theorem prepared {result : ObservedRealization (selection run intent e)}
    {decision : Evidenced.Decision ByteArray} {a : Token}
    (seen : r.observeBundleFrom e.originStore (selection run intent e) none y = ⟨.ok result, z⟩)
    (proposal : ((ReservedPublication.destination pub).propose lease (e.originStore.getD store)
      intent.ordinal (selection run intent e) result).toBaseIO z = ⟨.ok (some decision), a⟩) :
    (∃ t, RemoteService.build service run intent key s = .ok true t) ↔
      ∃ t, lease.complete decision a = .ok true t := by
  rw [forwards localRoute reserved]
  unfold RemoteService.buildReservedPublication
  erw [Hydra.EST.bind_of_ok _ direct]
  dsimp only
  erw [Hydra.EST.bind_of_ok _ decoded]
  erw [Hydra.EST.bind_of_ok _ (SharedRefusal.lift live)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  erw [Hydra.EST.bind_of_ok _ held]
  dsimp only
  erw [Hydra.EST.bind_of_ok _ (show (pure lease : IO _) x = .ok lease x from rfl)]
  unfold RemoteService.withBuildActivity
  erw [Hydra.EST.bind_of_ok _ (SharedRefusal.lift active), SharedRefusal.through _ _ (SharedRefusal.lift seen)]
  dsimp only
  erw [SharedRefusal.through _ _ (SharedRefusal.lift proposal)]
  dsimp only
  cases h : lease.complete decision a with
  | error err b =>
    erw [SharedRefusal.throughError _ _ h]
    constructor <;> rintro ⟨_, done⟩ <;> cases done
  | ok reply b =>
    erw [SharedRefusal.through _ _ h]
    cases reply
    · constructor <;> rintro ⟨_, done⟩ <;> cases done
    · exact iff_of_true ⟨_, rfl⟩ ⟨_, rfl⟩

open private SharedResult.recovery_iff from HydraWebLaws.Jobsets.SharedResult
open private Publication.Destination.retention from HydraWeb.Jobsets.Publication

include localRoute reserved direct decoded live in
/-- A positive revisit requires the original claim and an acknowledged decision
with a release reply. Pending work needs a recovered proposal without production.
A terminal read reuses the original determination under writer continuity. -/
theorem confirmed
    (held : (ReservedPublication.pool pub).acquire key (sharedWork store intent e).encode w =
      .ok .alreadyAccounted x) :
    RemoteService.build service run intent key s = .ok true t ↔
      let pool := ReservedPublication.pool pub
      let dest := ReservedPublication.destination pub
      let work := sharedWork store intent e
      ∃ dispatch a b c decision changed,
        SharedResult.Claimed pool key work dispatch x a ∧
        ((pool.read key a = .ok .pending b ∧
          PublicationDispatch.propose (Publication.Destination.retention dest) key dispatch work
            (pure none) b = .ok (some decision) c) ∨
         (pool.read key a = .ok (.terminal decision) b ∧ b = c ∧ decision ≠ .cancelled)) ∧
        SharedResult.Settled pool key dispatch decision changed c t := by
  rw [revisit localRoute reserved direct decoded live held]
  unfold Publication.Destination.recover
  rw [SharedResult.recovery_iff]
  constructor
  · rintro ⟨d, a, c, decision, changed, claimed, inspect, settled⟩
    obtain ⟨status, b, read, done⟩ := Hydra.EST.bind_ok.mp inspect
    refine ⟨d, a, b, c, decision, changed, claimed, ?_, settled⟩
    rcases status with _ | _ | ⟨(_|_|_)⟩ <;> try cases done
    all_goals first | exact .inl ⟨read, done⟩ | exact .inr ⟨read, rfl, by simp⟩
  · rintro ⟨d, a, b, c, decision, changed, claimed, h, settled⟩
    refine ⟨d, a, c, decision, changed, claimed, Hydra.EST.bind_ok.mpr ?_, settled⟩
    rcases h with ⟨read, proposed⟩ | ⟨read, rfl, valid⟩
    · exact ⟨_, b, read, proposed⟩
    · refine ⟨_, b, read, ?_⟩
      cases decision <;> first | rfl | contradiction

end Hydra.Web.Jobsets.ReservedPublicationRecovery
