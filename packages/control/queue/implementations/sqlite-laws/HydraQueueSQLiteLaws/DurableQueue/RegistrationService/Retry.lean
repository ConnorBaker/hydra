module

public import HydraQueueSQLiteLaws.DurableQueue.RegistrationService
import all HydraQueueSQLiteLaws.DurableQueue.RegistrationService
import all HydraAdmission.AdmissionLoop
import all HydraAdmission.LiveAdmission
import all HydraAdmission.PreparedGrant
import all HydraAdmission.ReservationGrantTrace
import all HydraPlanning.Planning
import all HydraPlanning.PhaseAdvice
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Capacity
import all HydraCompletionApi.Reservation
import all HydraCompletionApi.ReservedGrant
import HydraFoundationProof.WP
import Std.Data.HashSet.Lemmas
public import HydraAdmissionLaws.AdmissionLoop
public import HydraAdmissionLaws.LiveAdmission
public import HydraAdmissionLaws.PreparedGrant

namespace Hydra.Controller.DurableQueue.RegistrationService.Retry

open Hydra.Scheduler Visits Hydra.Completion
open AdmissionLoop
open Hydra.WP Std.WP

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String
local notation "Journal" => GrantProposalJournal.Journal UInt64 UInt64 String
variable {D R : Type}
local notation "Offers" => Planning.Offers UInt64 UInt64 String

private theorem recorded {α : Type} {x : IO α} {a : α} {s t : World}
    (ok : x s = .ok a t) : x.toBaseIO s = ⟨.ok a, t⟩ :=
  EIO.toBaseIO_eq_ok.mpr ok

/-- One eligible placement in the local planning snapshot, bound to the
original first proposal. Capacity at contact is a separate condition. -/
public structure Ready (o : Offers) (c : Call) where
  /-- The class of the fetched registration. -/
  kind : Snapshot.Kind
  /-- The unique offered placement and its charges. -/
  alt : Snapshot.Alternative
  /-- The snapshot accepts the empty plan. -/
  checked : o.snapshot.validate ⟨o.snapshot.id, #[]⟩ = .ok ()
  /-- Only this registration and alternative reach planning. -/
  one : o.snapshot.requests = #[⟨Planning.requestId c.key, kind, #[alt]⟩]
  /-- The reported remaining capacity fits the alternative. -/
  room : Room o.snapshot #[alt] (fun _ => 0)
  /-- The captured binding recovers the full original proposal. -/
  bound : o.callFor (Planning.requestId c.key) alt.id = some ⟨c, rfl⟩

variable {o : Offers} {c : Call}

local notation "Refine" => Planning.OfferedRefinement UInt64 UInt64 String
local notation "localPlan" => (fun s : Snapshot => pure s.plan : Snapshot → IO (Except String Snapshot.Plan))

private theorem invoke_prefix (h : Ready o c) (finish : Refine) (s : World) :
    ∃ p, o.snapshot.plan = .ok p ∧ o.snapshot.validate p = .ok () ∧
      p.selected = #[⟨Planning.requestId c.key, h.kind, h.alt⟩] ∧
      Planning.invoke o localPlan (some finish) s =
        (ExceptT.lift (finish o p) >>= fun adv => pure adv.result :
          ExceptT (Planning.Error String) IO _).run s := by
  let target : Snapshot.Request := ⟨Planning.requestId c.key, h.kind, #[h.alt]⟩
  obtain ⟨p, first, a, ha, hit⟩ := Visits.selected
    (⟨h.checked, [], [], by simp [h.one, target], by simp, by simp⟩ :
      Listed o.snapshot target (fun _ => 0)) h.room
  simp [target] at ha; subst a
  have ok := o.snapshot.plan_valid p first
  obtain ⟨_, unique, valid⟩ := o.snapshot.validate_selections p ok
  have sel : p.selected = #[⟨Planning.requestId c.key, h.kind, h.alt⟩] := by
    rw [← Array.toList_inj]
    simp only [h.one, List.mem_singleton, exists_eq_left] at valid
    have mem := Array.mem_toList_iff.mpr hit
    rcases hxs : p.selected.toList with _ | ⟨x, xs⟩
    · simp [hxs] at mem
    · have same := valid x (by simp [hxs])
      rcases xs with _ | ⟨y, ys⟩
      · simpa [hxs, target] using (List.mem_singleton.mp (hxs ▸ mem)).symm
      · have other := valid y (by simp [hxs])
        simp [← same.1, ← other.1, hxs] at unique
  refine ⟨p, first, ok, sel, ?_⟩
  unfold Planning.invoke
  rw [ExceptT.run_bind, EIO.bind_of_ok _ (ExceptT.lift_ok_iff.mpr (EIO.pure_eq o.snapshot.plan s))]
  dsimp only [ExceptT.bindCont]; rw [first, ExceptT.run_bind]
  erw [EIO.bind_of_ok _ (EIO.pure_eq (Except.ok p) s)]
  dsimp only [ExceptT.bindCont]; rw [ok]; rfl

variable {j : Journal} {a : ReservedStore UInt64 UInt64 String D R}
  {planning : IO (PlanningPass UInt64 UInt64 String)} {auth : Authorize UInt64 UInt64 String}

/-- Calls through the first batch. Supply the database and offer capture
observations separately, including all cooperative cancellation checks. -/
public structure Turn (j : Journal) (planning : IO (PlanningPass UInt64 UInt64 String))
    (pass : PlanningPass UInt64 UInt64 String) (s f : World) : Prop where
  /-- The pass opens with an empty pending read and reaches its first batch without cancellation. -/
  entered : ∃ b c d e,
    IO.checkCanceled s = ⟨false, b⟩ ∧ j.pending b = .ok #[] c ∧
    IO.checkCanceled c = ⟨false, d⟩ ∧ planning d = .ok pass e ∧ IO.checkCanceled e = ⟨false, f⟩
  /-- One initial placement permits up to two planning batches. -/
  batches : pass.batches = 2

variable {pass : PlanningPass UInt64 UInt64 String} {s f t : World}

private theorem failed (start : Turn j planning pass s f) {err : IO.Error}
    (broken : pass.candidates 0 (fun _ => false) #[] f = .error err t) :
    reconcilePass j a planning auth s = ⟨#[.candidateReadFailed err], t⟩ := by
  obtain ⟨b, c, d, e, enter, empty, ready, plan, step⟩ := start.entered
  have miss : (pass.candidates 0 (fun _ => false) #[]).toBaseIO f =
      ⟨.error err, t⟩ := EIO.toBaseIO_eq_error.mpr broken
  simp only [reconcilePass, BaseIO.bind_eq, enter, Bool.false_eq_true, ↓reduceIte,
    recorded empty, BaseIO.pure_eq, Array.foldl_empty, recoverPending, ← Array.forIn_toList,
    List.forIn_nil, Array.toList_empty, ready, recorded plan, start.batches,
    Std.Legacy.Range.forIn_eq_forIn_range', show ([:2] : Std.Legacy.Range).size = 2 from rfl,
    List.range'_succ, List.forIn_cons, step, Std.HashSet.contains_empty,
    Bool.or_false, miss]
  rfl

private theorem sent (start : Turn j planning pass s f) {g u : World}
    (offered : pass.candidates 0 (fun _ => false) #[] f = .ok #[c] t)
    (go : IO.checkCanceled t = ⟨false, g⟩)
    (allow : ∀ action, auth c action g = .ok (some (action u).val) (action u).state) :
    let attempt := PreparedGrant.run j a c u
    reconcilePass j a planning auth s = ⟨#[.submission c attempt.val], attempt.state⟩ := by
  obtain ⟨b, _, d, e, enter, empty, ready, plan, step⟩ := start.entered
  have send := allow (PreparedGrant.run j a c)
  have emptyIns (key : UInt64 × UInt64) : (∅ : Std.HashSet (UInt64 × UInt64)).containsThenInsert key =
      (false, (∅ : Std.HashSet (UInt64 × UInt64)).insert key) :=
    Prod.ext (Std.HashSet.containsThenInsert_fst.trans Std.HashSet.contains_empty)
      Std.HashSet.containsThenInsert_snd
  simp only [reconcilePass, BaseIO.bind_eq, enter, Bool.false_eq_true, ↓reduceIte,
    recorded empty, BaseIO.pure_eq, Array.foldl_empty, recoverPending, ← Array.forIn_toList,
    List.forIn_nil, Array.toList_empty, ready, recorded plan, start.batches,
    Std.Legacy.Range.forIn_eq_forIn_range', show ([:2] : Std.Legacy.Range).size = 2 from rfl,
    List.range'_succ, List.forIn_cons, step, Std.HashSet.contains_empty, Bool.or_false,
    recorded offered, go, emptyIns, Array.contains_empty, AdmissionLoop.submit, recorded send]
  rfl

/-- A single fresh page and captured offers on the indicated pass. The
adapter must project its first planning batch to the real planner and
the local completion callback, with no other changes to either result. -/
public structure Visit (c : Call) (j : Journal) (planning : IO (PlanningPass UInt64 UInt64 String))
    (s : World) where
  /-- The planning pass opened for this visit. -/
  pass : PlanningPass UInt64 UInt64 String
  /-- World at the initial candidate call. -/
  first : World
  /-- Journal and planning observations before the first batch. -/
  entered : Turn j planning pass s first
  /-- Cursor, source bounds and rows used for this turn. -/
  page : RegistrationPage
  /-- The registered work item. -/
  row : LiveAdmission.Work UInt64 UInt64 String
  /-- This page contains just the watched row. -/
  fetched : page.work = #[row]
  /-- The registration reader for this turn. -/
  source : RegistrationSource
  /-- A successful bounded read supplies the page contents. -/
  read : ∃ after cut u v, source.readPage after cut u = .ok page.work v
  /-- The placement registered on this row. -/
  placement : LiveAdmission.Placement UInt64 UInt64 String
  /-- There is one placement before applying the route and eligibility checks. -/
  sole : row.placements = #[placement]
  /-- The original placement determines the full first proposal. -/
  same : placement.firstCall row.key = c
  /-- Captured planning observation with its grant bindings. -/
  offers : Offers
  /-- The eligible placement fits the observed budget. -/
  ready : Ready offers c
  /-- Offer capture preserves class, placement identifier and worker name. -/
  original : ready.kind = row.kind ∧ ready.alt.id = placement.id ∧ ready.alt.machine = placement.worker
  /-- Local completion callback supplied to the planner. -/
  finish : Refine
  /-- World after observing routes, capacity and captured offers. -/
  before : World
  /-- The first batch forwards the captured planning result or its service error. -/
  captured : ∀ reply t, Planning.candidates offers localPlan none (some finish) before = ⟨reply, t⟩ →
    match reply with
    | .ok calls => pass.candidates 0 (fun _ => false) #[] first = .ok calls t
    | .error (.plannerIO err) => pass.candidates 0 (fun _ => false) #[] first = .error err t
    | _ => True
  /-- World after reading the page reference in the completion callback. -/
  marker : World
  /-- Clear the reference after considering the page. -/
  reset : IO Unit
  /-- The callback uses this page, clears it on success and leaves the local plan unchanged. -/
  callback : ∀ p, finish offers p before =
    (do advancePage page offers.snapshot false none
        reset
        pure .disabled : IO (PhaseAdvice.Advice offers.snapshot p)) marker

namespace Visit

variable (v : Visit c j planning s)

/-- The exact cursor write for this registration. -/
public def compare : IO Bool :=
  v.page.cursor.advance (Lean.toJson (v.page.position.advance c.key.request)).compress

private theorem callback_eq (p : Snapshot.Plan) :
    v.finish v.offers p v.before = (do
      discard v.compare
      v.reset
      pure .disabled : IO (PhaseAdvice.Advice v.offers.snapshot p)) v.marker := by
  rw [v.callback, local_eq]
  have key : v.row.key = c.key := congrArg (fun x : Call => x.key) v.same
  simp [v.fetched, last, key, compare]

private theorem interrupted {err : IO.Error} (down : v.compare v.marker = .error err t) :
    reconcilePass j a planning auth s = ⟨#[.candidateReadFailed err], t⟩ := by
  refine failed v.entered (v.captured (.error (.plannerIO err)) t ?_)
  obtain ⟨p, _, _, _, hinv⟩ := invoke_prefix v.ready v.finish v.before
  have reply : Planning.invoke v.offers localPlan (some v.finish) v.before = .error err t := by
    rw [hinv, ExceptT.run_bind]
    refine EIO.bind_of_error _ ?_
    change (Except.ok <$> v.finish v.offers p) v.before = .error err t
    rw [map_eq_pure_bind]
    refine EIO.bind_of_error _ ?_
    rw [v.callback_eq]
    refine EIO.bind_of_error _ ?_
    rw [Functor.discard, LawfulFunctor.map_const]
    exact EIO.map_of_error _ down
  simp only [Planning.candidates, BaseIO.bind_eq, BaseIO.pure_eq, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, EIO.toBaseIO_eq_error.mpr reply]
  rfl

private theorem dispatch {m g u : World} (won : v.compare v.marker = .ok true m)
    (reset : v.reset m = .ok () t)
    (go : IO.checkCanceled t = ⟨false, g⟩)
    (allow : ∀ action, auth c action g = .ok (some (action u).val) (action u).state) :
    let attempt := PreparedGrant.run j a c u
    reconcilePass j a planning auth s = ⟨#[.submission c attempt.val], attempt.state⟩ := by
  refine sent v.entered (v.captured (.ok #[c]) t ?_) go allow
  obtain ⟨p, _, ok, selected, hinv⟩ := invoke_prefix v.ready v.finish v.before
  have reply : Planning.invoke v.offers localPlan (some v.finish) v.before = .ok (.ok (p, none)) t := by
    rw [hinv, ExceptT.run_bind]
    have hd : v.finish v.offers p v.before = .ok .disabled t := by
      rw [v.callback_eq, EIO.bind_of_ok _ (EIO.discard_ok_iff.mpr ⟨true, won⟩), EIO.bind_of_ok _ reset]
      exact EIO.pure_eq _ t
    erw [EIO.bind_of_ok _ (ExceptT.lift_ok_iff.mpr hd)]
    dsimp only [ExceptT.bindCont, PhaseAdvice.Advice.result]
    split <;> exact EIO.pure_eq _ t
  simp only [Planning.candidates, BaseIO.bind_eq, BaseIO.pure_eq, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, EIO.toBaseIO_eq_ok.mpr reply]
  simp only [Except.mapError, Except.bind, Bind.bind, id, ok, selected]
  simp [Array.mapM_eq_mapM_toList, List.mapM_cons, v.ready.bound, Except.map]

end Visit

/-- Model a fresh one-slot admission with one allocation per generation.
Authorization and eligibility are checked by the enclosing protected port. -/
public abbrev Pool := ReservedGrant.State Key Unit UInt64 UInt64 Unit String

/-- One unit of total pool capacity. -/
public abbrev one (_ : Unit) (_ : Unit) : Nat := 1
/-- Every dispatched generation costs one unit. -/
public abbrev charge (_ : Unit) (_ : Key) (_ : Unit) : Nat := 1
/-- The caller already holds independent policy authorization. -/
public abbrev accept (_ : Reservation.State Key Unit)
    (_ : Reservation.Proposal Key (Key × UInt64 × Unit)) := True

@[expose] public def proposal (c : Call) :
    GrantRecovery.Request UInt64 (ReservedGrant.Placement Key Unit String) :=
  ⟨c.request.claimant, c.request.expected, ⟨(), [c.key], c.request.descriptor⟩⟩

/-- Reference result at the actual protected comparison. -/
@[expose] public def answer (pool : Pool) (c : Call) : ReservedGrant.Result :=
  (pool.reserveGrant one charge accept accept c.key c.operation (proposal c)).1

/-- The live admission wrapper reserves the generation before the
protected grant. The store may recheck the caller at that boundary. -/
public def reserving (a : ReservedStore UInt64 UInt64 String D R) :
    ReservedStore UInt64 UInt64 String D R :=
  {a with grant := fun key op request => do
    a.reserve key
    a.grant key op request}

local notation "Events" => Array (AdmissionLoop.Observation UInt64 UInt64 String)

/-- Project two admission turns across a reported outage. The intervening
service handles the diagnostic, waits and reopens the same history. An
unreturned service or a cancellation provides no retry guarantee. -/
public def retry (first : BaseIO Events) (resume : IO.Error → IO Unit)
    (next : BaseIO Events) : BaseIO (Except IO.Error Events) := do
  let log ← first
  let some err := log.findSome? AdmissionLoop.Observation.unavailable | return .ok log
  match ← (resume err).toBaseIO with
  | .error cause => return .error cause
  | .ok () => return .ok (← next)

/-- Two serviced turns in one protected history. A failing cursor write
interrupts the first before preparation. A fresh visit of the same call
with a winning comparison and available capacity settles assignment zero.
The retry driver and repository adapters must supply the intervening wake,
faithful projections and authority responses. -/
public theorem after_failure
    {j₀ : Journal} {a₀ : ReservedStore UInt64 UInt64 String D R}
    {plan₀ : IO (PlanningPass UInt64 UInt64 String)} {auth₀ : Authorize UInt64 UInt64 String}
    {s₀ t₀ m g u v w x y : World} {err : IO.Error}
    (prior : Visit c j₀ plan₀ s₀) (down : prior.compare prior.marker = .error err t₀)
    (resume : IO.Error → IO Unit) (wake : resume err t₀ = .ok () s)
    (later : Visit c j planning s) (won : later.compare later.marker = .ok true m)
    (reset : later.reset m = .ok () t) (go : IO.checkCanceled t = ⟨false, g⟩)
    (allow : ∀ action, auth c action g = .ok (some (action u).val) (action u).state)
    (prepared : j.prepare c u = .ok .pending v) (reserve : a.reserve c.key v = .ok () w)
    (pool : Pool) (free : pool.reservation.held = ∅)
    (fresh : pool.completion.records (c.key, c.operation) = none)
    (reserved : pool.completion.authority c.key = .pending none)
    (compare : a.grant c.key c.operation c.request w = .ok (answer pool c) x)
    (write : j.settle c (answer pool c) x = .ok .settled y) :
    reconcilePass j₀ (reserving a₀) plan₀ auth₀ s₀ = ⟨#[.candidateReadFailed err], t₀⟩ ∧
    ∃ trace : ReservationGrantTrace.Run c,
      trace.result = .ok (.grant (.recorded (.granted 0))) ∧
      retry (reconcilePass j₀ (reserving a₀) plan₀ auth₀) resume
        (reconcilePass j (reserving a) planning auth) s₀ =
        ⟨.ok #[.submission c (.submitted trace (some (.ok .settled)))], y⟩ := by
  have failedPass := prior.interrupted (a := reserving a₀) (auth := auth₀) down
  refine ⟨failedPass, ?_⟩
  have first : c.request.expected = none := by rw [← later.same]; rfl
  have good : answer pool c = .grant (.recorded (.granted 0)) := by
    unfold answer
    refine (pool.fresh_grant_iff one charge accept accept c.key c.operation (proposal c) 0 fresh).mpr
      ⟨by simp [Reservation.State.admissible, ReservedGrant.State.reservationProposal, proposal,
            free, Capacity.withinCapacity, Capacity.load, one, charge, accept],
       by simp [Authorized.State.assign, proposal, reserved, first]⟩
  rw [good] at compare write
  have reply : (reserving a).grant c.key c.operation c.request v =
      .ok (.grant (.recorded (.granted 0))) x := by
    simp only [reserving, EIO.bind_of_ok _ reserve, compare]
  let attempt := ReservationGrantTrace.run (reserving a) c v
  have hr : attempt.val.result = .ok (.grant (.recorded (.granted 0))) := by
    simp [attempt, ReservationGrantTrace.run, ReservationGrantTrace.submit, BaseIO.bind_eq,
      ReservationGrantTrace.Run.result, ReservationGrantTrace.data, recorded reply, BaseIO.pure_eq]
  have hs : attempt.state = x := by
    simp [attempt, ReservationGrantTrace.run, ReservationGrantTrace.submit, BaseIO.bind_eq,
      recorded reply, BaseIO.pure_eq]
  have recordedNow : PreparedGrant.run j (reserving a) c u =
      ⟨.submitted attempt.val (some (.ok .settled)), y⟩ := by
    unfold attempt at hr hs
    simp only [PreparedGrant.run, BaseIO.bind_eq, recorded prepared, hr, hs, recorded write, BaseIO.pure_eq]
    rfl
  have again := later.dispatch (a := reserving a) won reset go allow
  have bad : (#[AdmissionLoop.Observation.candidateReadFailed (OperationId := UInt64)
      (Claimant := UInt64) (Descriptor := String) err]).findSome? AdmissionLoop.Observation.unavailable =
      some err := by simp [AdmissionLoop.Observation.unavailable]
  exact ⟨attempt.val, hr, by
    simp only [retry, BaseIO.bind_eq, failedPass, bad, recorded wake, again, recordedNow,
      BaseIO.pure_eq]⟩

end Hydra.Controller.DurableQueue.RegistrationService.Retry
