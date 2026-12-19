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
local notation "World" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true

private theorem bind_apply (x : BaseIO α) (f : α → BaseIO β) (s : ST.Internal.Void IO.RealWorld) :
    (x >>= f) s = f (x s).val (x s).state := by
  cases hx : x s with
  | mk a t =>
    cases hf : f a t with
    | mk b u =>
      apply Triple.BaseIO_of
      vcgen <;> grind

private theorem pure_apply (x : α) (s : ST.Internal.Void IO.RealWorld) :
    (pure x : BaseIO α) s = ⟨x, s⟩ := by
  apply Triple.BaseIO_of
  vcgen

private theorem eio_pure_apply {ε α : Type} (x : α) (s : World) :
    (pure x : EIO ε α) s = .ok x s := by
  apply Triple.ok_of
  vcgen

private theorem eio_bind_apply {ε α β : Type} (x : EIO ε α) (f : α → EIO ε β) (s : World) :
    (x >>= f) s = match x s with
      | .ok a u => f a u
      | .error e u => .error e u := by
  cases hx : x s with
  | ok a u => exact EIO.bind_of_ok _ hx
  | error e u => exact EIO.bind_of_error _ hx

end

private theorem recorded {α : Type} {x : IO α} {a : α} {s t : World}
    (ok : x s = .ok a t) : x.toBaseIO s = ⟨.ok a, t⟩ :=
  EIO.toBaseIO_eq_ok.mpr ok

private theorem emptyInsert (key : UInt64 × UInt64) :
    (∅ : Std.HashSet (UInt64 × UInt64)).containsThenInsert key =
      (false, (∅ : Std.HashSet (UInt64 × UInt64)).insert key) :=
  Prod.ext (Std.HashSet.containsThenInsert_fst.trans Std.HashSet.contains_empty)
    Std.HashSet.containsThenInsert_snd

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

private theorem advice (h : Ready o c) :
    ∃ p, o.snapshot.plan = .ok p ∧ p.selected =
      #[⟨Planning.requestId c.key, h.kind, h.alt⟩] := by
  let target : Snapshot.Request := ⟨Planning.requestId c.key, h.kind, #[h.alt]⟩
  have listed : Listed o.snapshot target (fun _ => 0) :=
    ⟨h.checked, [], [], by simp [h.one, target], by simp, by simp⟩
  obtain ⟨p, planned, a, ha, hit⟩ := Visits.selected listed h.room
  simp [target] at ha
  subst a
  obtain ⟨_, unique, valid⟩ := o.snapshot.validate_selections p (o.snapshot.plan_valid p planned)
  refine ⟨p, planned, ?_⟩
  rw [← Array.toList_inj]
  simp only [h.one, List.mem_singleton, exists_eq_left] at valid
  have mem := Array.mem_toList_iff.mpr hit
  generalize p.selected.toList = xs at *
  cases xs with
  | nil => simp at mem
  | cons x xs =>
    have same := valid x (by simp)
    have empty : xs = [] := by
      cases xs with
      | nil => rfl
      | cons y ys =>
        have other := valid y (by simp)
        simp [← same.1, ← other.1] at unique
    subst xs
    simpa [target] using (List.mem_singleton.mp mem).symm

local notation "Refine" => Planning.OfferedRefinement UInt64 UInt64 String
local notation "localPlan" => (fun s : Snapshot => pure s.plan : Snapshot → IO (Except String Snapshot.Plan))

private theorem io_pure {α β : Type} (x : α) (k : α → IO β) : (pure x >>= k) = k x := by
  funext s
  exact EIO.bind_of_ok _ (eio_pure_apply x s)

private theorem planned (h : Ready o c) (finish : Refine) {s t : World}
    (done : ∀ p, finish o p s = .ok .disabled t) :
    Planning.candidates o localPlan none (some finish) s = ⟨.ok #[c], t⟩ := by
  obtain ⟨p, first, selected⟩ := advice h
  have ok := o.snapshot.plan_valid p first
  have reply : Planning.invoke o localPlan (some finish) s = .ok (.ok (p, none)) t := by
    simp only [Planning.invoke, first, io_pure, ok]
    erw [EIO.bind_of_ok _ (done p)]
    dsimp only [PhaseAdvice.Advice.result]
    split <;> exact eio_pure_apply _ t
  simp only [Planning.candidates, bind_apply, pure_apply, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, EIO.toBaseIO_eq_ok.mpr reply]
  simp only [Except.mapError, Except.bind, Bind.bind, id,
    ok, selected]
  simp [Array.mapM_eq_mapM_toList, List.mapM_cons, h.bound, Except.map]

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
  simp only [reconcilePass, bind_apply, enter, Bool.false_eq_true, ↓reduceIte,
    recorded empty, pure_apply, Array.foldl_empty, recoverPending, ← Array.forIn_toList,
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
  simp only [reconcilePass, bind_apply, enter, Bool.false_eq_true, ↓reduceIte,
    recorded empty, pure_apply, Array.foldl_empty, recoverPending, ← Array.forIn_toList,
    List.forIn_nil, Array.toList_empty, ready, recorded plan, start.batches,
    Std.Legacy.Range.forIn_eq_forIn_range', show ([:2] : Std.Legacy.Range).size = 2 from rfl,
    List.range'_succ, List.forIn_cons, step, Std.HashSet.contains_empty, Bool.or_false,
    recorded offered, go, emptyInsert, Array.contains_empty, AdmissionLoop.submit, recorded send]
  rfl

private theorem receipt {u v w : World} (prepared : j.prepare c u = .ok .pending v)
    (reply : a.grant c.key c.operation c.request v = .ok (.grant (.recorded (.granted 0))) w)
    (settled : j.settle c (.grant (.recorded (.granted 0))) w = .ok .settled t) :
    ∃ trace : ReservationGrantTrace.Run c, trace.result = .ok (.grant (.recorded (.granted 0))) ∧
      PreparedGrant.run j a c u = ⟨.submitted trace (some (.ok .settled)), t⟩ := by
  let attempt := ReservationGrantTrace.run a c v
  have result : attempt.val.result = .ok (.grant (.recorded (.granted 0))) := by
    simp [attempt, ReservationGrantTrace.run, ReservationGrantTrace.submit, bind_apply,
      ReservationGrantTrace.Run.result, ReservationGrantTrace.data, recorded reply, pure_apply]
  have next : attempt.state = w := by
    simp [attempt, ReservationGrantTrace.run, ReservationGrantTrace.submit, bind_apply,
      recorded reply, pure_apply]
  refine ⟨_, result, ?_⟩
  unfold attempt at result next
  simp only [PreparedGrant.run, bind_apply, recorded prepared, result, next,
    recorded settled, pure_apply]
  rfl

private theorem rejected (h : Ready o c) (finish : Refine) {s t : World} {err : IO.Error}
    (down : ∀ p, finish o p s = .error err t) :
    Planning.candidates o localPlan none (some finish) s = ⟨.error (.plannerIO err), t⟩ := by
  obtain ⟨p, first, _⟩ := advice h
  have ok := o.snapshot.plan_valid p first
  have reply : Planning.invoke o localPlan (some finish) s = .error err t := by
    simp only [Planning.invoke, first, io_pure, ok]
    exact EIO.bind_of_error _ (down p)
  simp only [Planning.candidates, bind_apply, pure_apply, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, EIO.toBaseIO_eq_error.mpr reply]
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
  apply failed v.entered
  apply v.captured (.error (.plannerIO err)) t
  apply rejected v.ready
  intro p
  rw [v.callback_eq]
  erw [eio_bind_apply]
  have hd : (discard v.compare) v.marker = .error err t := by
    apply Triple.error_of
    set_option experimental.vcgen true in
    vcgen <;> simp_all
  rw [hd]

private theorem dispatch {m g u : World} (won : v.compare v.marker = .ok true m)
    (reset : v.reset m = .ok () t)
    (go : IO.checkCanceled t = ⟨false, g⟩)
    (allow : ∀ action, auth c action g = .ok (some (action u).val) (action u).state) :
    let attempt := PreparedGrant.run j a c u
    reconcilePass j a planning auth s = ⟨#[.submission c attempt.val], attempt.state⟩ := by
  refine sent v.entered ?_ go allow
  apply v.captured (.ok #[c]) t
  apply planned v.ready
  intro p
  rw [v.callback_eq]
  have hd : (discard v.compare) v.marker = .ok () m := by
    apply Triple.ok_of
    set_option experimental.vcgen true in
    vcgen <;> simp_all
  rw [EIO.bind_of_ok _ hd, EIO.bind_of_ok _ reset]
  exact eio_pure_apply _ t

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

private theorem granted {pool : Pool} (first : c.request.expected = none)
    (free : pool.reservation.held = ∅)
    (fresh : pool.completion.records (c.key, c.operation) = none)
    (reserved : pool.completion.authority c.key = .pending none) :
    answer pool c = .grant (.recorded (.granted 0)) := by
  unfold answer
  apply (pool.fresh_grant_iff one charge accept accept c.key c.operation (proposal c) 0 fresh).mpr
  constructor
  · simp [Reservation.State.admissible, ReservedGrant.State.reservationProposal, proposal,
      free, Capacity.withinCapacity, Capacity.load, one, charge, accept]
  · simp [Authorized.State.assign, proposal, reserved, first]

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
  have first : c.request.expected = none := by
    rw [← later.same]
    rfl
  have good := granted first free fresh reserved
  rw [good] at compare write
  have reply : (reserving a).grant c.key c.operation c.request v =
      .ok (.grant (.recorded (.granted 0))) x := by
    unfold reserving
    dsimp only
    rw [EIO.bind_of_ok _ reserve, compare]
  obtain ⟨trace, grantedNow, recordedNow⟩ := receipt prepared reply write
  refine ⟨trace, grantedNow, ?_⟩
  have again := later.dispatch (a := reserving a) won reset go allow
  have bad : (#[AdmissionLoop.Observation.candidateReadFailed (OperationId := UInt64)
      (Claimant := UInt64) (Descriptor := String) err]).findSome? AdmissionLoop.Observation.unavailable =
      some err := by simp [AdmissionLoop.Observation.unavailable]
  simp only [retry, bind_apply, failedPass, bad, recorded wake, again, recordedNow, pure_apply]

end Hydra.Controller.DurableQueue.RegistrationService.Retry
