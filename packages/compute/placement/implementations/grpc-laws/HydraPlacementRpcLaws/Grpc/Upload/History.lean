module

public import HydraPlacementRpc.Grpc.Upload.Response
public import HydraPlacementRpc.Grpc.Upload.Lifetime
public import HydraPlacementRpc.Grpc.Upload.Read
public import HydraPlacementRpc.Grpc.Upload.Delivery
public import HydraPlacementRpc.Grpc.Upload.Table
public import HydraPlacementSession.Protocol.Placement.Service
public import HydraPlacementSession.Protocol.PlacementUpload
public import HydraPlacementRpcLaws.Grpc
public import HydraFoundationProof.WP
import Std.Data.HashMap.Lemmas
import all HydraPlacementRpc.Grpc.Upload.Response
import all HydraPlacementRpc.Grpc.Upload.Lifetime
import all HydraPlacementRpc.Grpc.Upload.Read
import all HydraPlacementRpc.Grpc.Upload.Delivery
import all HydraPlacementRpc.Grpc.Upload.Server
import all HydraPlacementRpc.Grpc.Upload.Table

/-! Consolidated upload response reconstruction, entry lifetime, read trace,
delivery provenance, and serialized table history proofs. -/

namespace Hydra.Scheduler.Grpc.Upload.Response

open Hydra.Protocol
open hydra_scheduler_v1 (UploadAck)

/-- Every page echoes the current cursor and advances strictly. The last
cursor is the declared extent, including for a zero-length result. -/
public def Contiguous (token id : String) (extent offset : Nat) : List Page → Prop
  | [] => offset = extent
  | page :: tail =>
    page.range = ⟨token, id, toString offset, toString extent⟩ ∧
    0 < page.rows.size ∧ Contiguous token id extent (offset + page.rows.size) tail

variable {token : String} {snapshot : Snapshot} {extent : Nat} {pages : List Page}
  {plan : Snapshot.Plan}

/-- One iteration per declared selection suffices for every contiguous
trace. The client can stop at the extent without an extra Read. -/
public theorem Contiguous.within_budget {id : String} {offset : Nat}
    (aligned : Contiguous token id extent offset pages) : offset + pages.length ≤ extent := by
  induction pages generalizing offset with
  | nil => change offset = extent at aligned; simp [aligned]
  | cons page tail ih => obtain ⟨_, progress, rest⟩ := aligned; have := ih rest; simp only [List.length_cons]; omega

/-- A successful native step with any delayed decoder is represented by a
decoded page with exactly the same effect on the accumulator. -/
public theorem push_decoded {selected next : Rows} {range : UploadAck} {decode : Unit → Except String Rows}
    (ok : push token snapshot extent selected range decode = .ok next) :
    ∃ rows, decode () = .ok rows ∧
      push token snapshot extent selected range (fun _ => .ok rows) = .ok next := by
  cases decoded : decode () with
  | error => cases ack : checkAck range token snapshot.id selected.size extent <;>
      simp [push, ack, decoded, bind, Except.bind] at ok
  | ok rows => exact ⟨rows, rfl, by simpa only [push, decoded] using ok⟩

/-- Each accepted decoded page advances by exactly the returned rows. -/
public theorem push_exact {selected next : Rows} {page : Page}
    (ok : push token snapshot extent selected page.range (fun _ => .ok page.rows) = .ok next) :
    page.range = ⟨token, snapshot.id, toString selected.size, toString extent⟩ ∧
      0 < page.rows.size ∧ next = selected ++ page.rows := by
  unfold push at ok
  cases h : checkAck page.range token snapshot.id selected.size extent with
  | error => simp [h, bind, Except.bind] at ok
  | ok =>
    simp [h, bind, Except.bind] at ok; unfold checkAck at h
    split at h; swap; · contradiction
    rename_i eqs; simp only [Bool.and_eq_true, beq_iff_eq] at eqs
    obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := eqs
    refine ⟨by rw [← a, ← b, ← c, ← d], ?_⟩
    split at ok; rename_i bounds; exact ⟨bounds.1, (Except.ok.inj ok).symm⟩; contradiction

private theorem collect_exact {selected : Rows}
    (ok : reconstructFrom token snapshot extent selected pages = .ok plan) :
    Contiguous token snapshot.id extent selected.size pages ∧
    plan.selected.toList = selected.toList ++ pages.flatMap (·.rows.toList) ∧
    plan.selected.size = extent ∧ plan.snapshotId = snapshot.id ∧
    snapshot.validate plan = .ok () := by
  induction pages generalizing selected with
  | nil =>
    simp only [reconstructFrom, complete] at ok
    split at ok; swap; · contradiction
    split at ok; swap; · contradiction
    cases ok; exact ⟨‹_›, by simp, ‹_›, rfl, ‹_›⟩
  | cons page tail ih =>
    simp only [reconstructFrom] at ok
    split at ok; · contradiction
    obtain ⟨echoed, progress, rfl⟩ := push_exact (page := page) ‹_›
    obtain ⟨aligned, exactRows, rest⟩ := ih ok
    exact ⟨⟨echoed, progress, by simpa using aligned⟩, by simpa using exactRows, rest⟩

/-- The actual page and finalization checks preserve order, multiplicity,
canonical ranges, the full declared count and whole-plan validity. -/
public theorem reconstruct_exact (ok : reconstruct token snapshot extent pages = .ok plan) :
    Contiguous token snapshot.id extent 0 pages ∧
    plan.selected.toList = pages.flatMap (·.rows.toList) ∧
    plan.selected.size = extent ∧ plan.snapshotId = snapshot.id ∧
    snapshot.validate plan = .ok () := by
  simpa using collect_exact (selected := #[]) ok

/-- Hide successful upload administration to obtain one caller observation. -/
public theorem caller_trace (ok : reconstruct token snapshot extent pages = .ok plan) :
    (Placement.caller snapshot).MTr .ready [.request snapshot, .response plan] (.accepted plan) :=
  Placement.response_trace (reconstruct_exact ok).2.2.2.2

/-- Each decoded batch is the stated slice of the same retained selection
sequence. This is a provenance assumption about server, routing and codec. -/
public def Slices (retained : Snapshot.Plan) (pages : List Page) : Prop :=
  ∀ page ∈ pages, ∀ offset : Nat, page.range.position = toString offset →
    page.rows.toList = (retained.selected.toList.drop offset).take page.rows.size

private theorem suffix {offset : Nat} {retained : Snapshot.Plan}
    (ordered : Contiguous token snapshot.id retained.selected.size offset pages)
    (faithful : Slices retained pages) :
    pages.flatMap (·.rows.toList) = retained.selected.toList.drop offset := by
  induction pages generalizing offset with
  | nil => change offset = retained.selected.size at ordered; simp [ordered]
  | cons page tail ih =>
    obtain ⟨echoed, _, rest⟩ := ordered
    have current := faithful page (by simp) offset (by rw [echoed])
    have later := ih rest (fun p hp => faithful p (by simp [hp]))
    rw [List.flatMap_cons, later, current, ← List.drop_drop, List.take_append_drop]

/-- With a truthful extent and faithful slices, acceptance recovers the
retained plan even if it is empty. Validation alone permits omissions. -/
public theorem retained_eq {retained : Snapshot.Plan}
    (ok : reconstruct token snapshot retained.selected.size pages = .ok plan)
    (same : retained.snapshotId = snapshot.id) (faithful : Slices retained pages) :
    plan = retained := by
  obtain ⟨ordered, rows, _, name, _⟩ := reconstruct_exact ok
  have eq : plan.selected = retained.selected := by
    apply Array.toList_inj.mp; rw [rows, suffix ordered faithful, List.drop_zero]
  cases plan; cases retained; simp_all

/-- Under the retained-result premises, a solver observation of the original
snapshot yields a successful placement service exchange. This implication
does not authenticate the peer or identify the solver by snapshot ID. -/
public theorem delivered {retained : Snapshot.Plan} {produces : Placement.Service.Producer}
    (ok : reconstruct token snapshot retained.selected.size pages = .ok plan)
    (same : retained.snapshotId = snapshot.id) (faithful : Slices retained pages)
    (produced : produces snapshot retained) :
    Placement.Service.Delivered produces snapshot plan :=
  (Placement.Service.exchange_iff produces snapshot plan).mpr
    ⟨(retained_eq ok same faithful).symm ▸ produced, (Placement.accepted_in_model (caller_trace ok)).2⟩

end Hydra.Scheduler.Grpc.Upload.Response

namespace Hydra.Scheduler.Grpc.Upload.Lifetime

open Hydra.Protocol.Placement.Upload (Header Page)
open _root_.Grpc (Status)

/-- A sweep tests each entry independently of every other handle. -/
public theorem lookup_sweep (entries : Entries) (key : String) (now idle : Nat) :
    (sweep entries now idle)[key]? = entries[key]?.filter (retain now idle) := by
  simp only [sweep, Std.HashMap.getElem?_filter]
  cases entries[key]? <;> simp [Option.pfilter, Option.filter]

/-- The only computation permit consumes a complete receiving entry. -/
public theorem finish_compute_iff {now extent : Nat} {e next : Entry} {pages : Array Page} :
    finish now extent e = .ok (.compute pages, next) ↔
      extent = e.header.requestCount ∧
      (∃ bytes, e.phase = .receiving bytes extent pages) ∧
      next = ⟨e.header, now, .planning⟩ := by
  rcases e with ⟨header, touched, phase⟩
  cases phase with
  | receiving bytes offset accepted =>
    by_cases h : extent = header.requestCount
    · subst extent; by_cases o : offset = header.requestCount <;> simp [finish, o, eq_comm]
    · simp [finish, h]
  | planning | finished => simp [finish]; split <;> simp

/-- A correct repeated Finish cannot start a second solve during planning. -/
public theorem planning_finish (header : Header) (now touched : Nat) :
    finish now header.requestCount ⟨header, touched, .planning⟩ =
      .error (.unavailable "placement upload is still planning") := by simp [finish]

/-- An explicit release during planning fails. -/
public theorem planning_release (header : Header) (touched : Nat) :
    release ⟨header, touched, .planning⟩ =
      .error ⟨.failedPrecondition, "placement upload is still planning", none⟩ := by
  simp [release, failedPrecondition]

/-- Passage of time alone cannot dislodge the running computation. -/
public theorem planning_retain (header : Header) (now idle touched : Nat) :
    retain now idle ⟨header, touched, .planning⟩ = true := by simp [retain]

/-- Idle receiving entries expire at the first edit at or beyond the limit. -/
public theorem expired_receiving (header : Header) (now idle touched bytes next : Nat)
    (pages : Array Page) :
    retain now idle ⟨header, touched, .receiving bytes next pages⟩ = false ↔
      idle ≤ now - touched := by simp [retain]

/-- Idle finished entries expire even if the caller missed the Finish reply. -/
public theorem expired_finished (header : Header) (now idle touched : Nat) (result : Outcome) :
    retain now idle ⟨header, touched, .finished result⟩ = false ↔
      idle ≤ now - touched := by simp [retain]

/-- Completion after an arbitrarily long computation starts a new interval.
An exact retry within it replays the stored success or failure and refreshes
the timestamp before the handler sends its response. -/
public theorem finished_retry (header : Header) (started completed retry idle : Nat)
    (result : Outcome) (live : retry - completed < idle) :
    let finished : Entry := ⟨header, completed, .finished result⟩
    complete completed ⟨header, started, .planning⟩ result = .ok finished ∧
    retain retry idle finished = true ∧
    finish retry header.requestCount finished =
      .ok (.retained result, ⟨header, retry, .finished result⟩) := by
  simp [complete, retain, live, finish]

/-- A retry at the next edit sees precisely the stored outcome up to,
but excluding, the expiry boundary. The check uses the completion time. -/
public theorem retry_lookup (entries : Entries) (key : String) (header : Header)
    (completed retry idle : Nat) (result : Outcome) :
    let stored := entries.insert key ⟨header, completed, .finished result⟩
    ((sweep stored retry idle)[key]?).map (finish retry header.requestCount) =
      if retry - completed < idle then
        some (.ok (.retained result, ⟨header, retry, .finished result⟩))
      else none := by
  by_cases live : retry - completed < idle <;> simp [lookup_sweep, retain, live, finish]

/-- Possible changes to a single handle across serialized edits. Append
may change any receiving data, which suffices here without assumptions
about page validation. Read refreshes a successful outcome before encoding.
The idle sweep is a separate step, so an edit that fails after that sweep
can still evict an entry. Unchanged observations take zero steps. A new
Begin starts another generation and is outside this relation. -/
public inductive Step : Option Entry → Option Entry → Prop where
  | append {h t b n ps t' b' n' ps'} :
      Step (some ⟨h, t, .receiving b n ps⟩) (some ⟨h, t', .receiving b' n' ps'⟩)
  | read {h t t' rows} :
      Step (some ⟨h, t, .finished (.ok rows)⟩) (some ⟨h, t', .finished (.ok rows)⟩)
  | close {t extent e action next} (accepted : finish t extent e = .ok (action, next)) :
      Step (some e) (some next)
  | returned {t e result next} (accepted : complete t e result = .ok next) :
      Step (some e) (some next)
  | released {e} (accepted : release e = .ok ()) : Step (some e) none
  | expired {t idle e} (evicted : retain t idle e = false) : Step (some e) none

/-- The concrete server sweep takes zero or one lifetime steps for any
key, including an unrelated handle on a failed operation. -/
public theorem sweep_steps (entries : Entries) (key : String) (now idle : Nat) :
    Relation.ReflTransGen Step entries[key]? (sweep entries now idle)[key]? := by
  rw [lookup_sweep]
  cases entries[key]? with
  | none => exact .refl
  | some e => cases h : retain now idle e with
    | true => simpa [Option.filter, h] using (Relation.ReflTransGen.refl (r := Step) (a := some e))
    | false => simpa [Option.filter, h] using (Relation.ReflTransGen.single (Step.expired h))

/-- During planning only the returning computation can change this handle. -/
public theorem planning_step {h : Header} {t : Nat} {next : Option Entry}
    (step : Step (some ⟨h, t, .planning⟩) next) :
    ∃ now result, next = some ⟨h, now, .finished result⟩ := by
  cases step with
  | close accepted => unfold finish at accepted; split at accepted <;> contradiction
  | returned accepted => simp [complete] at accepted; subst_vars; exact ⟨_, _, rfl⟩
  | released | expired => contradiction

private def sealedAt (h : Header) (known : Option Outcome) : Option Entry → Prop
  | none => True
  | some e => e.header = h ∧ match e.phase with
    | .receiving .. => False
    | .planning => known = none
    | .finished r => known = none ∨ known = some r

private theorem Step.preserves {h : Header} {known : Option Outcome} {a b : Option Entry}
    (step : Step a b) (prior : sealedAt h known a) : sealedAt h known b := by
  cases step with
  | append => simp [sealedAt] at prior
  | read => exact prior
  | released | expired => trivial
  | @close t extent e action next accepted =>
    rcases e with ⟨_, _, phase⟩
    cases phase with
    | receiving => simp [sealedAt] at prior
    | planning => unfold finish at accepted; split at accepted <;> contradiction
    | finished =>
      unfold finish at accepted; split at accepted; swap; · contradiction
      simp at accepted; rw [← accepted.2]; exact prior
  | @returned t e result next accepted =>
    rcases e with ⟨_, _, phase⟩; cases phase <;> simp [complete] at accepted
    subst next; exact ⟨prior.1, .inl prior.2⟩

private theorem across {h : Header} {known : Option Outcome} {a b : Option Entry}
    (trace : Relation.ReflTransGen Step a b) (first : sealedAt h known a) :
    sealedAt h known b := by
  induction trace with | refl => exact first | tail _ step prior => exact step.preserves prior

/-- Within this handle generation, the first computation permit excludes
a second one after any number of edits, including completion and replay. -/
public theorem compute_once {t extent t' extent' : Nat} {e started later next : Entry}
    {pages pages' : Array Page}
    (issued : finish t extent e = .ok (.compute pages, started))
    (trace : Relation.ReflTransGen Step (some started) (some later)) :
    finish t' extent' later ≠ .ok (.compute pages', next) := by
  obtain ⟨_, _, rfl⟩ := finish_compute_iff.mp issued
  have stable := across (h := e.header) (known := none) trace ⟨rfl, rfl⟩
  intro again; obtain ⟨_, ⟨_, received⟩, _⟩ := finish_compute_iff.mp again
  simp [sealedAt, received] at stable

/-- Any later surviving entry in this generation still has the same
header and exact stored outcome, including failures. -/
public theorem finished_stable {h : Header} {t : Nat} {result : Outcome} {later : Entry}
    (trace : Relation.ReflTransGen Step (some ⟨h, t, .finished result⟩) (some later)) :
    later.header = h ∧ later.phase = .finished result := by
  have stable := across (h := h) (known := some result) trace ⟨rfl, .inr rfl⟩
  cases phase : later.phase <;> simp [sealedAt, phase] at stable ⊢
  exact ⟨stable.1, stable.2.symm⟩

end Hydra.Scheduler.Grpc.Upload.Lifetime

namespace Hydra.Scheduler.Grpc.Upload.Read

open Hydra.Protocol
open hydra_scheduler_v1 (UploadAck UploadOutputPage UploadPosition)
open Hydra.WP Std.WP
open scoped Hydra.WP

/-- Token threaded by the Lean IO semantics. -/
public abbrev World := Hydra.WP.World

/-- A chain of actual unary calls on IO tokens, with each requested offset
determined by the preceding decoded rows. No server provenance is assumed. -/
public inductive Trace (call : Call) (token : String) (snapshot : Snapshot) :
    Nat → World → List Response.Page → World → Prop where
  /-- No further calls. -/
  | nil {offset world} : Trace call token snapshot offset world [] world
  /-- A successful call followed by reads from its resulting world. -/
  | cons {offset before middle after payload range bytes rows tail}
      (received : call "Read" (UploadPosition.encode ⟨token, toString offset⟩) before =
        .ok (.ok payload) middle)
      (decoded : decode payload = .ok (range, bytes))
      (batch : Grpc.decodeSelectionBatch snapshot bytes = .ok rows)
      (rest : Trace call token snapshot (offset + rows.size) middle tail after) :
      Trace call token snapshot offset before (⟨range, rows⟩ :: tail) after

variable {call : Call} {token : String} {snapshot : Snapshot} {extent : Nat}
  {selected : Response.Rows} {before after : World} {plan : Snapshot.Plan}

@[local spec high]
private theorem spec_run_ReaderT {ρ : Type} {m : Type → Type} {Pred EPosts : Type}
    [Monad m] [Assertion Pred] [Assertion EPosts] [WPMonad m Pred EPosts]
    {α : Type} (x : ReaderT ρ m α) (r : ρ) (post : α → Pred) (eposts : EPosts) :
    Triple (ReaderT.run x r) (wp x (fun a _ => post a) eposts r) post eposts := by
  refine Triple.intro ?_; simp only [WP.wp, WP.trans, Lean.Order.PredTrans.apply_mk]
  exact Lean.Order.PartialOrder.rel_refl

@[local spec low]
private theorem spec_call_UploadM {α : Type} (x : UploadM α)
    (post : α → UploadEnv → World → Prop)
    (eposts : (PlanError → World → Prop) × (IO.Error → World → Prop)) :
    Triple x
      (fun env s =>
        (∀ a t, (x env).run s = .ok (.ok a) t → post a env t) ∧
        (∀ e t, (x env).run s = .ok (.error e) t → eposts.1 e t) ∧
        (∀ e₁ t, (x env).run s = .error e₁ t → eposts.2 e₁ t))
      post eposts := by
  refine Triple.intro fun env s h => ?_
  simp only [WP.wp, WP.trans, Lean.Order.PredTrans.pushExceptT, Lean.Order.PredTrans.apply_mk]
  cases hrun : (ReaderT.run x env).run s with
  | error e₁ t => exact h.2.2 e₁ t hrun
  | ok res t => cases res with | ok a => exact h.1 a t hrun | error e => exact h.2.1 e t hrun

@[local spec high]
private theorem spec_ofExcept_UploadM {α : Type} (e : Except PlanError α)
    (post : α → UploadEnv → World → Prop)
    (eposts : (PlanError → World → Prop) × (IO.Error → World → Prop)) :
    Triple (MonadExcept.ofExcept e : UploadM α)
      (fun env s => (∀ a, e = .ok a → post a env s) ∧ (∀ err, e = .error err → eposts.1 err s))
      post eposts := by
  refine Triple.intro fun env s ⟨hok, herr⟩ => (spec_call_UploadM _ post eposts).le_wp env s ?_
  cases e <;> exact ⟨fun _ _ h => by change (pure _ : EIO IO.Error _) s = _ at h; simp_all [EIO.pure_ok_iff],
    fun _ _ h => by change (pure _ : EIO IO.Error _) s = _ at h; simp_all [EIO.pure_ok_iff],
    fun _ _ h => (EIO.pure_error_absurd h).elim⟩

section
set_option experimental.vcgen true

private abbrev readStep (extent : Nat) (selected : Response.Rows) (fuel : Nat) (env : UploadEnv) :=
  ReaderT.run (do
    let payload ← callMethod "Read" (UploadPosition.encode ⟨env.token, toString selected.size⟩)
    let (range, bytes) ← MonadExcept.ofExcept ((decode payload).mapError PlanError.invalidReply)
    let next ← MonadExcept.ofExcept ((Response.push env.token env.snapshot extent selected range
      (fun _ => Grpc.decodeSelectionBatch env.snapshot bytes)).mapError PlanError.invalidReply)
    loop extent next fuel) env

private theorem done_ok {env : UploadEnv}
    (ok : (done env.snapshot extent selected env).run before = .ok (.ok plan) after) :
    ∃ pages, Trace env.call env.token env.snapshot selected.size before pages after ∧
      Response.reconstructFrom env.token env.snapshot extent selected pages = .ok plan := by
  apply Triple.of_ExceptT_ok ok; unfold done; vcgen
  cases h : Response.complete env.snapshot extent selected <;> simp_all [Except.mapError, Hydra.WP.EIO.pure_ok_iff]
  exact ⟨[], .nil, h⟩

private theorem loop_trace {fuel : Nat}
    (ok : (loop extent selected fuel { call, token, snapshot }).run before = .ok (.ok plan) after) :
    ∃ pages, Trace call token snapshot selected.size before pages after ∧
      Response.reconstructFrom token snapshot extent selected pages = .ok plan := by
  induction fuel generalizing selected before with
  | zero => exact done_ok (env := { call, token, snapshot }) ok
  | succ fuel ih =>
    by_cases hdone : selected.size = extent
    · rw [loop] at ok; simp only [hdone, ↓reduceIte] at ok; exact done_ok (env := { call, token, snapshot }) ok
    · rw [loop] at ok; simp only [hdone, ↓reduceIte] at ok
      change (readStep extent selected fuel { call, token, snapshot }).run before = .ok (.ok plan) after at ok
      unfold readStep at ok; apply Triple.of_ExceptT_ok ok; vcgen; simp_all [callMethod]
      obtain ⟨rows, batch, accepted⟩ := Response.push_decoded ‹Response.push token snapshot extent selected _ _ = .ok _›
      have appended := (Response.push_exact (page := ⟨_, rows⟩) accepted).2.2
      obtain ⟨tail, chain, final⟩ := ih ‹(loop extent _ fuel _).run _ = .ok (.ok plan) after›
      exact ⟨⟨_, rows⟩ :: tail, .cons ‹call "Read" _ before = .ok (.ok _) _› ‹decode _ = .ok _› batch
          (by simpa [appended] using chain), by simpa only [Response.reconstructFrom, accepted] using final⟩

end

/-- A successful live loop supplies an uninterrupted IO chain of Read
replies that reconstructs the returned plan. The proof starts immediately
after Finish with the acknowledged extent. -/
public theorem readPlan_trace (ok : readPlan call token snapshot extent before = .ok (.ok plan) after) :
    ∃ pages, Trace call token snapshot 0 before pages after ∧
      Response.reconstruct token snapshot extent pages = .ok plan :=
  loop_trace (selected := #[]) (fuel := extent) ok

/-- At the advisory boundary the completed reads certify a validated
response to this snapshot, independently of producer provenance. -/
public theorem caller_trace (ok : readPlan call token snapshot extent before = .ok (.ok plan) after) :
    (Placement.caller snapshot).MTr .ready [.request snapshot, .response plan] (.accepted plan) :=
  Response.caller_trace (readPlan_trace ok).choose_spec.2

/-- Errors that can only originate from a unary invocation. -/
public inductive Interrupted : PlanError → Prop where
  /-- The call returned a transport error. -/
  | transport (cause : IO.Error) : Interrupted (.transport cause)
  /-- The call returned a status error. -/
  | status (status : _root_.Grpc.Status) : Interrupted (.status status)

/-- One failed Read and the pages accepted before it. -/
public inductive Stopped (call : Call) (token : String) (snapshot : Snapshot) (extent : Nat)
    (err : PlanError) : Response.Rows → World → World → Prop where
  /-- The Read at the current cursor returned the error. -/
  | failed {selected : Response.Rows} {before after}
      (pending : selected.size ≠ extent)
      (failed : call "Read" (UploadPosition.encode ⟨token, toString selected.size⟩) before =
        .ok (.error err) after) :
      Stopped call token snapshot extent err selected before after
  /-- The client accepted the page and the remaining reads later failed. -/
  | next {selected : Response.Rows} {before middle after payload range bytes next}
      (received : call "Read" (UploadPosition.encode ⟨token, toString selected.size⟩) before =
        .ok (.ok payload) middle)
      (decoded : decode payload = .ok (range, bytes))
      (accepted : Response.push token snapshot extent selected range
        (fun _ => Grpc.decodeSelectionBatch snapshot bytes) = .ok next)
      (rest : Stopped call token snapshot extent err next middle after) :
      Stopped call token snapshot extent err selected before after

variable {err : PlanError}

/-- Within the Read loop only a unary invocation can supply these errors.
The adapter may reject its own request before making a network call. -/
public inductive CallError : PlanError → Prop where
  /-- The transport returned an error. -/
  | transport (cause : IO.Error) : CallError (.transport cause)
  /-- The call returned a status error. -/
  | status (status : _root_.Grpc.Status) : CallError (.status status)
  /-- The adapter rejected its input. -/
  | invalidRequest (cause : String) : CallError (.invalidRequest cause)

/-- Both interruptions are unary errors. -/
public theorem Interrupted.callError (remote : Interrupted err) : CallError err := by
  cases remote <;> constructor

section
set_option experimental.vcgen true

private theorem done_not_interrupted {env : UploadEnv} (remote : CallError err)
    (failed : (done env.snapshot extent selected env).run before = .ok (.error err) after) : False := by
  apply Triple.of_ExceptT_error failed; unfold done; vcgen
  cases remote <;> cases h : Response.complete env.snapshot extent selected <;>
    simp_all [Except.mapError, Hydra.WP.EIO.pure_ok_iff]

private theorem loop_interrupted {fuel : Nat} (remote : CallError err)
    (failed : (loop extent selected fuel { call, token, snapshot }).run before = .ok (.error err) after) :
    Stopped call token snapshot extent err selected before after := by
  induction fuel generalizing selected before with
  | zero => exact (done_not_interrupted (env := { call, token, snapshot }) remote failed).elim
  | succ fuel ih =>
    by_cases hdone : selected.size = extent
    · rw [loop] at failed; simp only [hdone, ↓reduceIte] at failed
      exact (done_not_interrupted (env := { call, token, snapshot }) remote failed).elim
    · rw [loop] at failed; simp only [hdone, ↓reduceIte] at failed
      change (readStep extent selected fuel { call, token, snapshot }).run before = .ok (.error err) after at failed
      unfold readStep at failed; apply Triple.of_ExceptT_error failed; vcgen <;> simp_all [callMethod]
      all_goals first
        | exact .failed ‹_› ‹_›
        | (rcases ‹∃ e, _› with ⟨_, _, rfl⟩; cases remote)
        | exact .next ‹call "Read" _ before = .ok (.ok _) _› ‹decode _ = .ok _›
            ‹Response.push token snapshot extent selected _ _ = .ok _›
            (ih ‹(loop extent _ fuel _).run _ = .ok (.error err) after›)

end

/-- A local adapter refusal also preserves the accepted Read prefix. -/
public theorem readPlan_callError (remote : CallError err)
    (failed : readPlan call token snapshot extent before = .ok (.error err) after) :
    Stopped call token snapshot extent err #[] before after :=
  loop_interrupted (selected := #[]) (fuel := extent) remote failed

/-- Neither decoding a page nor validating the final plan can fabricate a
transport cut or status returned by the unary adapter. -/
public theorem readPlan_interrupted (remote : Interrupted err)
    (failed : readPlan call token snapshot extent before = .ok (.error err) after) :
    Stopped call token snapshot extent err #[] before after :=
  readPlan_callError remote.callError failed

end Hydra.Scheduler.Grpc.Upload.Read

namespace Hydra.Scheduler.Grpc.Upload.Delivery

open Hydra.Protocol
open Hydra.Protocol.Placement.Upload (Header)
open hydra_scheduler_v1 (UploadPosition)

private theorem gather_prefix (rows : Array ByteArray) (overhead limit offset : Nat)
    (acc : ByteArray) (fuel : Nat) :
    ∃ n ≤ fuel, gather rows overhead limit offset acc fuel =
      ((rows.toList.drop offset).take n).foldl (· ++ ·) acc := by
  induction fuel generalizing offset acc with
  | zero => exact ⟨0, by simp, rfl⟩
  | succ fuel ih =>
    rw [gather]; split
    · rename_i bound; dsimp only; split
      · exact ⟨0, by simp, rfl⟩
      · obtain ⟨n, le, eq⟩ := ih (offset + 1) (acc ++ rows[offset])
        refine ⟨n + 1, Nat.succ_le_succ le, ?_⟩
        rw [List.drop_eq_getElem_cons (show offset < rows.toList.length by simpa using bound)]
        simpa using eq
    · exact ⟨0, by simp, rfl⟩

/-- Every packed payload is a contiguous prefix of the remaining encoded
rows, even when the next row cannot fit. -/
public theorem pack_prefix (rows : Array ByteArray) (offset overhead limit : Nat) :
    ∃ n ≤ rows.size - offset, pack rows offset overhead limit =
      ((rows.toList.drop offset).take n).foldl (· ++ ·) ByteArray.empty :=
  gather_prefix rows overhead limit offset ByteArray.empty _

/-- On a contiguous portion of this producer's proposal, successful decoding
of the repeated selection field recovers the corresponding full selections.
The wire carries identifiers, so this premise is specific to the snapshot. -/
public def Codec (snapshot : Snapshot) (plan : Snapshot.Plan) : Prop :=
  ∀ part : List Snapshot.Selection, part <:+: plan.selected.toList →
    ∀ decoded, Grpc.decodeSelectionBatch snapshot
      ((encodeRows ⟨plan.snapshotId, part.toArray⟩).toList.foldl (· ++ ·) ByteArray.empty) =
        .ok decoded → decoded.toList = part

/-- Correlate only successful Read replies following a decoded prefix from
this invocation. The selected bytes and first count come from a surviving entry
of the same generation at the requested cursor. The envelope may vary.
Each reply needs a compatible lookup, without reconstructing one global
interleaving of server edits. -/
public def Matched (call : Read.Call) (token : String) (snapshot : Snapshot) (start : Read.World)
    (extent : Nat) (initial : Lifetime.Entry) : Prop :=
  ∀ prior world, Read.Trace call token snapshot 0 start prior world →
  ∀ offset : Nat, offset < extent → offset = (prior.flatMap (·.rows.toList)).length →
  ∀ payload next range bytes,
    call "Read" (UploadPosition.encode ⟨token, toString offset⟩) world = .ok (.ok payload) next →
    Read.decode payload = .ok (range, bytes) →
    ∃ later rows overhead limit,
      Relation.ReflTransGen Lifetime.Step (some initial) (some later) ∧
      later.phase = .finished (.ok rows) ∧ (offset = 0 → range.total = toString rows.size) ∧
      bytes = pack rows offset overhead limit

variable {snapshot : Snapshot} {plan retained : Snapshot.Plan} {token : String}
  {call : Read.Call} {start before after : Read.World} {offset extent : Nat}
  {pages : List Response.Page} {header : Header} {time : Nat}

private theorem decode_pack (codec : Codec snapshot retained) {rows : Response.Rows}
    {overhead limit : Nat}
    (batch : Grpc.decodeSelectionBatch snapshot
      (pack (encodeRows retained) offset overhead limit) = .ok rows) :
    rows.toList = (retained.selected.toList.drop offset).take rows.size := by
  obtain ⟨n, bound, packed⟩ := pack_prefix (encodeRows retained) offset overhead limit
  let part := (retained.selected.toList.drop offset).take n
  have recovered := codec part ((List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix) rows (by
    rw [packed] at batch
    simpa only [encodeRows, Array.toList_map, List.toList_toArray, part, List.map_take, List.map_drop] using batch)
  have length : rows.size = n := by
    rw [← Array.length_toList, recovered, List.length_take_of_le (by simpa [encodeRows] using bound)]
  rw [length]; exact recovered

private theorem append_trace {mid : Read.World} {tail : List Response.Page}
    (left : Read.Trace call token snapshot offset before pages mid)
    (right : Read.Trace call token snapshot (offset + (pages.flatMap (·.rows.toList)).length)
      mid tail after) :
    Read.Trace call token snapshot offset before (pages ++ tail) after := by
  induction left with
  | nil => simpa using right
  | cons recv decoded batch _ ih => exact .cons recv decoded batch (ih (by simpa [Nat.add_assoc] using right))

private theorem slices (codec : Codec snapshot retained)
    (source : Matched call token snapshot start extent
      ⟨header, time, .finished (.ok (encodeRows retained))⟩)
    (trace : Read.Trace call token snapshot offset before pages after)
    (aligned : Response.Contiguous token snapshot.id extent offset pages)
    {prior : List Response.Page} (history : Read.Trace call token snapshot 0 start prior before)
    (cursor : offset = (prior.flatMap (·.rows.toList)).length) :
    Response.Slices retained pages ∧ (offset = 0 → pages ≠ [] → extent = retained.selected.size) := by
  induction trace generalizing prior with
  | nil => simp [Response.Slices]
  | @cons pos a b z payload range bytes rows tail recv decoded batch rest ih =>
    obtain ⟨echoed, positive, following⟩ := aligned
    obtain ⟨later, stored, overhead, limit, steps, found, total, packed⟩ :=
      source prior a history pos (by have := following.within_budget; change 0 < rows.size at positive; change pos + rows.size + tail.length ≤ extent at this; omega)
        cursor payload b range bytes recv decoded
    rw [(Lifetime.finished_stable steps).2] at found; cases found; change range = _ at echoed
    have more := append_trace history (by simpa [cursor] using (.cons recv decoded batch .nil : Read.Trace call token snapshot pos a [⟨range, rows⟩] b))
    have laterSlices := (ih following more (by simp [cursor])).1
    refine ⟨fun page hp i hi => ?_, fun first _ => ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · simp only [echoed] at hi; obtain rfl := Nat.repr_injective hi; rw [packed] at batch; exact decode_pack codec batch
      · exact laterSlices page hp i hi
    · specialize total first; rw [echoed] at total
      simpa [encodeRows] using (Nat.repr_injective (m := extent) (n := (encodeRows retained).size) total)

/-- Successful reads from one generation recover the producer's plan and
realize its placement exchange. Only a zero declaration needs independent
count evidence from Finish. Every nonempty trace corroborates its extent
against the length of the retained encoded array. -/
public theorem delivered {produces : Placement.Service.Producer}
    (ok : Read.readPlan call token snapshot extent start = .ok (.ok plan) after)
    (produced : produces snapshot retained) (id : retained.snapshotId = snapshot.id)
    (codec : Codec snapshot retained)
    (source : Matched call token snapshot start extent
      ⟨header, time, .finished (.ok (encodeRows retained))⟩)
    (empty : extent = 0 → retained.selected.size = 0) :
    plan = retained ∧ Placement.Service.Delivered produces snapshot plan := by
  obtain ⟨pages, chain, accepted⟩ := Read.readPlan_trace ok
  have aligned := (Response.reconstruct_exact accepted).1
  obtain ⟨faithful, checked⟩ := slices codec source chain aligned .nil rfl
  have count : extent = retained.selected.size := by
    by_cases h : pages = []
    · subst pages; exact aligned.symm.trans (empty aligned.symm).symm
    · exact checked rfl h
  rw [count] at accepted
  exact ⟨Response.retained_eq accepted id faithful, Response.delivered accepted id faithful produced⟩

/-- A false zero can hide every choice of a nonempty reference result,
even on an otherwise faithful connection. No Read is made to detect it. -/
public theorem false_zero (call : Read.Call) (token : String) (world : Read.World)
    (planned : snapshot.plan = .ok retained) (nonempty : retained.selected ≠ #[]) :
    let empty : Snapshot.Plan := ⟨snapshot.id, #[]⟩
    Read.readPlan call token snapshot 0 world = .ok (.ok empty) world ∧
      ¬ Placement.Service.Delivered Placement.Service.firstFit snapshot empty := by
  obtain ⟨_, observed, omitted⟩ := Placement.Service.admissible_omission planned nonempty
  refine ⟨?_, omitted⟩
  have valid := (Placement.accepted_trace observed).2
  change (Pure.pure ((Response.complete snapshot 0 #[]).mapError PlanError.invalidReply) : IO _) world = _
  simp only [Response.complete, valid, Except.mapError]; exact Hydra.WP.EIO.pure_eq _ _

end Hydra.Scheduler.Grpc.Upload.Delivery

namespace Hydra.Scheduler.Grpc.Upload

open Lifetime (Entries Entry Step)
open Hydra.Protocol.Placement.Upload (Page position_push)
open Server (entry position lookup)
open Relation (ReflTransGen)
open Hydra.WP Std.WP Lean.Order
open scoped Hydra.WP

variable {policy : Policy} {token : String} {now : Nat} {table next : Entries}

/-- A successful operation starts a generation exactly at Begin's key. -/
public def Edit.allocates (token : String) : Edit α → Prop
  | .begin key .. => token = key
  | _ => False

/-- A serialized table change within the tracked generation. The
idle sweep commits on failure, including a failed Begin on this key.
Success here concerns the table operation only, before sending a reply. -/
public inductive Edit.Change (policy : Policy) (token : String) : Entries → Entries → Prop where
  /-- Keep only the sweep when the operation fails. -/
  | failed {α} (op : Edit α) {table now cause}
      (error : op.run policy now (Lifetime.sweep table now policy.idleMs) = .error cause) :
      Change policy token table (Lifetime.sweep table now policy.idleMs)
  /-- Commit a successful edit other than allocation at the watched key. -/
  | accepted {α} (op : Edit α) {table now result next}
      (ok : op.run policy now (Lifetime.sweep table now policy.idleMs) = .ok (result, next))
      (same : ¬ op.allocates token) : Change policy token table next

/-- When the later entry is still receiving, the header survives and
every previously stored page is still present. -/
public def Edit.Keeps (prior later : Option Entry) : Prop :=
  ∀ h t b n ps, later = some ⟨h, t, .receiving b n ps⟩ →
    ∃ t₀ b₀ n₀ ps₀, prior = some ⟨h, t₀, .receiving b₀ n₀ ps₀⟩ ∧
      ∀ page ∈ ps₀, page ∈ ps

/-- The stored pages have consecutive positions, account for the cursor
and contain no empty request batches. -/
public def Edit.Aligned (limit n : Nat) (ps : Array Page) : Prop :=
  n ≤ limit ∧ ∃ parts, ps.toList = Hydra.Protocol.Placement.Upload.position parts ∧
    n = parts.flatten.length ∧ ∀ rows ∈ parts, 0 < rows.length

private theorem extend {limit n : Nat} {ps : Array Page} {rows : Array Snapshot.Request}
    (positive : ¬ rows.isEmpty = true) (bound : n + rows.size ≤ limit) (aligned : Edit.Aligned limit n ps) :
    Edit.Aligned limit (n + rows.size) (ps.push ⟨n, rows.toList⟩) := by
  obtain ⟨_, parts, ordered, rfl, nonempty⟩ := aligned
  refine ⟨bound, parts ++ [rows.toList], by rw [Array.toList_push, ordered, position_push], by simp, fun part mem => ?_⟩
  rcases List.mem_append.mp mem with old | last
  · exact nonempty part old
  · obtain rfl := List.mem_singleton.mp last; exact List.length_pos_iff.mpr (by simpa [Array.isEmpty_iff] using positive)

private def Edit.Extends (prior later : Option Entry) : Prop :=
  ∀ h t b n ps, later = some ⟨h, t, .receiving b n ps⟩ →
    ∃ t₀ b₀ n₀ ps₀, prior = some ⟨h, t₀, .receiving b₀ n₀ ps₀⟩ ∧
      (∀ page ∈ ps₀, page ∈ ps) ∧
      (Edit.Aligned h.requestCount n₀ ps₀ → Edit.Aligned h.requestCount n ps)

private theorem same_entry {e : Option Entry} : Edit.Extends e e :=
  fun _ _ _ _ _ eq => ⟨_, _, _, _, eq, fun _ hp => hp, id⟩

private theorem kept_sweep (table : Entries) (token : String) (now idle : Nat) :
    Edit.Extends table[token]? (Lifetime.sweep table now idle)[token]? := by
  rw [Lifetime.lookup_sweep]; intro h t b n ps found
  cases e : table[token]? <;> simp only [e, Option.filter] at found
  · cases found
  · split at found <;> [exact same_entry _ _ _ _ _ found; cases found]

private theorem Edit.Extends.trans {a b c : Option Entry}
    (left : Edit.Extends a b) (right : Edit.Extends b c) : Edit.Extends a c := fun h t cost n ps found =>
  let ⟨_, _, _, _, prior, later, grow⟩ := right h t cost n ps found
  let ⟨_, _, _, _, first, earlier, along⟩ := left _ _ _ _ _ prior
  ⟨_, _, _, _, first, fun p hp => later p (earlier p hp), grow ∘ along⟩

private theorem close_keeps {now extent : Nat} {old updated : Entry} {action}
    (ok : Lifetime.finish now extent old = .ok (action, updated)) :
    Edit.Extends (some old) (some updated) := by
  rintro h t b n ps ⟨⟩; rcases old with ⟨_, _, phase⟩
  cases phase <;> simp [Lifetime.finish] at ok <;> split_ifs at ok <;> simp_all

private theorem return_keeps {now : Nat} {old updated : Entry} {outcome}
    (ok : Lifetime.complete now old outcome = .ok updated) :
    Edit.Extends (some old) (some updated) := by
  rintro h t b n ps ⟨⟩; rcases old with ⟨_, _, phase⟩; cases phase <;> simp [Lifetime.complete] at ok

private theorem inserted {key : String} {old updated : Entry}
    (found : table[key]? = some old) (step : Step (some old) (some updated))
    (keeps : Edit.Extends (some old) (some updated)) :
    ReflTransGen Step table[token]? (table.insert key updated)[token]? ∧
      Edit.Extends table[token]? (table.insert key updated)[token]? := by
  by_cases equal : token = key
  · subst token; rw [Std.HashMap.getElem?_insert_self, found]; exact ⟨.single step, keeps⟩
  · simp [Std.HashMap.getElem?_insert, Ne.symm equal]; exact ⟨.refl, same_entry⟩

@[local spec low]
private theorem call_Except {ε α : Type} (x : Except ε α) (post : α → Prop) (eposts : ε → Prop) :
    Triple x ((∀ a, x = .ok a → post a) ∧ (∀ e, x = .error e → eposts e)) post eposts := by
  refine Triple.intro fun ⟨hok, herr⟩ => ?_
  simp only [WP.wp, WP.trans, PredTrans.apply_mk, pushExcept]
  cases hx : x with | ok a => exact hok a hx | error e => exact herr e hx

private theorem of_except_ok {ε α : Type} {x : Except ε α} {a : α} {P : Prop}
    (h : x = .ok a) (ht : Triple x True (fun r => r = a → P) (fun _ => True)) : P := by
  have hwp := ht.le_wp trivial; rw [h] at hwp
  simp only [WP.wp, WP.trans, PredTrans.apply_mk, pushExcept] at hwp; exact hwp trivial

section
set_option experimental.vcgen true

private theorem begin_run_ok {key : String} {header : Hydra.Protocol.Placement.Upload.Header}
    {bytes : Nat} {reply : hydra_scheduler_v1.UploadAck}
    (ok : (Edit.begin key header bytes).run policy now table = .ok (reply, next)) :
    reply = Server.ack key header 0 header.requestCount ∧
      next = table.insert key ⟨header, now, .receiving bytes 0 #[]⟩ := by
  apply of_except_ok ok; unfold Edit.run; vcgen; simp_all; grind

private theorem close_run_ok {wire : hydra_scheduler_v1.UploadPosition} {header : Hydra.Protocol.Placement.Upload.Header}
    {action : Lifetime.Close} (ok : (Edit.close wire).run policy now table = .ok ((header, action), next)) :
    ∃ old updated pos, table[wire.upload_id]? = some old ∧ position wire.position = .ok pos ∧
      Lifetime.finish now pos old = .ok (action, updated) ∧
      header = old.header ∧ next = table.insert wire.upload_id updated := by
  apply of_except_ok ok; unfold Edit.run entry; vcgen; simp_all

private theorem publish_run_ok {result stored : Lifetime.Outcome}
    (ok : (Edit.publish token result).run policy now table = .ok (stored, next)) :
    ∃ old finished, table[token]? = some old ∧ Lifetime.complete now old result = .ok finished ∧
      stored = result ∧ next = table.insert token finished := by
  apply of_except_ok ok; unfold Edit.run entry; vcgen; simp_all

private theorem release_run_ok {reply : hydra_scheduler_v1.UploadAck}
    (ok : (Edit.release token).run policy now table = .ok (reply, next)) :
    ∃ old, table[token]? = some old ∧ Lifetime.release old = .ok () ∧
      reply = Server.ack token old.header 0 0 ∧ next = table.erase token := by
  apply of_except_ok ok; unfold Edit.run entry; vcgen; simp_all

private theorem read_run_ok {wire : hydra_scheduler_v1.UploadPosition} {view : Server.View}
    (ok : (Edit.read wire).run policy now table = .ok (view, next)) :
    ∃ header touched rows pos, table[wire.upload_id]? = some ⟨header, touched, .finished (.ok rows)⟩ ∧
      position wire.position = .ok pos ∧ pos ≤ rows.size ∧
      view = (header, rows, pos) ∧ next = table.insert wire.upload_id ⟨header, now, .finished (.ok rows)⟩ := by
  apply of_except_ok ok; unfold Edit.run lookup entry; vcgen
  cases ‹Entry› with | mk h t ph => cases ph <;> simp_all

private theorem append_run_ok {wire : hydra_scheduler_v1.UploadInputPage} {bytes : Nat}
    {reply : hydra_scheduler_v1.UploadAck}
    (ok : (Edit.append wire bytes).run policy now table = .ok (reply, next)) :
    ∃ header touched charged cur pages pos requests,
      table[wire.upload_id]? = some ⟨header, touched, .receiving charged cur pages⟩ ∧
      position wire.offset = .ok pos ∧ Grpc.decodeRequestBatch header.resources wire.requests = .ok requests ∧
      ¬ requests.isEmpty = true ∧
      ((pos < cur ∧ next = table.insert wire.upload_id ⟨header, now, .receiving charged cur pages⟩ ∧
          (pages.find? (·.offset == pos)).any (fun prior => decide (prior = ⟨pos, requests.toList⟩)) = true) ∨
       (pos = cur ∧ pos + requests.size ≤ header.requestCount ∧
          next = table.insert wire.upload_id ⟨header, now, .receiving (charged + bytes)
            (pos + requests.size) (pages.push ⟨pos, requests.toList⟩)⟩)) := by
  apply of_except_ok ok; unfold Edit.run entry; vcgen <;> simp_all [Except.mapError]
  all_goals cases ‹Entry› with | mk h t ph =>
    cases ph <;> simp_all
    cases hdec : Grpc.decodeRequestBatch h.resources wire.requests <;> simp_all
    first | exact .inl ‹_› | exact ⟨by omega, by grind⟩

end

private theorem accepted_step {op : Edit α} {result : α}
    (ok : op.run policy now table = .ok (result, next)) (same : ¬ op.allocates token) :
    ReflTransGen Step table[token]? next[token]? ∧ Edit.Extends table[token]? next[token]? := by
  cases op with
  | begin key _ _ =>
    change token ≠ key at same; obtain ⟨_, rfl⟩ := begin_run_ok ok
    simp [Std.HashMap.getElem?_insert, Ne.symm same]; exact ⟨.refl, same_entry⟩
  | close _ => obtain ⟨_, _, _, found, _, close, _, rfl⟩ := close_run_ok ok; exact inserted found (.close close) (close_keeps close)
  | publish _ _ => obtain ⟨_, _, found, complete, _, rfl⟩ := publish_run_ok ok; exact inserted found (.returned complete) (return_keeps complete)
  | release key =>
    obtain ⟨_, found, released, _, rfl⟩ := release_run_ok ok
    by_cases eq : token = key
    · subst token; rw [found, Std.HashMap.getElem?_erase_self]; exact ⟨.single (.released released), by simp [Edit.Extends]⟩
    · simp [Std.HashMap.getElem?_erase, Ne.symm eq]; exact ⟨.refl, same_entry⟩
  | read _ => obtain ⟨_, _, _, _, found, _, _, _, rfl⟩ := read_run_ok ok; exact inserted found .read (by simp [Edit.Extends])
  | append _ _ =>
    obtain ⟨_, _, _, _, _, _, _, found, _, _, nonempty, hbr⟩ := append_run_ok ok
    rcases hbr with ⟨_, rfl, _⟩ | ⟨rfl, bound, rfl⟩
    · exact inserted found .append fun _ _ _ _ _ hf => by cases hf; exact ⟨_, _, _, _, rfl, fun _ h => h, id⟩
    · exact inserted found .append fun _ _ _ _ _ hf => by cases hf; exact ⟨_, _, _, _, rfl, fun _ h => by simp [h], extend nonempty bound⟩

private theorem Edit.history_both (history : ReflTransGen (Change policy token) table next) :
    ReflTransGen Step table[token]? next[token]? ∧ Edit.Extends table[token]? next[token]? := by
  induction history with
  | refl => exact ⟨.refl, same_entry⟩
  | tail _ change ih => cases change with
    | failed => exact ⟨ih.1.trans (Lifetime.sweep_steps ..), ih.2.trans (kept_sweep _ _ _ _)⟩
    | accepted _ ok same => have s := accepted_step ok same
                            exact ⟨(ih.1.trans (Lifetime.sweep_steps ..)).trans s.1, (ih.2.trans (kept_sweep _ _ _ _)).trans s.2⟩

/-- Every intervening edit projects to the lifetime relation. In particular
a lost reply does not erase either the sweep or the successful edit. -/
public theorem Edit.history_steps (history : ReflTransGen (Change policy token) table next) :
    ReflTransGen Step table[token]? next[token]? :=
  (Edit.history_both history).1

/-- Matched pages survive so long as the generation is still receiving. -/
public theorem Edit.history_keeps (history : ReflTransGen (Change policy token) table next) :
    Edit.Keeps table[token]? next[token]? := fun h t b n ps found =>
  let ⟨_, _, _, _, old, kept, _⟩ := (Edit.history_both history).2 h t b n ps found
  ⟨_, _, _, _, old, kept⟩

/-- The receiver cursor accounts for exactly the stored rows across all
intervening commits in one generation, including replay and idle sweeps. -/
public theorem Edit.history_aligned {header h : Hydra.Protocol.Placement.Upload.Header}
    {start bytes t b n : Nat} {ps : Array Page}
    (initial : table[token]? = some ⟨header, start, .receiving bytes 0 #[]⟩)
    (history : ReflTransGen (Change policy token) table next)
    (found : next[token]? = some ⟨h, t, .receiving b n ps⟩) :
    h = header ∧ Edit.Aligned h.requestCount n ps := by
  obtain ⟨_, _, _, _, old, _, grow⟩ := (Edit.history_both history).2 _ _ _ _ _ found
  rw [initial] at old; cases old; exact ⟨rfl, grow ⟨Nat.zero_le _, [], rfl, rfl, by simp⟩⟩

end Hydra.Scheduler.Grpc.Upload
