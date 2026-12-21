module

public import HydraPlacementRpc.Grpc.Upload.Read
public import HydraPlacementRpcLaws.Grpc.Upload.Response
public import HydraPlacementSession.Protocol.Placement.Service
import all HydraPlacementRpc.Grpc.Upload.Read
public import HydraFoundationProof.WP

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
  refine Triple.intro ?_
  simp only [WP.wp, WP.trans, Lean.Order.PredTrans.apply_mk]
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
  | ok res t => cases res with
    | ok a => exact h.1 a t hrun
    | error e => exact h.2.1 e t hrun

@[local spec high]
private theorem spec_ofExcept_UploadM {α : Type} (e : Except PlanError α)
    (post : α → UploadEnv → World → Prop)
    (eposts : (PlanError → World → Prop) × (IO.Error → World → Prop)) :
    Triple (MonadExcept.ofExcept e : UploadM α)
      (fun env s => (∀ a, e = .ok a → post a env s) ∧ (∀ err, e = .error err → eposts.1 err s))
      post eposts := by
  refine Triple.intro fun env s ⟨hok, herr⟩ => (spec_call_UploadM _ post eposts).le_wp env s ?_
  cases e with
  | ok a =>
    exact ⟨fun _ _ h => by change (pure _ : EIO IO.Error _) s = _ at h; simp_all [EIO.pure_ok_iff],
      fun _ _ h => by change (pure _ : EIO IO.Error _) s = _ at h; simp [EIO.pure_ok_iff] at h,
      fun _ _ h => (EIO.pure_error_absurd h).elim⟩
  | error err =>
    exact ⟨fun _ _ h => by change (pure _ : EIO IO.Error _) s = _ at h; simp [EIO.pure_ok_iff] at h,
      fun _ _ h => by change (pure _ : EIO IO.Error _) s = _ at h; simp_all [EIO.pure_ok_iff],
      fun _ _ h => (EIO.pure_error_absurd h).elim⟩

section
set_option experimental.vcgen true

private theorem done_ok {env : UploadEnv}
    (ok : (done env.snapshot extent selected env).run before = .ok (.ok plan) after) :
    ∃ pages, Trace env.call env.token env.snapshot selected.size before pages after ∧
      Response.reconstructFrom env.token env.snapshot extent selected pages = .ok plan := by
  apply Triple.of_ExceptT_ok ok
  unfold done
  vcgen
  cases h : Response.complete env.snapshot extent selected <;>
    simp_all [Except.mapError, Hydra.WP.EIO.pure_ok_iff]
  exact ⟨[], .nil, h⟩

private theorem loop_trace {fuel : Nat}
    (ok : (loop extent selected fuel { call, token, snapshot }).run before = .ok (.ok plan) after) :
    ∃ pages, Trace call token snapshot selected.size before pages after ∧
      Response.reconstructFrom token snapshot extent selected pages = .ok plan := by
  induction fuel generalizing selected before with
  | zero => exact done_ok (env := { call, token, snapshot }) ok
  | succ fuel ih =>
    rw [loop] at ok
    dsimp only at ok
    split at ok
    · exact done_ok (env := { call, token, snapshot }) ok
    · change (ReaderT.run (do
          let payload ← callMethod "Read" (UploadPosition.encode ⟨token, toString selected.size⟩)
          let (range, bytes) ← MonadExcept.ofExcept ((decode payload).mapError PlanError.invalidReply)
          let next ← MonadExcept.ofExcept
            ((Response.push token snapshot extent selected range
              (fun _ => Grpc.decodeSelectionBatch snapshot bytes)).mapError PlanError.invalidReply)
          loop extent next fuel) { call, token, snapshot }).run before = .ok (.ok plan) after at ok
      apply Triple.of_ExceptT_ok ok
      vcgen; simp_all [callMethod]
      obtain ⟨rows, batch, accepted⟩ := Response.push_decoded ‹Response.push token snapshot extent selected _ _ = .ok _›
      have appended := (Response.push_exact (page := ⟨_, rows⟩) accepted).2.2
      obtain ⟨tail, chain, final⟩ := ih ‹(loop extent _ fuel _).run _ = .ok (.ok plan) after›
      exact ⟨⟨_, rows⟩ :: tail, .cons ‹call "Read" _ before = .ok (.ok _) _› ‹decode _ = .ok _› batch
          (by simpa [appended] using chain),
        by simpa only [Response.reconstructFrom, accepted] using final⟩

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
    (Placement.caller snapshot).MTr .ready [.request snapshot, .response plan] (.accepted plan) := by
  obtain ⟨_, _, reconstructed⟩ := readPlan_trace ok
  exact Response.caller_trace reconstructed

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
  apply Triple.of_ExceptT_error failed
  unfold done
  vcgen
  cases remote <;> cases h : Response.complete env.snapshot extent selected <;>
    simp_all [Except.mapError, Hydra.WP.EIO.pure_ok_iff]

private theorem loop_interrupted {fuel : Nat} (remote : CallError err)
    (failed : (loop extent selected fuel { call, token, snapshot }).run before = .ok (.error err) after) :
    Stopped call token snapshot extent err selected before after := by
  induction fuel generalizing selected before with
  | zero => exact (done_not_interrupted (env := { call, token, snapshot }) remote failed).elim
  | succ fuel ih =>
    rw [loop] at failed
    dsimp only at failed
    split at failed
    · exact (done_not_interrupted (env := { call, token, snapshot }) remote failed).elim
    · change (ReaderT.run (do
          let payload ← callMethod "Read" (UploadPosition.encode ⟨token, toString selected.size⟩)
          let (range, bytes) ← MonadExcept.ofExcept ((decode payload).mapError PlanError.invalidReply)
          let next ← MonadExcept.ofExcept
            ((Response.push token snapshot extent selected range
              (fun _ => Grpc.decodeSelectionBatch snapshot bytes)).mapError PlanError.invalidReply)
          loop extent next fuel) { call, token, snapshot }).run before = .ok (.error err) after at failed
      apply Triple.of_ExceptT_error failed
      vcgen <;> simp_all [callMethod]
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
