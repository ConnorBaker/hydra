module

public import HydraPlacementRpc.Grpc.Upload.Read
public import HydraPlacementRpcLaws.Grpc.Upload.Response
public import HydraPlacementSession.Protocol.Placement.Service
import all HydraPlacementRpc.Grpc.Upload.Read
public import HydraFoundationProof.WP

namespace Hydra.Scheduler.Grpc.Upload.Read

open Hydra.Protocol
open hydra_scheduler_v1 (UploadAck UploadOutputPage UploadPosition)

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

private theorem done_ok {env : UploadEnv}
    (ok : (done env.snapshot extent selected env).run before = .ok (.ok plan) after) :
    ∃ pages, Trace env.call env.token env.snapshot selected.size before pages after ∧
      Response.reconstructFrom env.token env.snapshot extent selected pages = .ok plan := by
  obtain ⟨hd, rfl⟩ := Hydra.WP.EIO.pure_ok ok
  cases h : Response.complete env.snapshot extent selected with
  | error => simp [h, Except.mapError] at hd
  | ok =>
    simp [h, Except.mapError] at hd
    subst hd
    exact ⟨[], .nil, h⟩

private theorem upload_bind_ok {α β : Type} {env : UploadEnv} {x : UploadM α}
    {k : α → UploadM β} {value : β}
    (ok : ((x >>= k) env).run before = .ok (.ok value) after) :
    ∃ a middle, (x env).run before = .ok (.ok a) middle ∧ (k a env).run middle = .ok (.ok value) after := by
  obtain ⟨res, middle, hx, hk⟩ := Hydra.WP.EIO.bind_ok ok
  cases res with
  | error => cases (Hydra.WP.EIO.pure_ok hk).1
  | ok a => exact ⟨a, middle, hx, hk⟩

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
    · obtain ⟨payload, middle, received, step⟩ := upload_bind_ok ok
      obtain ⟨⟨range, bytes⟩, mid2, decoded, step⟩ := upload_bind_ok step
      cases hdec : decode payload with
      | error =>
        simp [hdec, Except.mapError, MonadExcept.ofExcept, throw, throwThe, MonadExceptOf.throw,
          pure] at decoded
        cases (Hydra.WP.EIO.pure_ok decoded).1
      | ok p =>
        simp [hdec, Except.mapError, MonadExcept.ofExcept, pure] at decoded
        obtain ⟨hp, rfl⟩ := Hydra.WP.EIO.pure_ok decoded
        cases hp
        obtain ⟨next, mid3, pushed, step⟩ := upload_bind_ok step
        cases hpush : Response.push token snapshot extent selected range
            (fun _ => Grpc.decodeSelectionBatch snapshot bytes) with
        | error =>
          simp [hpush, Except.mapError, MonadExcept.ofExcept, throw, throwThe, MonadExceptOf.throw,
            pure] at pushed
          cases (Hydra.WP.EIO.pure_ok pushed).1
        | ok n =>
          simp [hpush, Except.mapError, MonadExcept.ofExcept, pure] at pushed
          obtain ⟨hn, rfl⟩ := Hydra.WP.EIO.pure_ok pushed
          cases hn
          obtain ⟨rows, batch, accepted⟩ := Response.push_decoded hpush
          have appended := (Response.push_exact (page := ⟨range, rows⟩) accepted).2.2
          obtain ⟨tail, chain, final⟩ := ih step
          refine ⟨⟨range, rows⟩ :: tail, .cons received hdec batch ?_, ?_⟩
          · simpa [appended] using chain
          · simpa only [Response.reconstructFrom, accepted] using final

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

private theorem done_not_interrupted {env : UploadEnv} (remote : CallError err)
    (failed : (done env.snapshot extent selected env).run before = .ok (.error err) after) : False := by
  obtain ⟨hd, _⟩ := Hydra.WP.EIO.pure_ok failed
  cases remote <;> cases h : Response.complete env.snapshot extent selected <;>
    simp [h, Except.mapError] at hd

private theorem upload_bind_error {α β : Type} {env : UploadEnv} {x : UploadM α}
    {k : α → UploadM β}
    (failed : ((x >>= k) env).run before = .ok (.error err) after) :
    (x env).run before = .ok (.error err) after ∨
      ∃ a middle, (x env).run before = .ok (.ok a) middle ∧ (k a env).run middle = .ok (.error err) after := by
  obtain ⟨res, middle, hx, hk⟩ := Hydra.WP.EIO.bind_ok failed
  cases res with
  | error e =>
    obtain ⟨he, rfl⟩ := Hydra.WP.EIO.pure_ok hk
    cases he
    exact .inl hx
  | ok a => exact .inr ⟨a, middle, hx, hk⟩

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
    · rcases upload_bind_error failed with received | ⟨payload, middle, received, step⟩
      · exact .failed (by assumption) received
      · rcases upload_bind_error step with decoded | ⟨⟨range, bytes⟩, mid2, decoded, step⟩
        · cases hdec : decode payload with
          | error =>
            simp [hdec, Except.mapError, MonadExcept.ofExcept, throw, throwThe, MonadExceptOf.throw,
              pure] at decoded
            obtain ⟨hperr, _⟩ := Hydra.WP.EIO.pure_ok decoded
            cases hperr; cases remote
          | ok =>
            simp [hdec, Except.mapError, MonadExcept.ofExcept, pure] at decoded
            cases (Hydra.WP.EIO.pure_ok decoded).1
        · cases hdec : decode payload with
          | error =>
            simp [hdec, Except.mapError, MonadExcept.ofExcept, throw, throwThe, MonadExceptOf.throw,
              pure] at decoded
            cases (Hydra.WP.EIO.pure_ok decoded).1
          | ok p =>
            simp [hdec, Except.mapError, MonadExcept.ofExcept, pure] at decoded
            obtain ⟨hp, rfl⟩ := Hydra.WP.EIO.pure_ok decoded
            cases hp
            rcases upload_bind_error step with pushed | ⟨next, mid3, pushed, step⟩
            · cases hpush : Response.push token snapshot extent selected range
                  (fun _ => Grpc.decodeSelectionBatch snapshot bytes) with
              | error =>
                simp [hpush, Except.mapError, MonadExcept.ofExcept, throw, throwThe,
                  MonadExceptOf.throw, pure] at pushed
                obtain ⟨hperr, _⟩ := Hydra.WP.EIO.pure_ok pushed
                cases hperr; cases remote
              | ok =>
                simp [hpush, Except.mapError, MonadExcept.ofExcept, pure] at pushed
                cases (Hydra.WP.EIO.pure_ok pushed).1
            · cases hpush : Response.push token snapshot extent selected range
                  (fun _ => Grpc.decodeSelectionBatch snapshot bytes) with
              | error =>
                simp [hpush, Except.mapError, MonadExcept.ofExcept, throw, throwThe,
                  MonadExceptOf.throw, pure] at pushed
                cases (Hydra.WP.EIO.pure_ok pushed).1
              | ok n =>
                simp [hpush, Except.mapError, MonadExcept.ofExcept, pure] at pushed
                obtain ⟨hn, rfl⟩ := Hydra.WP.EIO.pure_ok pushed
                cases hn
                exact .next received hdec hpush (ih step)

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
