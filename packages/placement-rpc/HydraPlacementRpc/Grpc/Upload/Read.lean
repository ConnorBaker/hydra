import HydraPlacementRpc.Grpc
import HydraPlacementRpc.Grpc.Upload.Response

/-! Read the acknowledged result of a positional upload. The trace witnesses
are logical only. The running client keeps just its accumulated selections.
The call supplied by the adapter owns deadlines and transport errors. -/

namespace Hydra.Scheduler.Grpc.Upload.Read

open Hydra.Protocol
open hydra_scheduler_v1 (UploadAck UploadOutputPage UploadPosition)
open Proto.Wire (WireType)

/-- One unary call at the configured endpoint. -/
abbrev Call := String → ByteArray → IO (Except PlanError ByteArray)

/-- Token threaded by the Lean IO semantics. -/
abbrev World := ST.Internal.Void IO.RealWorld

private def text : WireType × Bool := (.lengthDelimited, true)
private def nested : WireType × Bool := (.lengthDelimited, false)

/-- Decode the returned range and leave its selection payload untouched
until the range has been checked against the caller's cursor. -/
def decode (payload : ByteArray) : Except String (UploadAck × ByteArray) := do
  Grpc.checkFields payload #[nested, nested]
  let page ← UploadOutputPage.decode payload
  Grpc.checkFields page.range #[text, text, text, text]
  let range ← UploadAck.decode page.range
  return (range, page.selected)

private def done (snapshot : Snapshot) (extent : Nat) (selected : Response.Rows) :
    IO (Except PlanError Snapshot.Plan) :=
  pure ((Response.complete snapshot extent selected).mapError PlanError.invalidReply)

private def loop (call : Call) (token : String) (snapshot : Snapshot) (extent : Nat)
    (selected : Response.Rows) : Nat → IO (Except PlanError Snapshot.Plan)
  | 0 => done snapshot extent selected
  | fuel + 1 =>
    if selected.size = extent then done snapshot extent selected
    else do
      let request : UploadPosition := ⟨token, toString selected.size⟩
      match ← call "Read" request.encode with
      | .error err => return .error err
      | .ok payload =>
        match decode payload with
        | .error cause => return .error (.invalidReply cause)
        | .ok (range, bytes) =>
          match Response.push token snapshot extent selected range
              (fun _ => Grpc.decodeSelectionBatch snapshot bytes) with
          | .error cause => return .error (.invalidReply cause)
          | .ok next => loop call token snapshot extent next fuel

/-- Read at most one page per declared selection, starting from zero. -/
def readPlan (call : Call) (token : String) (snapshot : Snapshot) (extent : Nat) :
    IO (Except PlanError Snapshot.Plan) :=
  loop call token snapshot extent #[] extent

/-- A chain of actual unary calls on IO tokens, with each requested offset
determined by the preceding decoded rows. No server provenance is assumed. -/
inductive Trace (call : Call) (token : String) (snapshot : Snapshot) :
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

private theorem bind_ok {α β : Type} {action : IO α} {k : α → IO β} {result : β}
    (ok : (action >>= k : IO β) before = .ok result after) :
    ∃ value middle, action before = .ok value middle ∧ k value middle = .ok result after := by
  change EST.bind action k before = _ at ok
  unfold EST.bind at ok
  split at ok
  · exact ⟨_, _, by assumption, ok⟩
  · contradiction

private theorem done_ok (ok : done snapshot extent selected before = .ok (.ok plan) after) :
    ∃ pages, Trace call token snapshot selected.size before pages after ∧
      Response.reconstructFrom token snapshot extent selected pages = .ok plan := by
  change EST.Out.ok ((Response.complete snapshot extent selected).mapError PlanError.invalidReply)
    before = EST.Out.ok (.ok plan) after at ok
  cases h : Response.complete snapshot extent selected with
  | error => simp [h, Except.mapError] at ok
  | ok =>
    simp [h, Except.mapError] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact ⟨[], .nil, h⟩

private theorem error_ne_ok (err : PlanError) :
    (pure (.error err) : IO (Except PlanError Snapshot.Plan)) before ≠ .ok (.ok plan) after := by
  intro eq
  cases eq

private theorem loop_trace {fuel : Nat}
    (ok : loop call token snapshot extent selected fuel before = .ok (.ok plan) after) :
    ∃ pages, Trace call token snapshot selected.size before pages after ∧
      Response.reconstructFrom token snapshot extent selected pages = .ok plan := by
  induction fuel generalizing selected before with
  | zero => exact done_ok ok
  | succ fuel ih =>
    rw [loop] at ok
    split at ok
    · exact done_ok ok
    · obtain ⟨result, middle, received, step⟩ := bind_ok ok
      cases result with
      | error err => exact False.elim (error_ne_ok err step)
      | ok payload =>
        cases decoded : decode payload with
        | error cause =>
          simp only [decoded] at step
          exact False.elim (error_ne_ok (.invalidReply cause) step)
        | ok pair =>
          obtain ⟨range, bytes⟩ := pair
          cases pushed : Response.push token snapshot extent selected range
              (fun _ => Grpc.decodeSelectionBatch snapshot bytes) with
          | error cause =>
            simp only [decoded, pushed] at step
            exact False.elim (error_ne_ok (.invalidReply cause) step)
          | ok next =>
            simp only [decoded, pushed] at step
            obtain ⟨rows, batch, accepted⟩ := Response.push_decoded pushed
            have appended := (Response.push_exact (page := ⟨range, rows⟩) accepted).2.2
            obtain ⟨tail, chain, final⟩ := ih step
            refine ⟨⟨range, rows⟩ :: tail, .cons received decoded batch ?_, ?_⟩
            · simpa [appended] using chain
            · simpa only [Response.reconstructFrom, accepted] using final

/-- A successful live loop supplies an uninterrupted IO chain of Read
replies that reconstructs the returned plan. The proof starts immediately
after Finish with the acknowledged extent. -/
theorem readPlan_trace (ok : readPlan call token snapshot extent before = .ok (.ok plan) after) :
    ∃ pages, Trace call token snapshot 0 before pages after ∧
      Response.reconstruct token snapshot extent pages = .ok plan :=
  loop_trace (selected := #[]) (fuel := extent) ok

/-- At the advisory boundary the completed reads certify a validated
response to this snapshot, independently of producer provenance. -/
theorem caller_trace (ok : readPlan call token snapshot extent before = .ok (.ok plan) after) :
    (Placement.caller snapshot).MTr .ready [.request snapshot, .response plan] (.accepted plan) := by
  obtain ⟨_, _, reconstructed⟩ := readPlan_trace ok
  exact Response.caller_trace reconstructed

/-- Errors that can only originate from a unary invocation. -/
inductive Interrupted : PlanError → Prop where
  /-- The call returned a transport error. -/
  | transport (cause : IO.Error) : Interrupted (.transport cause)
  /-- The call returned a status error. -/
  | status (status : _root_.Grpc.Status) : Interrupted (.status status)

/-- One failed Read and the pages accepted before it. -/
inductive Stopped (call : Call) (token : String) (snapshot : Snapshot) (extent : Nat)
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
inductive CallError : PlanError → Prop where
  /-- The transport returned an error. -/
  | transport (cause : IO.Error) : CallError (.transport cause)
  /-- The call returned a status error. -/
  | status (status : _root_.Grpc.Status) : CallError (.status status)
  /-- The adapter rejected its input. -/
  | invalidRequest (cause : String) : CallError (.invalidRequest cause)

/-- Both interruptions are unary errors. -/
theorem Interrupted.callError (remote : Interrupted err) : CallError err := by
  cases remote <;> constructor

private theorem done_not_interrupted (remote : CallError err)
    (failed : done snapshot extent selected before = .ok (.error err) after) : False := by
  change EST.Out.ok ((Response.complete snapshot extent selected).mapError PlanError.invalidReply)
    before = EST.Out.ok (.error err) after at failed
  cases remote <;> cases h : Response.complete snapshot extent selected <;>
    simp [h, Except.mapError] at failed

private theorem loop_interrupted {fuel : Nat} (remote : CallError err)
    (failed : loop call token snapshot extent selected fuel before = .ok (.error err) after) :
    Stopped call token snapshot extent err selected before after := by
  induction fuel generalizing selected before with
  | zero => exact (done_not_interrupted remote failed).elim
  | succ fuel ih =>
    rw [loop] at failed
    split at failed
    · exact (done_not_interrupted remote failed).elim
    · obtain ⟨result, middle, received, step⟩ := bind_ok failed
      cases result with
      | error => cases step; exact .failed (by assumption) received
      | ok payload =>
        cases decoded : decode payload with
        | error => simp only [decoded] at step; cases step; cases remote
        | ok pair =>
          obtain ⟨range, bytes⟩ := pair
          cases pushed : Response.push token snapshot extent selected range
              (fun _ => Grpc.decodeSelectionBatch snapshot bytes) with
          | error => simp only [decoded, pushed] at step; cases step; cases remote
          | ok next =>
            simp only [decoded, pushed] at step
            exact .next received decoded pushed (ih step)

/-- A local adapter refusal also preserves the accepted Read prefix. -/
theorem readPlan_callError (remote : CallError err)
    (failed : readPlan call token snapshot extent before = .ok (.error err) after) :
    Stopped call token snapshot extent err #[] before after :=
  loop_interrupted (selected := #[]) (fuel := extent) remote failed

/-- Neither decoding a page nor validating the final plan can fabricate a
transport cut or status returned by the unary adapter. -/
theorem readPlan_interrupted (remote : Interrupted err)
    (failed : readPlan call token snapshot extent before = .ok (.error err) after) :
    Stopped call token snapshot extent err #[] before after :=
  readPlan_callError remote.callError failed

end Hydra.Scheduler.Grpc.Upload.Read
