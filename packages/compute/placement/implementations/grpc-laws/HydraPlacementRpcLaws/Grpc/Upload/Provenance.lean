module

public import HydraPlacementRpc.Grpc.Upload.Server
public import HydraPlacementRpcLaws.Grpc.Upload.Trace
import HydraFoundationProof.WP
import all HydraPlacement.Snapshot
import all HydraPlacementRpc.Grpc.Upload.Lifetime
import all HydraPlacementRpc.Grpc.Upload.Server
import all HydraPlacementRpc.Grpc.Upload.Table
import all HydraPlacementRpcLaws.Grpc.Upload.Delivery
import all HydraPlacementRpcLaws.Grpc.Upload.Trace

/-! What a successful handler can supply for one handle generation.
A copied page can still be returned after another call deletes the handle. -/

namespace Hydra.Scheduler.Grpc.Upload.Server

open Hydra.Protocol
open Hydra.Protocol.Placement.Upload (Header Page assemble)
open Read (World)
open Lifetime (Entries Entry Step)
open hydra_scheduler_v1 (UploadPosition UploadAck)
open _root_.Grpc (Status)

section
set_option experimental.vcgen true
open scoped Hydra.WP

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Hydra.WP.World}
    (h : (Pure.pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Hydra.WP.Triple.of_ok h
  vcgen
  all_goals assumption

private theorem eio_toBaseIO_bind {ε α β : Type} (x : EIO ε α) (k : Except ε α → IO β)
    (u : Hydra.WP.World) :
    (liftM (m := BaseIO) x.toBaseIO >>= k) u =
      match x u with
      | .ok a w => k (.ok a) w
      | .error e w => k (.error e) w := by
  have hlift : ∀ {γ : Type} (b : BaseIO γ) (s : Hydra.WP.World),
      (liftM (m := BaseIO) b : IO γ) s = .ok (b s).val (b s).state := by
    intro γ b s
    apply Hydra.WP.Triple.ok_of
    vcgen
    all_goals (cases hbs : b s; simp_all)
  rw [Hydra.WP.EIO.bind_of_ok k (hlift x.toBaseIO u)]
  cases hx : x u with
  | ok a w => rw [Hydra.WP.EIO.toBaseIO_eq_ok.mpr hx]
  | error e w => rw [Hydra.WP.EIO.toBaseIO_eq_error.mpr hx]

end

variable {planner : Planner} {header : Header} {pages : Array Page}
  {snapshot : Snapshot} {plan : Snapshot.Plan} {rows : Array ByteArray}
  {before after : World} {budget : Nat}

/-- Successful solving comprises the actual planner call on the assembled
snapshot, whole-plan validation and exact retained encoding within budget. -/
public theorem solve_ok
    (ok : solve planner budget header pages before = .ok (.ok rows) after) :
    ∃ snapshot plan, assemble header pages.toList = some snapshot ∧
      planner snapshot before = .ok (.ok plan) after ∧
      snapshot.validate plan = .ok () ∧ rows = Delivery.encodeRows plan ∧
      rows.foldl (fun size row => size + row.size) 0 ≤ budget := by
  unfold solve at ok
  cases h : assemble header pages.toList with
  | none => simp only [h] at ok; cases (eio_pure_ok ok).1
  | some s =>
    cases valid : s.validate ⟨s.id, #[]⟩ with
    | error => simp only [h, valid] at ok; cases (eio_pure_ok ok).1
    | ok =>
      simp only [h, valid] at ok
      rw [eio_toBaseIO_bind] at ok
      cases heard : planner s before with
      | error =>
        rw [heard] at ok
        dsimp only at ok
        cases (eio_pure_ok ok).1
      | ok answer =>
        rw [heard] at ok
        dsimp only at ok
        cases answer with
        | error => cases (eio_pure_ok ok).1
        | ok candidate =>
          cases checked : s.validate candidate with
          | error =>
            simp [checked, bind, Except.bind, Except.mapError] at ok
            cases (eio_pure_ok ok).1
          | ok u =>
            cases u
            by_cases bound : (Delivery.encodeRows candidate).foldl
                (fun size row => size + row.size) 0 > budget
            · simp [checked, bind, Except.bind, Except.mapError, bound] at ok
              cases (eio_pure_ok ok).1
            · simp [checked, bind, Except.bind, Except.mapError, bound] at ok
              obtain ⟨hs, rfl⟩ := eio_pure_ok ok
              cases hs
              exact ⟨s, candidate, rfl, heard, checked, rfl, Nat.le_of_not_gt bound⟩

variable {token : String} {now offset : Nat} {entries next : Entries} {view : View}

/-- A successful lookup copies precisely the entry at the requested key
and refreshes that same result before releasing the mutex. -/
public theorem lookup_ok (ok : lookup ⟨token, toString offset⟩ now entries = .ok (view, next)) :
    ∃ header touched rows,
      entries[token]? = some ⟨header, touched, .finished (.ok rows)⟩ ∧
      offset ≤ rows.size ∧ view = (header, rows, offset) ∧
      next = entries.insert token ⟨header, now, .finished (.ok rows)⟩ := by
  unfold lookup at ok
  cases found : entries[token]? with
  | none => simp [entry, found, bind, Except.bind] at ok
  | some e =>
    rcases e with ⟨h, touched, phase⟩
    have get : entry entries token = .ok ⟨h, touched, phase⟩ := by simp [entry, found]; rfl
    cases pos : position (toString offset) with
    | error => simp only [get, pos, bind, Except.bind] at ok; cases ok
    | ok index =>
      have eq : index = offset := by
        unfold position at pos
        split at pos
        · split at pos
          · rename_i matchPos
            cases pos
            exact Nat.repr_injective (beq_iff_eq.mp matchPos)
          · cases pos
        · cases pos
      subst index
      simp only [get, pos, bind, Except.bind] at ok
      cases phase with
      | receiving | planning => cases ok
      | finished result =>
        cases result with
        | error => cases ok
        | ok data =>
          dsimp only at ok
          split at ok
          · cases ok
            exact ⟨h, touched, data, rfl, by assumption, rfl, rfl⟩
          · cases ok

variable {completed idle : Nat}
  {range : UploadAck} {encoded payload : ByteArray} {limit : Nat}

/-- Across any edits from one completion, a successful lookup after
the current sweep sees exactly the completed result. Its new timestamp
is committed even if later response packing fails. -/
public theorem lookup_stable
    (history : Relation.ReflTransGen Step
      (some ⟨header, completed, .finished (.ok rows)⟩) entries[token]?)
    (ok : lookup ⟨token, toString offset⟩ now (Lifetime.sweep entries now idle) = .ok (view, next)) :
    view = (header, rows, offset) ∧ offset ≤ rows.size ∧
      next[token]? = some ⟨header, now, .finished (.ok rows)⟩ := by
  obtain ⟨h, touched, data, found, bound, copied, rfl⟩ := lookup_ok ok
  have steps := history.trans (Lifetime.sweep_steps entries token now idle)
  rw [found] at steps
  obtain ⟨same, equal⟩ := Lifetime.finished_stable steps
  change h = header at same
  subst h
  cases equal
  exact ⟨copied, bound, Std.HashMap.getElem?_insert_self⟩

/-- At the next edit, even a Read whose page failed to fit has reset the
idle interval. Expiry includes the boundary. -/
public theorem refresh_until (later timeout : Nat)
    (history : Relation.ReflTransGen Step
      (some ⟨header, completed, .finished (.ok rows)⟩) entries[token]?)
    (ok : lookup ⟨token, toString offset⟩ now (Lifetime.sweep entries now idle) = .ok (view, next)) :
    (Lifetime.sweep next later timeout)[token]? =
      if later - now < timeout then some ⟨header, now, .finished (.ok rows)⟩ else none := by
  rw [Lifetime.lookup_sweep, (lookup_stable history ok).2.2]
  simp [Option.filter, Lifetime.retain]

/-- Rendering the copy needs no assumption about the handle's lifetime
after the lookup. In particular, a later Release cannot switch the bytes. -/
public theorem render_ok
    (ok : render token limit (header, rows, offset) = .ok (range, ⟨encoded, payload⟩)) :
    range = ack token header offset rows.size ∧ encoded = range.encode ∧
      ∃ overhead, payload = Delivery.pack rows offset overhead limit := by
  unfold render at ok
  dsimp only at ok
  split at ok
  · cases ok
  · cases ok
    exact ⟨rfl, rfl, _, rfl⟩

/-- Routing and successful wire correlation for each Read of this
invocation. An edit history starts from the indicated completion and
ends just before that lookup's idle sweep. Neither surviving cleanup
nor one common interleaving of the different lookups is required. -/
public def Served (call : Read.Call) (token : String) (snapshot : Snapshot) (start : World)
    (extent : Nat) (initial : Entry) : Prop :=
  ∀ prior world, Read.Trace call token snapshot 0 start prior world →
  ∀ offset : Nat, offset < extent → offset = (prior.flatMap (·.rows.toList)).length →
  ∀ payload next range bytes,
    call "Read" (UploadPosition.encode ⟨token, toString offset⟩) world = .ok (.ok payload) next →
    Read.decode payload = .ok (range, bytes) →
    ∃ entries : Entries, ∃ now idle view updated limit encoded,
      Relation.ReflTransGen Step (some initial) entries[token]? ∧
      lookup ⟨token, toString offset⟩ now (Lifetime.sweep entries now idle) = .ok (view, updated) ∧
      render token limit view = .ok (range, ⟨encoded, bytes⟩)

/-- Successful handlers supply the byte and count facts required by the
caller-side delivery proof, including the first Read's count. -/
public theorem served_matched {call : Read.Call} {extent : Nat}
    (served : Served call token snapshot before extent
      ⟨header, completed, .finished (.ok rows)⟩) :
    Delivery.Matched call token snapshot before extent
      ⟨header, completed, .finished (.ok rows)⟩ := by
  intro prior world trace index bound cursor body last heard bytes reply decoded
  obtain ⟨table, now, idle, copy, updated, limit, encoded, edits, looked, rendered⟩ :=
    served prior world trace index bound cursor body last heard bytes reply decoded
  obtain ⟨rfl, _, _⟩ := lookup_stable edits looked
  obtain ⟨rfl, _, overhead, packed⟩ := render_ok rendered
  exact ⟨_, rows, overhead, limit, .refl, rfl, fun _ => rfl, packed⟩

/-- Correlate an acknowledged submission with the successful handler
computation behind it. The receiver's exact sealed pages must assemble
to this snapshot. A replay may cite the original computation. A zero
count must be truthful since no Read corroborates it. This compatibility
witness does not identify the physical execution or exclude token reuse. -/
public def Origin (planner : Planner) (call : Read.Call) (snapshot : Snapshot) (before : World) : Prop :=
  ∀ token extent startRead, Client.Submitted call snapshot before token extent startRead →
    ∃ incoming : Entry, ∃ started planning pages budget first last rows completed finished,
      Lifetime.finish started snapshot.requests.size incoming = .ok (.compute pages, planning) ∧
      assemble incoming.header pages.toList = some snapshot ∧
      solve planner budget incoming.header pages first = .ok (.ok rows) last ∧
      Lifetime.complete completed planning (.ok rows) = .ok finished ∧
      (extent = 0 → (ack token incoming.header 0 rows.size).total = "0") ∧
      Served call token snapshot startRead extent finished

/-- An arbitrary planner must implement the stated producer relation on
successful IO calls. Codec fidelity is needed only for validated results. -/
public theorem origin_matches {call : Read.Call} {produces : Placement.Service.Producer}
    (origin : Origin planner call snapshot before)
    (implements : ∀ first last plan, planner snapshot first = .ok (.ok plan) last →
      produces snapshot plan)
    (codec : ∀ plan, produces snapshot plan → snapshot.Valid plan → Delivery.Codec snapshot plan) :
    Client.Matches produces call snapshot before := by
  intro token extent startRead submitted
  obtain ⟨incoming, started, planning, pages, budget, first, last, rows, completed, finished,
    permit, assembled, solved, committed, count, served⟩ :=
    origin token extent startRead submitted
  obtain ⟨_, _, rfl⟩ := Lifetime.finish_compute_iff.mp permit
  obtain ⟨s, plan, original, ran, checked, rfl, _⟩ := solve_ok solved
  rw [assembled] at original
  cases original
  have produced := implements first last plan ran
  have valid := (snapshot.validate_iff plan).mp checked
  obtain ⟨id, resources, _, length⟩ := Placement.Upload.assemble_exact assembled
  have header : incoming.header = ⟨snapshot.id, snapshot.resources, snapshot.requests.size⟩ := by
    rw [id, resources, length]
  simp only [Lifetime.complete, Except.ok.injEq] at committed
  subst finished
  refine ⟨plan, completed, produced, valid.2.1, codec plan produced valid, ?_, ?_⟩
  · rw [header] at served
    exact served_matched served
  · intro empty
    have eq : (Delivery.encodeRows plan).size = 0 := Nat.repr_injective (count empty)
    simpa [Delivery.encodeRows] using eq

end Hydra.Scheduler.Grpc.Upload.Server
