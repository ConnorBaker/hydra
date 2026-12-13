import HydraPlacementSession.Protocol.Placement.Service
import HydraPlacementRpc.Grpc.UploadGenerated

/-! The client consumes decoded pages without retaining a second copy of the
trace. Successful reconstruction certifies an advisory placement. Recovering
a particular solver result additionally requires the server to report one
stable result faithfully, including its extent. -/

namespace Hydra.Scheduler.Grpc.Upload.Response

open Hydra.Protocol
open hydra_scheduler_v1 (UploadAck)

/-- Ordered decoded selections. -/
abbrev Rows := Array Snapshot.Selection

/-- Range acknowledgment and successful decoding of a single Read response. -/
structure Page where
  /-- The four wire strings, before checking canonical decimal positions. -/
  range : UploadAck
  /-- In the order returned by the batch decoder. -/
  rows : Rows

/-- Check the exact handle, snapshot and canonical decimal range. -/
def checkAck (wire : UploadAck) (token snapshot : String) (offset total : Nat) : Except String Unit :=
  if wire.upload_id == token && wire.snapshot_id == snapshot &&
      wire.position == toString offset && wire.total == toString total then .ok ()
  else .error "placement upload acknowledgment changed its token, snapshot, or range"

/-- Consume one contiguous result page. Defer decoding until its header passes. -/
def push (token : String) (snapshot : Snapshot) (extent : Nat) (selected : Rows)
    (range : UploadAck) (decode : Unit → Except String Rows) : Except String Rows := do
  checkAck range token snapshot.id selected.size extent
  let rows ← decode ()
  if rows.size > 0 ∧ selected.size + rows.size ≤ extent then return selected ++ rows
  else throw "placement result has an empty page or exceeds its declared range"

/-- Accept only the exact extent and check constraints spanning multiple responses. -/
def complete (snapshot : Snapshot) (extent : Nat) (selected : Rows) : Except String Snapshot.Plan :=
  if selected.size = extent then
    let plan : Snapshot.Plan := ⟨snapshot.id, selected⟩
    match snapshot.validate plan with
    | .ok () => .ok plan
    | .error cause => .error cause
  else .error "placement result stopped before its exact extent"

/-- Continue a trace from an existing selection prefix. The live client
starts at the empty prefix and carries only this accumulator. -/
def reconstructFrom (token : String) (snapshot : Snapshot) (extent : Nat) (selected : Rows) :
    List Page → Except String Snapshot.Plan
  | [] => complete snapshot extent selected
  | page :: tail =>
    match push token snapshot extent selected page.range (fun _ => .ok page.rows) with
    | .error cause => .error cause
    | .ok next => reconstructFrom token snapshot extent next tail

/-- Interpret a finite trace of decoded reads starting at offset zero. -/
def reconstruct (token : String) (snapshot : Snapshot) (extent : Nat) (pages : List Page) :=
  reconstructFrom token snapshot extent #[] pages

/-- Every page echoes the current cursor and advances strictly. The last
cursor is the declared extent, including for a zero-length result. -/
def Contiguous (token id : String) (extent offset : Nat) : List Page → Prop
  | [] => offset = extent
  | page :: tail =>
    page.range = ⟨token, id, toString offset, toString extent⟩ ∧
    0 < page.rows.size ∧ Contiguous token id extent (offset + page.rows.size) tail

variable {token : String} {snapshot : Snapshot} {extent : Nat} {pages : List Page}
  {plan : Snapshot.Plan}

/-- One iteration per declared selection suffices for every contiguous
trace. The client can stop at the extent without an extra Read. -/
theorem Contiguous.within_budget {id : String} {offset : Nat}
    (aligned : Contiguous token id extent offset pages) : offset + pages.length ≤ extent := by
  induction pages generalizing offset with
  | nil =>
    change offset = extent at aligned
    simp [aligned]
  | cons page tail ih =>
    obtain ⟨_, progress, rest⟩ := aligned
    have bound := ih rest
    simp only [List.length_cons]
    omega

/-- A successful native step with any delayed decoder is represented by a
decoded page with exactly the same effect on the accumulator. -/
theorem push_decoded {selected next : Rows} {range : UploadAck} {decode : Unit → Except String Rows}
    (ok : push token snapshot extent selected range decode = .ok next) :
    ∃ rows, decode () = .ok rows ∧
      push token snapshot extent selected range (fun _ => .ok rows) = .ok next := by
  cases decoded : decode () with
  | error =>
    cases ack : checkAck range token snapshot.id selected.size extent <;>
      simp [push, ack, decoded, bind, Except.bind] at ok
  | ok rows =>
    refine ⟨rows, rfl, ?_⟩
    simpa only [push, decoded] using ok

/-- Each accepted decoded page advances by exactly the returned rows. -/
theorem push_exact {selected next : Rows} {page : Page}
    (ok : push token snapshot extent selected page.range (fun _ => .ok page.rows) = .ok next) :
    page.range = ⟨token, snapshot.id, toString selected.size, toString extent⟩ ∧
      0 < page.rows.size ∧ next = selected ++ page.rows := by
  unfold push at ok
  cases h : checkAck page.range token snapshot.id selected.size extent with
  | error => simp [h, bind, Except.bind] at ok
  | ok =>
    simp [h, bind, Except.bind] at ok
    unfold checkAck at h
    split at h
    · rename_i eqs
      simp only [Bool.and_eq_true, beq_iff_eq] at eqs
      obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := eqs
      refine ⟨by rw [← a, ← b, ← c, ← d], ?_⟩
      split at ok
      · rename_i bounds
        exact ⟨bounds.1, (Except.ok.inj ok).symm⟩
      · contradiction
    · contradiction

private theorem collect_exact {selected : Rows}
    (ok : reconstructFrom token snapshot extent selected pages = .ok plan) :
    Contiguous token snapshot.id extent selected.size pages ∧
    plan.selected.toList = selected.toList ++ pages.flatMap (·.rows.toList) ∧
    plan.selected.size = extent ∧ plan.snapshotId = snapshot.id ∧
    snapshot.validate plan = .ok () := by
  induction pages generalizing selected with
  | nil =>
    simp only [reconstructFrom, complete] at ok
    split at ok
    · rename_i count
      split at ok
      · rename_i valid
        cases ok
        exact ⟨count, by simp, count, rfl, valid⟩
      · contradiction
    · contradiction
  | cons page tail ih =>
    simp only [reconstructFrom] at ok
    split at ok
    · contradiction
    · rename_i next step
      obtain ⟨echoed, progress, rfl⟩ := push_exact (page := page) step
      obtain ⟨aligned, exactRows, rest⟩ := ih ok
      refine ⟨⟨echoed, progress, by simpa using aligned⟩, ?_, rest⟩
      simpa using exactRows

/-- The actual page and finalization checks preserve order, multiplicity,
canonical ranges, the full declared count and whole-plan validity. -/
theorem reconstruct_exact (ok : reconstruct token snapshot extent pages = .ok plan) :
    Contiguous token snapshot.id extent 0 pages ∧
    plan.selected.toList = pages.flatMap (·.rows.toList) ∧
    plan.selected.size = extent ∧ plan.snapshotId = snapshot.id ∧
    snapshot.validate plan = .ok () := by
  simpa using collect_exact (selected := #[]) ok

/-- Hide successful upload administration to obtain one caller observation. -/
theorem caller_trace (ok : reconstruct token snapshot extent pages = .ok plan) :
    (Placement.caller snapshot).MTr .ready [.request snapshot, .response plan] (.accepted plan) :=
  Placement.response_trace (reconstruct_exact ok).2.2.2.2

/-- Each decoded batch is the stated slice of the same retained selection
sequence. This is a provenance assumption about server, routing and codec. -/
def Slices (retained : Snapshot.Plan) (pages : List Page) : Prop :=
  ∀ page ∈ pages, ∀ offset : Nat, page.range.position = toString offset →
    page.rows.toList = (retained.selected.toList.drop offset).take page.rows.size

private theorem suffix {offset : Nat} {retained : Snapshot.Plan}
    (ordered : Contiguous token snapshot.id retained.selected.size offset pages)
    (faithful : Slices retained pages) :
    pages.flatMap (·.rows.toList) = retained.selected.toList.drop offset := by
  induction pages generalizing offset with
  | nil =>
    change offset = retained.selected.size at ordered
    simp [ordered]
  | cons page tail ih =>
    obtain ⟨echoed, _, rest⟩ := ordered
    have current := faithful page (by simp) offset (by rw [echoed])
    have later := ih rest (fun p hp => faithful p (by simp [hp]))
    rw [List.flatMap_cons, later, current, ← List.drop_drop, List.take_append_drop]

/-- With a truthful extent and faithful slices, acceptance recovers the
retained plan even if it is empty. Validation alone permits omissions. -/
theorem retained_eq {retained : Snapshot.Plan}
    (ok : reconstruct token snapshot retained.selected.size pages = .ok plan)
    (same : retained.snapshotId = snapshot.id) (faithful : Slices retained pages) :
    plan = retained := by
  obtain ⟨ordered, rows, _, name, _⟩ := reconstruct_exact ok
  have eq : plan.selected = retained.selected := by
    apply Array.toList_inj.mp
    rw [rows, suffix ordered faithful, List.drop_zero]
  cases plan
  cases retained
  simp_all

/-- Under the retained-result premises, a solver observation of the original
snapshot yields a successful placement service exchange. This implication
does not authenticate the peer or identify the solver by snapshot ID. -/
theorem delivered {retained : Snapshot.Plan} {produces : Placement.Service.Producer}
    (ok : reconstruct token snapshot retained.selected.size pages = .ok plan)
    (same : retained.snapshotId = snapshot.id) (faithful : Slices retained pages)
    (produced : produces snapshot retained) :
    Placement.Service.Delivered produces snapshot plan := by
  apply (Placement.Service.exchange_iff produces snapshot plan).mpr
  exact ⟨(retained_eq ok same faithful).symm ▸ produced,
    (Placement.accepted_in_model (caller_trace ok)).2⟩

end Hydra.Scheduler.Grpc.Upload.Response
