import HydraPlacementRpc.Grpc.Upload.Read
import HydraPlacementRpc.Grpc.Upload.Lifetime

/-! From the server's retained encoding to the caller's observation. The
caller checks the count on every Read. An empty result has no such evidence.
The generation and successful codec assumptions are explicit. -/

namespace Hydra.Scheduler.Grpc.Upload.Delivery

open Hydra.Protocol
open Hydra.Protocol.Placement.Upload (Header)
open hydra_scheduler_v1 (UploadPosition)

/-- Encode each selection as the repeated field retained by the server. -/
def encodeRows (plan : Snapshot.Plan) : Array ByteArray :=
  plan.selected.map fun selection =>
    Proto.Wire.encodeBytes ByteArray.empty 1 (Grpc.encodeSelection selection)

private def gather (rows : Array ByteArray) (overhead limit offset : Nat)
    (acc : ByteArray) : Nat → ByteArray
  | 0 => acc
  | fuel + 1 =>
    if h : offset < rows.size then
      let row := rows[offset]
      if overhead + Grpc.fieldBytes 2 (acc.size + row.size) > limit then acc
      else gather rows overhead limit (offset + 1) (acc ++ row) fuel
    else acc

/-- The server packs complete rows up to the caller's reply envelope. -/
def pack (rows : Array ByteArray) (offset overhead limit : Nat) : ByteArray :=
  gather rows overhead limit offset ByteArray.empty (rows.size - offset)

private theorem gather_prefix (rows : Array ByteArray) (overhead limit offset : Nat)
    (acc : ByteArray) (fuel : Nat) :
    ∃ n ≤ fuel, gather rows overhead limit offset acc fuel =
      ((rows.toList.drop offset).take n).foldl (· ++ ·) acc := by
  induction fuel generalizing offset acc with
  | zero => exact ⟨0, by simp, rfl⟩
  | succ fuel ih =>
    rw [gather]
    split
    · rename_i bound
      dsimp only
      split
      · exact ⟨0, by simp, rfl⟩
      · obtain ⟨n, le, eq⟩ := ih (offset + 1) (acc ++ rows[offset])
        refine ⟨n + 1, Nat.succ_le_succ le, ?_⟩
        rw [List.drop_eq_getElem_cons (show offset < rows.toList.length by simpa using bound)]
        simpa using eq
    · exact ⟨0, by simp, rfl⟩

/-- Every packed payload is a contiguous prefix of the remaining encoded
rows, even when the next row cannot fit. -/
theorem pack_prefix (rows : Array ByteArray) (offset overhead limit : Nat) :
    ∃ n ≤ rows.size - offset, pack rows offset overhead limit =
      ((rows.toList.drop offset).take n).foldl (· ++ ·) ByteArray.empty :=
  gather_prefix rows overhead limit offset ByteArray.empty _

/-- On a contiguous portion of this producer's proposal, successful decoding
of the repeated selection field recovers the corresponding full selections.
The wire carries identifiers, so this premise is specific to the snapshot. -/
def Codec (snapshot : Snapshot) (plan : Snapshot.Plan) : Prop :=
  ∀ part : List Snapshot.Selection, part <:+: plan.selected.toList →
    ∀ decoded, Grpc.decodeSelectionBatch snapshot
      ((encodeRows ⟨plan.snapshotId, part.toArray⟩).toList.foldl (· ++ ·) ByteArray.empty) =
        .ok decoded → decoded.toList = part

/-- Correlate only successful Read replies following a decoded prefix from
this invocation. The selected bytes and first count come from a surviving entry
of the same generation at the requested cursor. The envelope may vary.
Each reply needs a compatible lookup, without reconstructing one global
interleaving of server edits. -/
def Matched (call : Read.Call) (token : String) (snapshot : Snapshot) (start : Read.World)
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
  have inside : part <:+: retained.selected.toList :=
    (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  have recovered := codec part inside rows (by
    rw [packed] at batch
    simpa only [encodeRows, Array.toList_map, List.toList_toArray, part, List.map_take,
      List.map_drop] using batch)
  have length : rows.size = n := by
    rw [← Array.length_toList, recovered, List.length_take_of_le]
    simpa [encodeRows] using bound
  rw [length]
  exact recovered

private theorem append_trace {mid : Read.World} {tail : List Response.Page}
    (left : Read.Trace call token snapshot offset before pages mid)
    (right : Read.Trace call token snapshot (offset + (pages.flatMap (·.rows.toList)).length)
      mid tail after) :
    Read.Trace call token snapshot offset before (pages ++ tail) after := by
  induction left with
  | nil => simpa using right
  | cons recv decoded batch _ ih =>
    exact .cons recv decoded batch (ih (by simpa [Nat.add_assoc] using right))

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
    have interior : pos < extent := by
      have bound := following.within_budget
      change 0 < rows.size at positive
      change pos + rows.size + tail.length ≤ extent at bound
      omega
    obtain ⟨later, stored, overhead, limit, steps, found, total, packed⟩ :=
      source prior a history pos interior cursor payload b range bytes recv decoded
    have stable := (Lifetime.finished_stable steps).2
    rw [stable] at found
    cases found
    change range = _ at echoed
    have one : Read.Trace call token snapshot pos a [⟨range, rows⟩] b :=
      .cons recv decoded batch .nil
    have more := append_trace history (by simpa [cursor] using one :
      Read.Trace call token snapshot (0 + (prior.flatMap (·.rows.toList)).length) a
        [⟨range, rows⟩] b)
    have laterSlices := (ih following more (by simp [cursor])).1
    constructor
    · intro page hp i hi
      rcases List.mem_cons.mp hp with rfl | hp
      · simp only [echoed] at hi
        have h : pos = i := Nat.repr_injective hi
        subst i
        rw [packed] at batch
        exact decode_pack codec batch
      · exact laterSlices page hp i hi
    · intro first _
      specialize total first
      rw [echoed] at total
      simpa [encodeRows] using (Nat.repr_injective
        (m := extent) (n := (encodeRows retained).size) total)

/-- Successful reads from one generation recover the producer's plan and
realize its placement exchange. Only a zero declaration needs independent
count evidence from Finish. Every nonempty trace corroborates its extent
against the length of the retained encoded array. -/
theorem delivered {produces : Placement.Service.Producer}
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
    · subst pages
      have zero : 0 = extent := aligned
      exact zero.symm.trans (empty zero.symm).symm
    · exact checked rfl h
  rw [count] at accepted
  exact ⟨Response.retained_eq accepted id faithful, Response.delivered accepted id faithful produced⟩

/-- A false zero can hide every choice of a nonempty reference result,
even on an otherwise faithful connection. No Read is made to detect it. -/
theorem false_zero (call : Read.Call) (token : String) (world : Read.World)
    (planned : snapshot.plan = .ok retained) (nonempty : retained.selected ≠ #[]) :
    let empty : Snapshot.Plan := ⟨snapshot.id, #[]⟩
    Read.readPlan call token snapshot 0 world = .ok (.ok empty) world ∧
      ¬ Placement.Service.Delivered Placement.Service.firstFit snapshot empty := by
  obtain ⟨_, observed, omitted⟩ := Placement.Service.admissible_omission planned nonempty
  refine ⟨?_, omitted⟩
  have valid := (Placement.accepted_trace observed).2
  change EST.Out.ok ((Response.complete snapshot 0 #[]).mapError PlanError.invalidReply) world = _
  simp [Response.complete, valid, Except.mapError]

end Hydra.Scheduler.Grpc.Upload.Delivery
