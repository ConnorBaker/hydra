module

public import HydraPlacementRpcLaws.Grpc.Upload.Session
public import HydraPlacementRpcLaws.Grpc.Upload.Provenance
import all HydraPlacementRpcLaws.Grpc.Upload.Trace

namespace Hydra.Scheduler.Grpc.Upload.Server

open Proto.Wire (encodeVarint encodeString)
open Hydra.Protocol.Placement.Upload (Header)
open hydra_scheduler_v1 (UploadAck)

private theorem varint_grows (acc : ByteArray) (n : UInt64) :
    acc.size < (encodeVarint acc n).size := by
  fun_induction encodeVarint <;> simp_all only [ByteArray.size_push] <;> omega

private theorem varint_mono {a b : ByteArray} {x y : UInt64}
    (h : a.size ≤ b.size) (le : x.toNat ≤ y.toNat) :
    (encodeVarint a x).size ≤ (encodeVarint b y).size := by
  fun_induction encodeVarint a x generalizing b y
  · exact Nat.le_trans (by simpa using h : _ ≤ b.size + 1)
      (varint_grows b y)
  · rename_i _ _ _ hx ih
    conv_rhs => rw [encodeVarint]
    split
    · rename_i less
      exact (hx (UInt64.lt_iff_toNat_lt.mpr (le.trans_lt (UInt64.lt_iff_toNat_lt.mp less)))).elim
    · apply ih
      · simpa using h
      · simp only [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
        exact Nat.div_le_div_right le

private theorem decimal_bytes (n : Nat) : n.repr.utf8ByteSize = n.repr.length := by
  have digit : ∀ i : Fin 10, i.val.digitChar.utf8Size = 1 := by decide +kernel
  by_cases small : n < 10
  · rw [Nat.repr_of_lt small]
    simpa using digit ⟨n, small⟩
  · rw [Nat.repr_of_ge (Nat.le_of_not_gt small)]
    have one : (n % 10).digitChar.utf8Size = 1 := digit ⟨_, Nat.mod_lt n (by decide)⟩
    simp [one, decimal_bytes (n / 10)]
termination_by n
decreasing_by omega

private theorem repr_mono {x y : Nat} (le : x ≤ y) : x.repr.toUTF8.size ≤ y.repr.toUTF8.size := by
  change x.repr.utf8ByteSize ≤ y.repr.utf8ByteSize
  rw [decimal_bytes, decimal_bytes, Nat.length_repr_le_iff Nat.length_repr_pos]
  exact le.trans_lt ((Nat.length_repr_le_iff Nat.length_repr_pos).mp (Nat.le_refl _))

private theorem cast_mono {a b : Nat} (le : a ≤ b) (small : b < UInt64.size) :
    a.toUInt64.toNat ≤ b.toUInt64.toNat := by
  change a % UInt64.size ≤ b % UInt64.size
  rwa [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (le.trans_lt small)]

private theorem decimal_field {a b : ByteArray} {x y : Nat} (pos : Nat)
    (h : a.size ≤ b.size) (le : x ≤ y) (small : y.repr.toUTF8.size < UInt64.size) :
    (encodeString a pos x.repr).size ≤ (encodeString b pos y.repr).size := by
  simp only [encodeString, Bytes.Pool.pushBytes, ByteArray.size_append]
  exact Nat.add_le_add (varint_mono (varint_mono h (le_refl _))
    (cast_mono (repr_mono le) small)) (repr_mono le)

private theorem ack_size_mono {token : String} {header : Header} {x y : Nat}
    (p : x ≤ header.requestCount) (q : y ≤ header.requestCount)
    (small : header.requestCount.repr.toUTF8.size < UInt64.size) :
    (ack token header x y).encode.size ≤
      (ack token header header.requestCount header.requestCount).encode.size := by
  simp only [ack, UploadAck.encode, Nat.toString_eq_repr,
    String.isEmpty_eq_false_iff.mpr Nat.repr_ne_empty, Bool.not_false, ite_true, Id.run]
  split <;> split <;> exact decimal_field 4 (decimal_field 3 (le_refl _) p small) q small

/-- The final cursor acknowledgment covers every in-range acknowledgment
on this upload, including Finish and Release. -/
public theorem ack_fits {token : String} {header : Header} {x y limit : Nat}
    (native : limit < UInt64.size)
    (ok : (ack token header header.requestCount header.requestCount).encode.size ≤ limit)
    (p : x ≤ header.requestCount) (q : y ≤ header.requestCount) :
    (ack token header x y).encode.size ≤ limit := by
  refine (ack_size_mono p q ?_).trans ok
  have bound := ok.trans_lt native
  simp only [ack, UploadAck.encode, Nat.toString_eq_repr,
    String.isEmpty_eq_false_iff.mpr Nat.repr_ne_empty, Bool.not_false, ite_true, Id.run] at bound
  split at bound <;> split at bound <;>
    simp only [pure, encodeString, Bytes.Pool.pushBytes, ByteArray.size_append] at bound <;>
    omega

/-- A validated solve cannot select more than the declared number of
requests. The bound also applies to replays of these retained rows. -/
public theorem solve_extent {header : Header} {pages : Array Hydra.Protocol.Placement.Upload.Page}
    {planner : Planner} {budget : Nat} {a b : Read.World} {rows : Array ByteArray}
    (ok : solve planner budget header pages a = .ok (.ok rows) b) :
    rows.size ≤ header.requestCount := by
  obtain ⟨snapshot, plan, assembled, _, valid, rfl, _⟩ := solve_ok ok
  obtain ⟨_, _, _, size⟩ := Hydra.Protocol.Placement.Upload.assemble_exact assembled
  obtain ⟨_, unique, offered⟩ := snapshot.validate_selections plan valid
  have subset : plan.selected.toList.map Snapshot.Selection.requestId ⊆
      snapshot.requests.toList.map Snapshot.Request.id := by
    intro id member
    obtain ⟨choice, selected, rfl⟩ := List.mem_map.mp member
    obtain ⟨request, present, same, _⟩ := offered choice selected
    exact List.mem_map.mpr ⟨request, present, same⟩
  simpa [Delivery.encodeRows, size] using (unique.subperm subset).length_le

end Hydra.Scheduler.Grpc.Upload.Server

namespace Hydra.Scheduler.Grpc.Upload.Client
open Read (World Call)
variable {call : Call} {token : String} {snapshot : Snapshot} {offset extent : Nat}
  {before after : World} {parts : List (List Snapshot.Request)}

private theorem last_page
    (calls : Appends call token snapshot offset before parts after) (nonempty : parts ≠ []) :
    ∃ bytes prior, Acknowledged call "Append" bytes prior
      ⟨token, snapshot.id, toString (offset + parts.flatten.length), toString snapshot.requests.size⟩ after := by
  induction calls with
  | nil => contradiction
  | @cons pos start mid stop rows tail _ accepted more ih =>
    by_cases done : tail = []
    · subst tail
      cases more
      exact ⟨_, _, by simpa using accepted⟩
    · simpa [Nat.add_assoc] using ih done

/-- Every completed nonempty submission needs the acknowledgment at
the final cursor, regardless of how the client partitioned the input. -/
public theorem Submitted.final_append
    (ok : Submitted call snapshot before token extent after) (positive : 0 < snapshot.requests.size) :
    ∃ bytes prior last, Acknowledged call "Append" bytes prior
      ⟨token, snapshot.id, toString snapshot.requests.size, toString snapshot.requests.size⟩ last := by
  obtain ⟨_, _, opened, sealed, inputs, _, appends, assembled, _⟩ := ok
  have order := Hydra.Protocol.Placement.Upload.Session.input_order assembled
  have nonempty : inputs ≠ [] := by
    intro absent
    have bound := congrArg List.length order
    simp [absent] at bound
    omega
  obtain ⟨bytes, prior, accepted⟩ := last_page appends nonempty
  exact ⟨bytes, prior, sealed, by simpa [order] using accepted⟩

end Hydra.Scheduler.Grpc.Upload.Client
