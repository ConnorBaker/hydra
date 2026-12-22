module

public import HydraTransport.Grpc
public import HydraTransport.Grpc.Gzip
public import HydraTransport.Grpc.Varint
public import Grpc.Client
import all Grpc.Client
import Grpc.Message
import HydraFoundationProof.WP
import all HydraTransport.Grpc
import all HydraTransport.Grpc.Gzip
import all HydraTransport.Grpc.Varint
import all Proto.Wire
import all Bytes.BE
import all Bytes.Pool
import all Grpc.Compression
import all Grpc.Metadata
import all Init.Control.Id
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.ToString
import all Init.Data.String.Basic
import all Init.Data.String.Slice.Basic
import all Init.Data.String.Modify
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Slice.Pattern
import all Init.Data.String.Bootstrap
import all Init.Data.Char.Basic

namespace Hydra.Transport.Grpc.Gzip

open Bytes Std.WP
open Hydra.WP hiding World

local notation "World" => ST.Internal.Void IO.RealWorld

private theorem umod256_getLsbD (x : BitVec 32) (j : Nat) :
    (x % 256#32).getLsbD j = (decide (j < 8) && x.getLsbD j) := by
  simp only [BitVec.getLsbD, BitVec.toNat_umod, BitVec.toNat_ofNat]
  rw [show (256 % 2 ^ 32 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]

private theorem joinLength (n : UInt32) :
    (((n >>> 24).toUInt8.toUInt32 <<< 24) ||| ((n >>> 16).toUInt8.toUInt32 <<< 16) |||
     ((n >>> 8).toUInt8.toUInt32 <<< 8) ||| n.toUInt8.toUInt32) = n := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight]
  simp only [umod256_getLsbD, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  have : (i < 8) ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases this with h | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · simp [h, show ¬(24 ≤ i) by omega, show ¬(16 ≤ i) by omega]
  · simp [show ¬(i < 8) by omega, show ¬(24 ≤ i) by omega, show ¬(16 ≤ i) by omega,
      show i - 8 < 8 by omega, Nat.add_sub_cancel' h1]
  · simp [show ¬(i < 8) by omega, show ¬(i < 16) by omega, show ¬(24 ≤ i) by omega,
      show i - 16 < 8 by omega, show ¬(i - 8 < 8) by omega, Nat.add_sub_cancel' h1]
  · simp [show ¬(i < 8) by omega, show ¬(i < 16) by omega, show ¬(i < 24) by omega,
      show i - 24 < 8 by omega, show ¬(i - 16 < 8) by omega, show ¬(i - 8 < 8) by omega,
      Nat.add_sub_cancel' h1]

private theorem headByte {hdr body : ByteArray} {i : Nat} (hi : i < hdr.size) :
    (hdr ++ body).get! i = hdr[i] := by
  change (hdr ++ body).data[i]! = _
  rw [getElem!_pos (hdr ++ body).data i (show i < (hdr ++ body).size by rw [ByteArray.size_append]; omega)]
  exact ByteArray.getElem_append_left hi

private theorem headRead {hdr body : ByteArray} {i : Nat} (hi : i < hdr.size) :
    (Slice.ofByteArray (hdr ++ body)).get? i = some hdr[i] := by
  simp only [Slice.get?, Slice.ofByteArray, Slice.size, Nat.sub_zero, Nat.zero_add]
  rw [dite_eq_left (by rw [ByteArray.size_append]; omega), headByte hi]

private theorem readLength (body : ByteArray) :
    BE.readU32 (Slice.ofByteArray (frame body)) 1 = some body.size.toUInt32 := by
  unfold frame BE.readU32
  rw [headRead (by decide : 1 < 5), headRead (by decide : 2 < 5),
      headRead (by decide : 3 < 5), headRead (by decide : 4 < 5)]
  exact congrArg some (joinLength body.size.toUInt32)

/-- The frame has five bytes of overhead. -/
public theorem size (body : ByteArray) : (Slice.ofByteArray (frame body)).size = 5 + body.size := by
  simp [Slice.size, Slice.ofByteArray, frame, ByteArray.size_append]; rfl

/-- The frame marks its payload as compressed. -/
public theorem flag (body : ByteArray) : (Slice.ofByteArray (frame body)).get! 0 = 1 := by
  unfold Slice.get! Slice.ofByteArray frame; rw [headByte (by decide : 0 < 5)]; rfl

private theorem extract (body : ByteArray) :
    ((Slice.ofByteArray (frame body)).sub 5 body.size).toByteArray = body := by
  have eq : (frame body).size = 5 + body.size := size body
  simp only [Slice.sub, Slice.ofByteArray, Nat.zero_add, eq, Nat.min_self]
  split <;> rename_i h
  · have empty : 5 + body.size = 5 := by omega
    rw [empty]; exact ByteArray.extract_append_eq_right rfl empty.symm
  · exact ByteArray.extract_append_eq_right rfl rfl

/-- The frame carries no trailing message. -/
private theorem tail_empty (body : ByteArray) : (tailSlice body).isEmpty = true := by
  simp [tailSlice, Slice.isEmpty, Slice.size]

private theorem rest (body : ByteArray) :
    (Slice.ofByteArray (frame body)).sub (5 + body.size) 0 = tailSlice body := by
  have eq : (frame body).size = 5 + body.size := size body
  simp [Slice.sub, Slice.ofByteArray, eq, tailSlice]

variable {payload body : ByteArray} {s t : World} {limit : Nat}

section
set_option experimental.vcgen true

/-- The pinned sender frames the exact bytes returned by the compressor. -/
public theorem encoded (run : _root_.Grpc.Compression.compressIO .gzip payload s = .ok body t) :
    _root_.Grpc.Message.encodeIO payload .gzip s = .ok (frame body) t := by
  apply Triple.ok_of; unfold _root_.Grpc.Message.encodeIO; vcgen; all_goals simp_all
  · subst_vars
    have hne : (_root_.Grpc.Compression.Algorithm.gzip != _root_.Grpc.Compression.Algorithm.identity) = true := rfl
    simp_all +zetaDelta [Pool.pushBytes, frame, ByteArray.append_assoc]

/-- A successful codec read yields one message with an empty residual slice.
The length premise excludes narrowing a larger compressed body to 32 bits. -/
public theorem decoded (fits : body.size < 2^32)
    (run : _root_.Grpc.Compression.decompressIO .gzip body limit s = .ok (.ok payload) t) :
    _root_.Grpc.Message.decodeOneIO (Slice.ofByteArray (frame body)) true .gzip limit s =
      .ok (.ok (payload, tailSlice body)) t := by
  have count : body.size.toUInt32.toNat = body.size := Nat.mod_eq_of_lt fits
  apply Triple.ok_of; unfold _root_.Grpc.Message.decodeOneIO
  simp only [size, flag, readLength, count, ite_eq_right (show ¬5 + body.size < 5 by omega),
    ite_eq_right (Nat.lt_irrefl _), Nat.add_sub_cancel_left, Nat.sub_self, extract, rest]
  vcgen; all_goals simp_all

end

open _root_.Grpc.Client (headerAscii)
open Hydra.Transport.Grpc (responseEncoding headerValues)

private theorem success :
    _root_.Grpc.Client.statusFromHeaders (response body).headers
      (response body).trailers = _root_.Grpc.Status.ok := by
  have hdr : (response body).headers = #[
      ⟨_root_.Grpc.Metadata.ascii ":status", _root_.Grpc.Metadata.ascii "200"⟩,
      _root_.Grpc.Metadata.contentTypeGrpc,
      _root_.Grpc.Metadata.grpcEncoding "gzip"] := rfl
  have tr : (response body).trailers =
      #[⟨_root_.Grpc.Metadata.ascii "grpc-status", _root_.Grpc.Metadata.ascii "0"⟩] := rfl
  rw [hdr, tr]
  have code : headerAscii ⟨_root_.Grpc.Metadata.ascii ":status", _root_.Grpc.Metadata.ascii "200"⟩ =
      (":status", "200") := by decide +kernel
  have ct : headerAscii _root_.Grpc.Metadata.contentTypeGrpc =
      ("content-type", "application/grpc+proto") := by decide +kernel
  have gz : headerAscii (_root_.Grpc.Metadata.grpcEncoding "gzip") =
      ("grpc-encoding", "gzip") := by decide +kernel
  have ok : headerAscii ⟨_root_.Grpc.Metadata.ascii "grpc-status", _root_.Grpc.Metadata.ascii "0"⟩ =
      ("grpc-status", "0") := by decide +kernel
  simp only [_root_.Grpc.Client.statusFromHeaders, List.forIn_toArray, List.forIn_cons,
    List.forIn_nil, code, ct, gz, ok]
  have zero : "0".toNat? = some 0 := Nat.toNat?_repr 0
  simp only [zero]
  rfl

private theorem media :
    (("application/grpc+proto".takeWhile (· != ';')).trimAscii.eqIgnoreAsciiCase
      "application/grpc+proto".toSlice) = true := by
  rw [String.takeWhile_eq_toSlice_iff.mpr (by rw [String.all_bool_eq]; decide +kernel)]
  unfold String.Slice.trimAscii String.Slice.trimAsciiStart String.Slice.trimAsciiEnd
  rw [String.Slice.dropWhile_eq_self_iff.mpr (by decide +kernel),
    String.Slice.dropEndWhile_eq_self_iff.mpr (by decide +kernel)]
  decide +kernel

private theorem encoding : responseEncoding "unary" (asResponse (response body)) = .ok .gzip := by
  have good : ((asResponse (response body)).rstErrorCode.isNone &&
      headerValues (asResponse (response body)).headers ":status" == #[_root_.Grpc.Metadata.ascii "200"] &&
      (headerValues (asResponse (response body)).trailers ":status").isEmpty) = true := rfl
  have ct : headerValues (asResponse (response body)).headers "content-type" =
      #[_root_.Grpc.Metadata.ascii "application/grpc+proto"] := rfl
  have one : headerValues (asResponse (response body)).headers "grpc-encoding" =
      #[_root_.Grpc.Metadata.ascii "gzip"] := rfl
  delta responseEncoding; rw [good, ct, one]
  let content := ("application/grpc+proto".takeWhile (· != ';')).trimAscii
  change (if content.eqIgnoreAsciiCase "application/grpc".toSlice ||
        content.eqIgnoreAsciiCase "application/grpc+proto".toSlice then
    (match String.fromUTF8? (_root_.Grpc.Metadata.ascii "gzip") >>=
        _root_.Grpc.Compression.Algorithm.parse? with
    | some encoding => Except.ok encoding
    | none => Except.error "unsupported unary response encoding") else
      Except.error "unary reply requires a gRPC protobuf content type") = _
  unfold content; simp only [media, Bool.or_true]; rfl

section
set_option experimental.vcgen true

/-- On the exact returned response, a successful bounded decompression gives
the full unary result. This assumes intact bytes, without assuming an accepted status. -/
public theorem received (fits : body.size < 2^32)
    (read : _root_.Grpc.Compression.decompressIO .gzip body limit s = .ok (.ok payload) t) :
    unaryResult limit (asResponse (response body)) s =
      .ok (callResult body payload) t := by
  have status : _root_.Grpc.Client.statusFromHeaders
      (asResponse (response body)).headers (asResponse (response body)).trailers = _root_.Grpc.Status.ok :=
    success (body := body)
  have valid : ((headerValues (asResponse (response body)).headers "grpc-status").isEmpty &&
      headerValues (asResponse (response body)).trailers "grpc-status" ==
        #[_root_.Grpc.Metadata.ascii "0"]) = true := rfl
  have ne : (Bytes.Slice.ofByteArray (frame body)).isEmpty = false := by simp [Bytes.Slice.isEmpty, size]
  have dec := decoded fits read
  have okcode : (_root_.Grpc.Status.ok.code == _root_.Grpc.StatusCode.ok) = true := rfl
  have ne' : (frame body).isEmpty = false := by simp [ByteArray.isEmpty, frame]
  apply Triple.ok_of
  simp only [unaryResult, unaryBody]
  rw [status, valid, encoding]
  simp only [asResponse, response, ne, ne', flag, okcode, callResult]
  vcgen; all_goals try simp_all [tail_empty]
  · have : (_root_.Grpc.Compression.Algorithm.gzip == _root_.Grpc.Compression.Algorithm.identity) = false := rfl
    simp_all [bne]

end

end Hydra.Transport.Grpc.Gzip

namespace Hydra.Transport.Grpc.Varint

open Proto.Wire (encodeVarint)

public theorem encoded (acc : ByteArray) (v : UInt64) :
    (encodeVarint acc v).data.toList = acc.data.toList ++ digits v := by
  suffices ∃ bytes, ∀ a, (encodeVarint a v).data.toList = a.data.toList ++ bytes by
    obtain ⟨bytes, eq⟩ := this; simp [digits, eq]
  fun_induction encodeVarint acc v
  · rename_i _ n small
    exact ⟨[n.toUInt8], fun a => by rw [encodeVarint, dite_eq_left small]; simp⟩
  · rename_i _ n _ large ih
    obtain ⟨bytes, eq⟩ := ih
    exact ⟨((n.toUInt8 &&& 0x7f) ||| 0x80) :: bytes, fun a => by
      rw [encodeVarint, dite_eq_right large, eq]; simp⟩

public theorem bounded (fuel : Nat) (v : UInt64) (fits : v.toNat < 128^fuel)
    (rest : List UInt8) (positive : 0 < fuel) :
    take fuel (digits v ++ rest) = some (v, rest) ∧ (digits v).length ≤ fuel := by
  induction fuel generalizing v with
  | zero => omega
  | succ fuel ih =>
    by_cases small : v < 128
    · have one : digits v = [v.toUInt8] := by
        unfold digits; rw [encodeVarint, dite_eq_left small]; simp
      have short : v.toNat < 128 := UInt64.lt_iff_toNat_lt.mp small
      have low : v.toUInt8 < 128 := UInt8.lt_iff_toNat_lt.mpr (by
        rw [UInt64.toNat_toUInt8]; change v.toNat % 256 < 128; omega)
      have cast : v.toUInt8.toUInt64 = v := UInt64.toNat_inj.mp (by
        rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8]; omega)
      simp [one, take, low, cast]
    · let byte := (v.toUInt8 &&& 0x7f) ||| 0x80
      have many : digits v = byte :: digits (v >>> 7) := by
        unfold digits; rw [encodeVarint, dite_eq_right small, encoded]; simp [byte, digits]
      have digit : byte.toNat = v.toNat % 128 + 128 := by
        unfold byte
        rw [UInt8.toNat_or, UInt8.toNat_and, UInt64.toNat_toUInt8]
        change ((v.toNat % 256 &&& 2^7 - 1) ||| 2^7) = _
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.or_two_pow_eq_add_of_lt (Nat.mod_lt _ (by decide))]
        omega
      have high : ¬byte < 128 := fun low => by have : byte.toNat < 128 := UInt8.lt_iff_toNat_lt.mp low; omega
      have shift : (v >>> 7).toNat = v.toNat / 128 := by
        simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      have valid : (v >>> 7) ≠ 0 ∧ (v >>> 7) < 2^57 := by
        have ge : 128 ≤ v.toNat := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp small)
        have lt := v.toNat_lt
        rw [Ne, ← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt, shift]
        change ¬ v.toNat / 128 = 0 ∧ v.toNat / 128 < 2^57; omega
      have combined : ((v >>> 7).toNat * 128 + (byte.toNat - 128)).toUInt64 = v := by
        rw [show (v >>> 7).toNat * 128 + (byte.toNat - 128) = v.toNat by omega]; exact UInt64.ofNat_toNat
      rw [Nat.pow_succ] at fits
      have less : (v >>> 7).toNat < 128^fuel := by
        simpa [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] using
          (Nat.div_lt_iff_lt_mul (by decide : 0 < 128)).mpr fits
      have pos : 0 < fuel := by
        cases fuel with
        | zero => simp at fits; exact False.elim (small (UInt64.lt_iff_toNat_lt.mpr fits))
        | succ => omega
      obtain ⟨decoded, length⟩ := ih _ less pos
      simp [many, take, high, decoded, guard, valid, length]
      simp [-UInt64.toNat_shiftRight] at combined; exact combined

/-- Recover every UInt64 and the exact remaining fields. -/
public theorem read_digits (v : UInt64) (rest : List UInt8) :
    read (digits v ++ rest) = some (v, rest) :=
  (bounded 10 v (Nat.lt_trans v.toNat_lt (by decide)) rest (by decide)).1

/-- The longest UInt64 takes ten bytes. -/
public theorem length_digits (v : UInt64) : (digits v).length ≤ 10 :=
  (bounded 10 v (Nat.lt_trans v.toNat_lt (by decide)) [] (by decide)).2

end Hydra.Transport.Grpc.Varint
