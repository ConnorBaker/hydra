import Batteries.Tactic.OpenPrivate
import Grpc.Client
import Grpc.Message
import HydraFoundation.EST
import HydraTransport.Grpc

/-! The pinned gRPC envelope for a gzip reply. The compressed bytes and
the codec calls are explicit, so the proof also covers a process-backed
codec without assuming a deterministic compressed representation. -/

namespace Hydra.Transport.Grpc.Gzip
open Bytes
local notation "World" => ST.Internal.Void IO.RealWorld

private theorem joinLength (n : UInt32) :
    (((n >>> 24).toUInt8.toUInt32 <<< 24) ||| ((n >>> 16).toUInt8.toUInt32 <<< 16) |||
     ((n >>> 8).toUInt8.toUInt32 <<< 8) ||| n.toUInt8.toUInt32) = n := by
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
    UInt32.toBitVec_toUInt8, UInt8.toBitVec_toUInt32, UInt32.toBitVec_ofNat]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft', BitVec.getLsbD_setWidth]
  simp only [show (24#32 % 32).toNat = 24 from rfl, show (16#32 % 32).toNat = 16 from rfl,
    show (8#32 % 32).toNat = 8 from rfl, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight]
  grind

/-- Frame the compressed body with its four-byte big-endian length. -/
def frame (body : ByteArray) : ByteArray :=
  (ByteArray.empty.push 1 ++ BE.u32Bytes body.size.toUInt32) ++ body

private theorem headByte {hdr body : ByteArray} {i : Nat} (hi : i < hdr.size) :
    (hdr ++ body).get! i = hdr[i] := by
  change (hdr ++ body).data[i]! = _
  rw [getElem!_pos (hdr ++ body).data i (show i < (hdr ++ body).size by rw [ByteArray.size_append]; omega)]
  exact ByteArray.getElem_append_left hi

private theorem headRead {hdr body : ByteArray} {i : Nat} (hi : i < hdr.size) :
    (Slice.ofByteArray (hdr ++ body)).get? i = some hdr[i] := by
  simp only [Slice.get?, Slice.ofByteArray, Slice.size, Nat.sub_zero, Nat.zero_add]
  rw [dite_eq_left (show i < (hdr ++ body).size by rw [ByteArray.size_append]; omega), headByte hi]

private theorem readLength (body : ByteArray) :
    BE.readU32 (Slice.ofByteArray (frame body)) 1 = some body.size.toUInt32 := by
  unfold frame BE.readU32
  rw [headRead (by change 1 < 5; decide), headRead (by change 2 < 5; decide),
      headRead (by change 3 < 5; decide), headRead (by change 4 < 5; decide)]
  exact congrArg some (joinLength body.size.toUInt32)

/-- The frame has five bytes of overhead. -/
theorem size (body : ByteArray) : (Slice.ofByteArray (frame body)).size = 5 + body.size := by
  unfold Slice.size Slice.ofByteArray frame
  rw [Nat.sub_zero, ByteArray.size_append]
  rfl

/-- The frame marks its payload as compressed. -/
theorem flag (body : ByteArray) : (Slice.ofByteArray (frame body)).get! 0 = 1 := by
  unfold Slice.get! Slice.ofByteArray frame
  rw [headByte (by change 0 < 5; decide)]
  rfl

private theorem extract (body : ByteArray) :
    ((Slice.ofByteArray (frame body)).sub 5 body.size).toByteArray = body := by
  have eq : (frame body).size = 5 + body.size := size body
  simp only [Slice.sub, Slice.ofByteArray, Nat.zero_add, eq, Nat.min_self]
  split <;> rename_i h
  · have empty : 5 + body.size = 5 := by omega
    rw [empty]
    exact ByteArray.extract_append_eq_right rfl empty.symm
  · exact ByteArray.extract_append_eq_right rfl rfl

/-- The residual slice at the end of this message. -/
def tailSlice (body : ByteArray) : Slice :=
  ⟨frame body, (frame body).size, (frame body).size⟩

/-- The frame carries no trailing message. -/
theorem tail_empty (body : ByteArray) : (tailSlice body).isEmpty = true := by
  simp [tailSlice, Slice.isEmpty, Slice.size]

private theorem rest (body : ByteArray) :
    (Slice.ofByteArray (frame body)).sub (5 + body.size) 0 = tailSlice body := by
  have eq : (frame body).size = 5 + body.size := size body
  simp [Slice.sub, Slice.ofByteArray, eq, tailSlice]

variable {payload body : ByteArray} {s t : World} {limit : Nat}

/-- The pinned sender frames the exact bytes returned by the compressor. -/
theorem encoded (run : _root_.Grpc.Compression.compressIO .gzip payload s = .ok body t) :
    _root_.Grpc.Message.encodeIO payload .gzip s = .ok (frame body) t := by
  unfold _root_.Grpc.Message.encodeIO
  exact Hydra.EST.bind_ok.mpr ⟨_, _, run, rfl⟩

/-- A successful codec read yields one message with an empty residual slice.
The length premise excludes narrowing a larger compressed body to 32 bits. -/
theorem decoded (fits : body.size < 2^32)
    (run : _root_.Grpc.Compression.decompressIO .gzip body limit s = .ok (.ok payload) t) :
    _root_.Grpc.Message.decodeOneIO (Slice.ofByteArray (frame body)) true .gzip limit s =
      .ok (.ok (payload, tailSlice body)) t := by
  have count : body.size.toUInt32.toNat = body.size := Nat.mod_eq_of_lt fits
  unfold _root_.Grpc.Message.decodeOneIO
  simp only [size, flag, readLength, count, ite_eq_right (show ¬5 + body.size < 5 by omega),
    ite_eq_right (Nat.lt_irrefl _), Nat.add_sub_cancel_left, Nat.sub_self, extract, rest]
  refine Hydra.EST.bind_ok.mpr ⟨_, _, run, ?_⟩
  rfl

/-- The server's finished HTTP 200 response with a single gzip frame. -/
def response (body : ByteArray) : H2.StreamResponse :=
  { headers := _root_.Grpc.Metadata.http200.push (_root_.Grpc.Metadata.grpcEncoding "gzip"),
    body := frame body, trailers := _root_.Grpc.Metadata.statusHeaders _root_.Grpc.Status.ok }

open private headerAscii from Grpc.Client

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
  have ok : headerAscii
      ⟨_root_.Grpc.Metadata.ascii "grpc-status", _root_.Grpc.Metadata.ascii "0"⟩ =
      ("grpc-status", "0") := by decide +kernel
  simp only [_root_.Grpc.Client.statusFromHeaders, List.forIn_toArray, List.forIn_cons, List.forIn_nil,
    code, ct, gz, ok]
  have zero : "0".toNat? = some 0 := Nat.toNat?_repr 0
  simp only [zero]
  rfl

open private responseEncoding headerValues from HydraTransport.Grpc

private theorem media :
    ("application/grpc+proto".takeWhile (· != ';')).trimAscii.toString.toLower = "application/grpc+proto" := by
  rw [String.takeWhile_eq_toSlice_iff.mpr (by rw [String.all_bool_eq]; decide +kernel)]
  unfold String.Slice.trimAscii String.Slice.trimAsciiStart String.Slice.trimAsciiEnd
  rw [String.Slice.dropWhile_eq_self_iff.mpr (by decide +kernel),
    String.Slice.dropEndWhile_eq_self_iff.mpr (by decide +kernel)]
  apply String.toList_inj.mp
  rw [String.toLower, String.toList_map]
  decide +kernel

/-- Observe the returned headers, trailers and bytes intact, without a reset. -/
def asResponse (resp : H2.StreamResponse) : H2.Response :=
  ⟨resp.headers, resp.trailers, resp.body, none⟩

private theorem encoding : responseEncoding "unary" (asResponse (response body)) = .ok .gzip := by
  have good : ((asResponse (response body)).rstErrorCode.isNone &&
      headerValues (asResponse (response body)).headers ":status" == #[_root_.Grpc.Metadata.ascii "200"] &&
      (headerValues (asResponse (response body)).trailers ":status").isEmpty) = true := by rfl
  have ct : headerValues (asResponse (response body)).headers "content-type" =
      #[_root_.Grpc.Metadata.ascii "application/grpc+proto"] := by rfl
  have one : headerValues (asResponse (response body)).headers "grpc-encoding" =
      #[_root_.Grpc.Metadata.ascii "gzip"] := by rfl
  delta responseEncoding
  rw [good, ct, one]
  let content := ("application/grpc+proto".takeWhile (· != ';')).trimAscii.toString.toLower
  change (if content == "application/grpc" || content == "application/grpc+proto" then
    (match String.fromUTF8? (_root_.Grpc.Metadata.ascii "gzip") >>=
        _root_.Grpc.Compression.Algorithm.parse? with
    | some encoding => Except.ok encoding
    | none => Except.error "unsupported unary response encoding") else
      Except.error "unary reply requires a gRPC protobuf content type") = _
  unfold content
  rw [media]
  rfl

/-- The decompressed payload with the response metadata retained. -/
def callResult (body payload : ByteArray) : _root_.Grpc.CallResult :=
  ⟨.ok, payload, (response body).headers, (response body).trailers⟩

/-- On the exact returned response, a successful bounded decompression gives
the full unary result. This assumes intact bytes, without assuming an accepted status. -/
theorem received (fits : body.size < 2^32)
    (read : _root_.Grpc.Compression.decompressIO .gzip body limit s = .ok (.ok payload) t) :
    unaryResult limit (asResponse (response body)) s =
      .ok (callResult body payload) t := by
  have status : _root_.Grpc.Client.statusFromHeaders
      (asResponse (response body)).headers
      (asResponse (response body)).trailers = _root_.Grpc.Status.ok := success (body := body)
  have valid : ((headerValues (asResponse (response body)).headers "grpc-status").isEmpty &&
      headerValues (asResponse (response body)).trailers "grpc-status" ==
        #[_root_.Grpc.Metadata.ascii "0"]) = true := by rfl
  simp only [unaryResult, unaryBody]
  rw [status, valid, encoding]
  refine Hydra.EST.bind_ok.mpr ⟨payload, t, ?_, rfl⟩
  refine Hydra.EST.bind_ok.mpr ⟨.gzip, s, rfl, ?_⟩
  have ne : (Bytes.Slice.ofByteArray (frame body)).isEmpty = false := by
    simp [Bytes.Slice.isEmpty, size]
  simp only [asResponse, response, ne, flag]
  refine Hydra.EST.bind_ok.mpr ⟨_, _, decoded fits read, ?_⟩
  refine Hydra.EST.bind_ok.mpr ⟨(payload, tailSlice body), t, rfl, ?_⟩
  simp only [tail_empty]
  rfl

end Hydra.Transport.Grpc.Gzip
