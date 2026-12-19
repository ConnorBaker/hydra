module

public import Grpc.Client
public import Grpc.Message
public import HydraTransport.Grpc

/-! The pinned gRPC envelope for a gzip reply. The compressed bytes and
the codec calls are explicit, so the proof also covers a process-backed
codec without assuming a deterministic compressed representation. -/

@[expose] public section

namespace Hydra.Transport.Grpc.Gzip

open Bytes

/-- Frame the compressed body with its four-byte big-endian length. -/
def frame (body : ByteArray) : ByteArray :=
  (ByteArray.empty.push 1 ++ BE.u32Bytes body.size.toUInt32) ++ body

/-- The residual slice at the end of this message. -/
def tailSlice (body : ByteArray) : Slice :=
  ⟨frame body, (frame body).size, (frame body).size⟩

/-- The server's finished HTTP 200 response with a single gzip frame. -/
def response (body : ByteArray) : H2.StreamResponse :=
  { headers := _root_.Grpc.Metadata.http200.push (_root_.Grpc.Metadata.grpcEncoding "gzip"),
    body := frame body, trailers := _root_.Grpc.Metadata.statusHeaders _root_.Grpc.Status.ok }

/-- Observe the returned headers, trailers and bytes intact, without a reset. -/
def asResponse (resp : H2.StreamResponse) : H2.Response :=
  ⟨resp.headers, resp.trailers, resp.body, none⟩

/-- The decompressed payload with the response metadata retained. -/
def callResult (body payload : ByteArray) : _root_.Grpc.CallResult :=
  ⟨.ok, payload, (response body).headers, (response body).trailers⟩

end Hydra.Transport.Grpc.Gzip
