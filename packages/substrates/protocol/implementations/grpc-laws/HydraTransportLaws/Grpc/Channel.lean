module

import HydraFoundationProof.WP
import all Init.System.IO
import all Init.System.ST
public import HydraTransport.Grpc
public import HydraTransportLaws.Grpc.Reply
import all HydraTransport.Grpc

/-! Stream allocation and single-exchange composition laws for `UnaryChannel.call`. -/

namespace Hydra.Transport.Grpc.Channel

open Std.WP
open Hydra.WP hiding World

local notation "World" => ST.Internal.Void IO.RealWorld

/-- The next client stream expected before checking `wentAway` and allocating a stream. -/
public def expected (channel : UnaryChannel) (before : World) : UInt32 :=
  ((channel.connection.state.get : BaseIO H2.ConnState) before).val.nextClientStreamId

/-- One async request-send and response-await exchange run in a single `.block`. -/
public def Exchanged (channel : UnaryChannel) (service method : String)
    (request : ByteArray) (expected : UInt32) (response : H2.Response)
    (mid received : World) : Prop :=
  (channel.exchangeAsync service method request expected).block .default mid = .ok response received

section
set_option experimental.vcgen true

/-- Decompose a `UnaryChannel.call` whose request fits the channel size limit
into its pre-send stream checks, single async exchange, and response decoding. -/
public theorem call_checked_of_fits
    {channel : UnaryChannel} {service method : String} {request : ByteArray}
    {result : _root_.Grpc.CallResult} {before after : World}
    (call : channel.call service method request before = .ok result after)
    (fits : request.size ≤ _root_.Grpc.Message.defaultMaxMsgSize) :
    ∃ state mid,
      (channel.connection.state.get : BaseIO H2.ConnState) before = ⟨state, mid⟩ ∧
      state.wentAway = false ∧ expected channel before = state.nextClientStreamId ∧
      let stream := expected channel before
      stream.toNat < 2^31 ∧ stream.toNat % 2 = 1 ∧ state.getStream stream = none ∧
      ∃ response received,
        Exchanged channel service method request stream response mid received ∧
        unaryResult _root_.Grpc.Message.defaultMaxMsgSize response received = .ok result after ∧
        (result.status.code = .ok →
          Decoded _root_.Grpc.Message.defaultMaxMsgSize response result.message received after) := by
  apply Triple.of_ok call
  unfold UnaryChannel.call
  simp only [Nat.not_lt.mpr fits, ↓reduceIte]
  vcgen
  simp_all
  · rename_i state mid hget response received _ _ haway hvalid hexch hres _ _
    subst_vars
    have hget' : ((channel.connection.state.get : BaseIO H2.ConnState).toIO) before = .ok state mid :=
      hget
    have hread : (channel.connection.state.get : BaseIO H2.ConnState) before = ⟨state, mid⟩ :=
      BaseIO.toIO_eq_ok.mp hget'
    have hexp : expected channel before = state.nextClientStreamId := by
      simp [expected, hread]
    refine ⟨state, mid, hread, haway, hexp,
      by simp [hexp, hvalid.1], by simp [hexp, hvalid.2.1],
      by simp [hexp, hvalid.2.2],
      response, received, ?_, hres, fun good => ?_⟩
    · rw [hexp]
      exact hexch
    exact ((unaryResult_session hres).resolve_right fun bad => bad.1 good).2

/-- Decompose a successful `UnaryChannel.call` (`status.code = .ok`) into its
request size bound, pre-send stream checks, single async exchange, and decoded
unary response. -/
public theorem call_checked
    {channel : UnaryChannel} {service method : String} {request : ByteArray}
    {result : _root_.Grpc.CallResult} {before after : World}
    (call : channel.call service method request before = .ok result after)
    (ok : result.status.code = .ok) :
    request.size ≤ _root_.Grpc.Message.defaultMaxMsgSize ∧
    ∃ state mid,
      (channel.connection.state.get : BaseIO H2.ConnState) before = ⟨state, mid⟩ ∧
      state.wentAway = false ∧ expected channel before = state.nextClientStreamId ∧
      let stream := expected channel before
      stream.toNat < 2^31 ∧ stream.toNat % 2 = 1 ∧ state.getStream stream = none ∧
      ∃ response received,
        Exchanged channel service method request stream response mid received ∧
        unaryResult _root_.Grpc.Message.defaultMaxMsgSize response received = .ok result after ∧
        Decoded _root_.Grpc.Message.defaultMaxMsgSize response result.message received after := by
  have fits : request.size ≤ _root_.Grpc.Message.defaultMaxMsgSize := by
    by_contra oversized
    have gt : request.size > _root_.Grpc.Message.defaultMaxMsgSize := Nat.lt_of_not_le oversized
    apply Triple.of_ok call
    unfold UnaryChannel.call
    simp only [gt, ↓reduceIte]
    vcgen
    · rename_i hres _
      cases hres
      simp_all [_root_.Grpc.Status.resourceExhausted, eq_comm]
  obtain ⟨state, mid, read, openConn, exp, s1, s2, s3, response, received, exch, unary, dec⟩ :=
    call_checked_of_fits call fits
  exact ⟨fits, state, mid, read, openConn, exp, s1, s2, s3, response, received, exch, unary, dec ok⟩

end

end Hydra.Transport.Grpc.Channel
