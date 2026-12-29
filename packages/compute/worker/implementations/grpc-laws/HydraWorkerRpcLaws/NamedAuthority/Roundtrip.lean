module

public import HydraWorkerRpcLaws.Grpc.Roundtrip
public import HydraWorkerRpc.Grpc.RouteCheck
public import HydraWorkerRpc.NamedAuthority.Grpc
public import HydraWorkerRpc.NamedAuthority.Managed.Codec
public import HydraWorkerRpc.NamedAuthority.ManagedAdmission.Codec
import all HydraWorker.ReservationScope.Core
import all HydraWorkerRpc.Grpc.DispatchCodec
import all HydraWorkerRpc.Grpc.RouteCheck
import all HydraWorkerRpc.NamedAuthority.Generated
import all HydraWorkerRpc.NamedAuthority.Grpc
import all HydraWorkerRpc.NamedAuthority.Managed.Codec
import all HydraWorkerRpc.NamedAuthority.Managed.Generated
import all HydraWorkerRpc.NamedAuthority.ManagedAdmission.Codec
import all HydraWorkerRpc.NamedAuthority.ManagedAdmission.Generated

/-! Direct named-authority request and command-indexed response round trips. -/

namespace Hydra.WorkerRpcLaws.Roundtrip

open Hydra.Transport.Proto.ProtoSchema
open Hydra.Transport.Proto.WireRoundtrip

open hydra_authority_v1 (AuthorityRequest)

private theorem authorityRequest_decode_encode (m : AuthorityRequest)
    (hsize : (AuthorityRequest.encode m).size < UInt64.size) :
    AuthorityRequest.decode (AuthorityRequest.encode m) = .ok m :=
  protoMessage_decode_encode m ⟨by decide, by decide⟩ hsize

public theorem namedAuthority_decodeRequest_encodeRequest
    {token : ByteArray} {route : Hydra.Agent.NamedAuthority.Route}
    {cmd : Hydra.Agent.NamedAuthority.Command}
    (htok : token.size = 32)
    (hv : Hydra.Agent.NamedAuthority.Grpc.validRequest route cmd = true)
    (hsize : (Hydra.Agent.NamedAuthority.Grpc.encodeRequest token route cmd).size ≤ 32768) :
    Hydra.Agent.NamedAuthority.Grpc.decodeRequest
      (Hydra.Agent.NamedAuthority.Grpc.encodeRequest token route cmd) = .ok (route, cmd) := by
  unfold Hydra.Agent.NamedAuthority.Grpc.validRequest at hv
  simp only [Bool.and_eq_true] at hv
  obtain ⟨⟨hhist, hscope⟩, hcmd⟩ := hv
  unfold Hydra.Agent.NamedAuthority.Grpc.decodeRequest
  have hdec := authorityRequest_decode_encode _ (Nat.lt_of_le_of_lt hsize (by decide))
  have hi (i : Hydra.Agent.WorkerInstance) : Hydra.Agent.WorkerInstance.parse i.text = .ok i := by
    unfold Hydra.Agent.WorkerInstance.parse; rw [dite_eq_left i.checked]
  cases cmd
  case verify =>
    simp only [Hydra.Agent.NamedAuthority.Grpc.encodeRequest] at hdec hsize ⊢
    simp [bind, Except.bind, pure, Except.pure,
      show (AuthorityRequest.encode _).size ≤ Hydra.Agent.NamedAuthority.Grpc.maxRequest from hsize,
      hdec, htok, hhist, hscope, canonicalUInt64_toString]
  case' resolve d => cases d
  case' claim source => cases source
  all_goals
    simp only [Hydra.Agent.NamedAuthority.Grpc.validCommand, Bool.and_eq_true, beq_iff_eq] at hcmd
    simp only [Hydra.Agent.NamedAuthority.Grpc.encodeRequest] at hdec hsize ⊢
    simp [bind, Except.bind, pure, Except.pure,
      show (AuthorityRequest.encode _).size ≤ Hydra.Agent.NamedAuthority.Grpc.maxRequest from hsize,
      hdec, htok, hhist, hscope, canonicalUInt64_toString, decodeHandle_encodeHandle hcmd.2,
      hcmd.1, hi, Hydra.Agent.NamedAuthority.Grpc.decodeDispatch]

end Hydra.WorkerRpcLaws.Roundtrip

namespace Hydra.Agent.NamedAuthority.Grpc
open Hydra.WorkerRpcLaws.Roundtrip
open hydra_authority_v1 (AuthorityReply)

private theorem reply_position (c : Command) (r : Response c) :
    let (base, values) := results c
    let tag := (base + values.findIdx (· = r)).toUInt32.toNat
    tag ≤ 21 ∧ base ≤ tag ∧ values[tag - base]? = some r := by
  have mem : r ∈ (results c).2 := by cases c <;> cases r <;> simp [results]
  have max : (results c).1 + (results c).2.size ≤ 22 := by cases c <;> simp [results]
  have found := Array.findIdx_lt_size_of_exists (p := fun x => decide (x = r)) ⟨r, mem, by simp⟩
  have got := of_decide_eq_true (Array.findIdx_getElem (w := found))
  dsimp only
  rw [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
      Nat.add_sub_cancel_left, Array.getElem?_eq_getElem found, got]
  exact ⟨by omega, by omega, rfl⟩

/-- Every response is represented in its command's slice of the result table.
This says nothing about the authority or the freshness of the echoed bytes. -/
public theorem decodeReplyFor_encodeReply {c : Command} {r : Response c} {q : ByteArray}
    (fits : (encodeReply q c r).size ≤ 32784) :
    decodeReplyFor c q (encodeReply q c r) = .ok r := by
  have dec : ∀ m : AuthorityReply, (AuthorityReply.encode m).size ≤ maxReply →
      AuthorityReply.decode (AuthorityReply.encode m) = .ok m := fun m fit =>
    protoMessage_decode_encode m ⟨by decide, by decide⟩ (Nat.lt_of_le_of_lt fit (by decide))
  have hp := reply_position c r
  dsimp only at hp
  obtain ⟨last, first, entry⟩ := hp
  change (encodeReply q c r).size ≤ maxReply at fits
  simp only [encodeReply] at fits
  simp only [decodeReplyFor, encodeReply, fits, dec _ fits, last, first, entry, ↓reduceIte]
  rfl

end Hydra.Agent.NamedAuthority.Grpc
