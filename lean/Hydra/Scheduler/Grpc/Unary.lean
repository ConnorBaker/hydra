import Hydra.Scheduler.Grpc
import Hydra.Protocol.Placement.Service

/-! Interpret the actual unary client at the placement caller. Attempting
a transport action need not send bytes. A valid reply need not come from
a particular service. -/

namespace Hydra.Scheduler.Grpc.Unary

open Hydra.Protocol
open Hydra.Scheduler.Envelope (Limits)

local notation "World" => ST.Internal.Void IO.RealWorld

variable {s : Snapshot} {p : Snapshot.Plan} {limits : Limits} {before after : World}
  {call : ByteArray → IO (Except String _root_.Grpc.CallResult)}

/-- Either transport supplies a legal caller observation on success. -/
theorem Accepted.caller_trace (h : Accepted limits call s p before after) :
    (Placement.caller s).MTr .ready [.request s, .response p] (.accepted p) :=
  Placement.response_trace h.valid

/-- The client checked admissibility. Correlation with the producer of
the actual proposal remains necessary for a projected service exchange. -/
theorem Accepted.delivered_iff (h : Accepted limits call s p before after)
    (produces : Placement.Service.Producer) :
    Placement.Service.Delivered produces s p ↔ produces s p := by
  rw [Placement.Service.exchange_iff]
  exact ⟨And.left, fun produced => ⟨produced, (s.validate_iff p).mp h.valid⟩⟩

/-- A successful proposal other than first fit can be replayed by a
constant transport. It still gives an accepted caller trace for the same
snapshot, with no corresponding first-fit exchange. -/
theorem replay_not_first_fit {q : Snapshot.Plan}
    (ok : planWith limits call s before = .ok (.ok p) after)
    (planned : s.plan = .ok q) (different : p ≠ q) :
    (∃ reply : _root_.Grpc.CallResult, ∀ world : World,
      planWith limits (fun _ => pure (.ok reply)) s world = .ok (.ok p) world) ∧
    (Placement.caller s).MTr .ready [.request s, .response p] (.accepted p) ∧
    ¬ Placement.Service.Delivered Placement.Service.firstFit s p := by
  have accepted := success_iff.mp ok
  refine ⟨replayable ok, accepted.caller_trace, fun delivered => different ?_⟩
  exact Except.ok.inj (((Placement.Service.firstFit_iff ..).mp delivered).symm.trans planned)

/-- If transport raises after the local checks, the caller can observe
the attempted request followed by a cut. The peer's state is unconstrained. -/
theorem cut_trace {host : String} {address : Std.Net.SocketAddressV4} {deadline : Nat}
    {cause : IO.Error} (valid : s.validate ⟨s.id, #[]⟩ = .ok ())
    (fits : (encodeRequest s).size ≤ limits.requestBytes)
    (failed : attempt host address deadline limits (encodeRequest s) before = .error cause after) :
    planRemoteBefore host address deadline s limits before = .ok (.error (.transport cause)) after ∧
      (Placement.caller s).MTr .ready [.request s, .cut] .cut :=
  ⟨remote_cut valid fits failed,
    .stepL RequestReply.request_step (.stepL ⟨.transportCut, rfl⟩ .refl)⟩

/-- Each returned failure carries its actual transport evidence and its
caller events. An invalid request is refused before attempting the call. -/
theorem failure_trace {err : PlanError}
    (bad : planWith limits call s before = .ok (.error err) after) :
    Failed limits call s err before after ∧
      match err with
      | .invalidRequest _ =>
        (Placement.caller s).MTr .ready [.failed .invalidRequest] (.failed .invalidRequest)
      | .transport _ =>
        (Placement.caller s).MTr .ready [.request s, .cut] .cut
      | .status _ =>
        (Placement.caller s).MTr .ready [.request s, .failed .rejected] (.failed .rejected)
      | .invalidReply _ =>
        (Placement.caller s).MTr .ready [.request s, .failed .invalidReply] (.failed .invalidReply) := by
  refine ⟨failure bad, ?_⟩
  cases err with
  | invalidRequest => exact .stepL ⟨.invalidRequest, rfl⟩ .refl
  | transport => exact .stepL RequestReply.request_step (.stepL ⟨.transportCut, rfl⟩ .refl)
  | status => exact .stepL RequestReply.request_step (.stepL ⟨.refused, rfl⟩ .refl)
  | invalidReply => exact .stepL RequestReply.request_step (.stepL ⟨.invalidReply, rfl⟩ .refl)

end Hydra.Scheduler.Grpc.Unary
