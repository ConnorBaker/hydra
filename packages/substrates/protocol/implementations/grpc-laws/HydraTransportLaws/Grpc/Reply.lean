module

import HydraFoundationProof.WP
public import HydraSessions.AuthorityCall.Reply
public import HydraTransport.Grpc
import all HydraTransport.Grpc

namespace Hydra.Transport.Grpc

open Hydra.Protocol.AuthorityCall Hydra.WP Std.WP

public abbrev Token := ST.Internal.Void IO.RealWorld

/-- One call to the configured decoder on the entire data buffer, with
no remaining bytes and the caller's exact IO boundaries. -/
public def Decoded (limit : Nat) (response : H2.Response) (payload : ByteArray) (s t : Token) : Prop :=
  ∃ encoding trailing,
    _root_.Grpc.Message.decodeOneIO (Bytes.Slice.ofByteArray response.data) true encoding limit s =
      .ok (.ok (payload, trailing)) t ∧ trailing.isEmpty = true

variable {limit : Nat} {response : H2.Response} {s t : Token}

section
set_option experimental.vcgen true

public theorem unaryBody_decoded {label : String} {payload : ByteArray}
    (run : unaryBody label limit response s = .ok payload t) :
    Decoded limit response payload s t := by
  apply Triple.of_ok run
  unfold unaryBody
  vcgen
  · subst_vars
    exact ⟨_, _, by assumption, by assumption⟩

public theorem status_ok_iff (code : _root_.Grpc.StatusCode) :
    (code == .ok) = true ↔ code = .ok := by
  cases code <;> constructor <;> intro eq <;> cases eq <;> rfl

/-- Classify the returned observation before any interpretation of the payload.
The empty array in a failure record represents absent data. -/
public theorem unaryResult_session {result : _root_.Grpc.CallResult}
    (run : unaryResult limit response s = .ok result t) :
    (result.status.code = .ok ∧ Decoded limit response result.message s t) ∨
    (result.status.code ≠ .ok ∧ response.data.isEmpty = true ∧ result.message = ByteArray.empty) := by
  apply Triple.of_ok run
  unfold unaryResult
  vcgen
  all_goals try grind
  · subst_vars
    exact .inl ⟨(status_ok_iff _).mp (by assumption), unaryBody_decoded (by assumption)⟩
  · subst_vars
    simp_all [status_ok_iff]

end

/-- A successful callback can be explained by one projected exchange
exactly when the retained request permits the returned payload. -/
public theorem unaryResult_answered {Request : Type} (answers : Request → ByteArray → Prop)
    (request : Request) (old : Value Request ByteArray) {result : _root_.Grpc.CallResult}
    (run : unaryResult limit response s = .ok result t) (good : result.status.code = .ok) :
    (∃ payload, Decoded limit response payload s t ∧
      Answered answers request old [payload] result.message) ↔ answers request result.message := by
  obtain ⟨_, decoded⟩ | ⟨bad, _⟩ := unaryResult_session run
  · constructor
    · rintro ⟨_, _, trace⟩
      exact (answered_iff.mp trace).2
    · intro permitted
      exact ⟨result.message, decoded, answered_iff.mpr ⟨rfl, permitted⟩⟩
  · exact (bad good).elim

end Hydra.Transport.Grpc
