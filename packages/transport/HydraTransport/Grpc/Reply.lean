import HydraFoundation.EST
import HydraSessions.AuthorityCall.Reply
import HydraTransport.Grpc

namespace Hydra.Transport.Grpc

open Hydra.Protocol.AuthorityCall

private abbrev Token := ST.Internal.Void IO.RealWorld

/-- One call to the configured decoder on the entire data buffer, with
no remaining bytes and the caller's exact IO boundaries. -/
def Decoded (limit : Nat) (response : H2.Response) (payload : ByteArray) (s t : Token) : Prop :=
  ∃ encoding trailing,
    _root_.Grpc.Message.decodeOneIO (Bytes.Slice.ofByteArray response.data) true encoding limit s =
      .ok (.ok (payload, trailing)) t ∧ trailing.isEmpty = true

variable {limit : Nat} {response : H2.Response} {s t : Token}

private theorem ofExcept_ok {α : Type} {e : Except String α} {a : α}
    (run : IO.ofExcept e s = .ok a t) : e = .ok a ∧ s = t := by
  cases e <;> cases run
  exact ⟨rfl, rfl⟩

theorem unaryBody_decoded {label : String} {payload : ByteArray}
    (run : unaryBody label limit response s = .ok payload t) :
    Decoded limit response payload s t := by
  simp only [unaryBody] at run
  split at run <;> [skip; cases run]
  split at run <;> [skip; cases run]
  obtain ⟨encoding, u, first, rest⟩ := EST.bind_ok.mp run
  obtain ⟨_, rfl⟩ := ofExcept_ok first
  split at rest <;> [skip; cases rest]
  obtain ⟨decoded, v, called, more⟩ := EST.bind_ok.mp rest
  obtain ⟨⟨message, trailing⟩, w, read, last⟩ := EST.bind_ok.mp more
  obtain ⟨rfl, rfl⟩ := ofExcept_ok read
  split at last <;> cases last
  exact ⟨encoding, trailing, called, by assumption⟩

theorem status_ok_iff (code : _root_.Grpc.StatusCode) :
    (code == .ok) = true ↔ code = .ok := by
  cases code <;> constructor <;> intro eq <;> cases eq <;> rfl

/-- Classify the returned observation before any interpretation of the payload.
The empty array in a failure record represents absent data. -/
theorem unaryResult_session {result : _root_.Grpc.CallResult}
    (run : unaryResult limit response s = .ok result t) :
    (result.status.code = .ok ∧ Decoded limit response result.message s t) ∨
    (result.status.code ≠ .ok ∧ response.data.isEmpty = true ∧ result.message = ByteArray.empty) := by
  simp only [unaryResult] at run
  split at run
  · next good =>
    obtain ⟨_, _, body, ret⟩ := EST.bind_ok.mp run
    cases ret
    exact .inl ⟨(status_ok_iff _).mp good, unaryBody_decoded body⟩
  · next bad =>
    obtain ⟨_, _, _, rest⟩ := EST.bind_ok.mp run
    split at rest <;> [skip; cases rest]
    next valid =>
      cases rest
      exact .inr ⟨mt (status_ok_iff _).mpr bad, (Bool.and_eq_true_iff.mp valid).1, rfl⟩

/-- A successful callback can be explained by one projected exchange
exactly when the retained request permits the returned payload. -/
theorem unaryResult_answered {Request : Type} (answers : Request → ByteArray → Prop)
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
