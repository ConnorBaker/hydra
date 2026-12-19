module

/-! Pure single-request check for unary callers. -/

namespace Hydra.Protocol.AuthorityCall

/-- Check the whole input once. Only the retained request remains at runtime. -/
@[expose] public def receiveOne? {Request : Type} (messages : Array Request) :
    Option {request : Request // messages = #[request]} :=
  if h : messages.size = 1 then
    some ⟨messages[0], by
      obtain ⟨q, rfl⟩ := Array.size_eq_one_iff.mp h
      rfl⟩
  else none

end Hydra.Protocol.AuthorityCall
