module

public import HydraSessions.AuthorityCall
public import HydraProtocolApi.AuthorityCall.Unary

namespace Hydra.Protocol.AuthorityCall

variable {Request : Type}

/-- The complete input reaches the projected service's reply phase.
Receiving needs no assumption about the answer or the initial service cell. -/
public def Received (messages : Array Request) (request : Request) : Prop :=
  ∀ {Reply : Type} (answers : Request → Reply → Prop) (old : Value Request Reply),
    (serviceLts (Request := Request) (Reply := Reply)).MTr (initial answers request old)
      (messages.toList.map fun q => .com .client .service (.request q : Value Request Reply)) (afterRequest answers request)

public theorem received_iff {messages : Array Request} {request : Request} :
    Received messages request ↔ messages = #[request] := by
  constructor
  · intro received
    exact (request_trace_iff messages).mp (received (fun _ (_ : Unit) => True) (.request request))
  · intro single _ _ _
    exact (request_trace_iff messages).mpr single

/-- Check the whole input once. Only the retained request remains at runtime. -/
@[expose] public def receive? (messages : Array Request) :
    Option {request // Received messages request} :=
  if h : messages.size = 1 then
    some ⟨messages[0], received_iff.mpr (by
      obtain ⟨q, rfl⟩ := Array.size_eq_one_iff.mp h
      rfl)⟩
  else none

/-- No request is returned exactly when the input cannot reach the reply phase. -/
public theorem receive_none_iff (messages : Array Request) :
    receive? messages = none ↔ ¬ ∃ q, Received messages q := by
  simp only [received_iff, ← Array.size_eq_one_iff, receive?]
  split <;> simp_all

end Hydra.Protocol.AuthorityCall
