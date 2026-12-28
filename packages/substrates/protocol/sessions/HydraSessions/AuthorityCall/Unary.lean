module

public import HydraSessions.AuthorityCall
public import HydraProtocolApi.AuthorityCall.Unary

namespace Hydra.Protocol.AuthorityCall

variable {Request : Type}

/-- The complete input reaches the projected service's reply phase.
Receiving needs no assumption about the answer or the initial service cell. -/
public def Received (messages : Array Request) (request : Request) : Prop :=
  ∀ {Reply : Request → Type} (answers : (r : Request) → Reply r → Prop) (old : Value Request Reply),
    (serviceLts (Request := Request) (Reply := Reply)).MTr (initial answers request old)
      (messages.toList.map fun q => .com .client .service (.request q : Value Request Reply)) (afterRequest answers request)

public theorem received_iff {messages : Array Request} {request : Request} :
    Received messages request ↔ messages = #[request] := by
  constructor
  · intro received
    exact (request_trace_iff messages).mp (received (fun _ (_ : Unit) => True) (.request request))
  · intro single _ _ _
    exact (request_trace_iff messages).mpr single

end Hydra.Protocol.AuthorityCall
