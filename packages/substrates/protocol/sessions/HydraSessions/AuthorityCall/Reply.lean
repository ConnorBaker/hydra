module

public import HydraSessions.AuthorityCall

namespace Hydra.Protocol.AuthorityCall

variable {Request : Type} {Reply : Request → Type}

/-- Both projected endpoints terminate after one request and all the
listed replies, with the caller retaining the indicated answer. -/
public def Answered (answers : (r : Request) → Reply r → Prop) (request : Request)
    (old : Value Request Reply) (replies : List (Reply request)) (answer : Reply request) : Prop :=
  ∃ final : Configuration Request Reply,
    (serviceLts (Request := Request) (Reply := Reply)).MTr (initial answers request old)
      (.com .client .service (.request request : Value Request Reply) ::
        replies.map fun r => .com .service .client (.response request r : Value Request Reply)) final ∧
      final.store .client () = .response request answer ∧ ∀ role, final.net role = .nil

/-- Even an exact duplicate reply is impossible in one completed exchange. -/
public theorem answered_iff {answers : (r : Request) → Reply r → Prop} {request : Request}
    {old : Value Request Reply} {replies : List (Reply request)} {answer : Reply request} :
    Answered answers request old replies answer ↔ replies = [answer] ∧ answers request answer := by
  constructor
  · rintro ⟨final, trace, heard, done⟩
    obtain ⟨r, events, stored, _, permitted⟩ := service_completed_trace trace done
    have same := heard.symm.trans stored
    cases same
    cases replies with
    | nil => cases events
    | cons first tail =>
      cases tail with
      | nil => cases events; exact ⟨rfl, permitted⟩
      | cons => cases events
  · rintro ⟨rfl, permitted⟩
    exact service_trace permitted old

end Hydra.Protocol.AuthorityCall
