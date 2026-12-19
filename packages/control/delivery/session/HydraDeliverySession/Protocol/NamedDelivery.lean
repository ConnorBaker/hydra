module

public import HydraDelivery.NamedDelivery
public import HydraSessions.ReceiptHandoff.Retention
import all HydraDelivery.NamedDelivery
import all HydraSessions.ReceiptHandoff

namespace Hydra.Protocol.NamedDelivery

open Hydra.Controller.NamedDelivery

section Receiving

open ReceiptHandoff.Retention (attempt)

/-- Interpret the order as the protected subject and the whole report
as evidence for a single check. An active probe looks up its reference
before observing. Only installation may supply an unpinned request. -/
@[expose] public def lookup (a : Ack session) (action : Action) :
    ReceiptHandoff.Request Order String :=
  ⟨session.order, match action with
    | .probe => some a.reference
    | .observe ref => some ref
    | .install => none⟩

/-- A call compatible with a previously confirmed reference can only observe. -/
@[expose] public def Routed (expected : Option String) (p : Phase) (a : Action) : Prop :=
  match p, expected with
  | .probe, none => a = .probe
  | .install, none => a = .install
  | .observe, some r => a = .observe r
  | _, _ => False

/-- The caller's report is compatible with exactly these receiving
phases. The adapter must bind the order to the actual subject and
reference, establish the phase and supply a fresh store check. -/
public theorem receiving_iff {a : Ack session} {action : Action}
    (route : Routed session.expected p action) (before : ReceiptHandoff.Retention.Phase) :
    attempt session.order a.reference a.json before (lookup a action) =
      (some ⟨session.order, a.reference, a.json⟩, .active) ↔
      before = .active ∨ (p = .install ∧ before ≠ .released) := by
  have pin := a.pinned
  cases p <;> cases e : session.expected <;> simp [Routed, e] at route pin
  all_goals
    subst action
    cases before <;> simp_all [lookup, attempt, ReceiptHandoff.Accepts]

/-- A faithful positive decision projects to a completed unary exchange
and a legal handoff caller. A compatible message alone does not imply
that the deployed receiver was ever active. -/
public theorem handoff {a : Ack session} {action : Action}
    (route : Routed session.expected p action) (before : ReceiptHandoff.Retention.Phase)
    (allowed : before = .active ∨ (p = .install ∧ before ≠ .released)) :
    let q := lookup a action
    let ack : ReceiptHandoff.Ack Order String Lean.Json := ⟨session.order, a.reference, a.json⟩
    ReceiptHandoff.Delivered q ack ∧
      (RequestReply.caller q ReceiptHandoff.Accepts).MTr .ready
        [.request q, .response ack] (.accepted ack) := by
  have accepted := (ReceiptHandoff.Retention.projected
    ((receiving_iff (a := a) route before).mpr allowed)).2.2
  exact ⟨accepted, ReceiptHandoff.caller_iff.mpr ⟨rfl, accepted⟩⟩

end Receiving

end Hydra.Protocol.NamedDelivery
