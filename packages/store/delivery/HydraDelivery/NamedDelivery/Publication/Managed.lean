module

public import HydraDelivery.NamedDelivery.Publication
public import HydraNixExecution.NativeResult
public import HydraRegistryRealizationApi.RealizationRegistration
public import HydraWorker.NamedAuthority
import HydraWorker.ReservationScope.Core

/-! Shared projection for an issuer and its historical reader. The caller
authenticates the original trigger, complete selected intent, single
enrolled offer and terminal receipt in one protected pair of histories. -/

namespace Hydra.Controller.NamedDelivery.Publication.Managed

open Lean Hydra.Agent RealizationHandoff

/-- The original registration namespace is an opaque identifier of the form
`/managed/<evaluation origin>`. Never open it as a database or use it to
route a read. Supply the independently checked registration origin here.
The complete citation bytes retain both rosters and the producer grant. -/
public def query (origin project jobset trigger receiver : String) (route : NamedAuthority.Route)
    (registration : Json) (item : SelectedIntent) {h : Control.DispatchHandle}
    (receipt : NativeResult.Receipt h .named) : Except String Query := do
  let a := item.origin.attempt
  let d := h.dispatch
  let result := receipt.result
  unless a.number == 0 && ReservationScope.valid origin && route.claimant == d.claimant &&
      result.outputName == item.origin.selection && registration != .null do
    throw "wrong managed publication occurrence"
  let some evidence := String.fromUTF8? item.evidence | throw "invalid managed publication citation"
  let (_, work) ← LaunchDescriptor.NamedCapacity.interpret d.descriptor
  let selection : Issuance.Selection := ⟨"/managed/" ++ origin, project, jobset, trigger,
    toString a.invocation, item.origin.name, item.origin.selection⟩
  let citation : Issue.Citation := ⟨route.history, route.scope, h.key.request, h.key.generation,
    selection.job, selection.output, result.derivationPath, work.outputPath,
    #[⟨d.operation, d.claimant, d.descriptor⟩]⟩
  return ⟨selection, a.number, citation, toJson (item.ordinal, evidence), h, receiver,
    some result.path, some registration⟩

/-- A receiver call is allowed only for an order with the same complete
root identity as the original terminal receipt. The order check validates
the worker's closure and its retained source reference. -/
public def permits (expected : Store.PublicationEvidence.Artifact) (order : Order) : Bool :=
  order.check.toOption.any fun claim => decide (claim.root = expected)

/-- The authorized root includes path, NAR hash and NAR size. -/
public theorem permits_iff {expected order} :
    permits expected order ↔ ∃ claim, order.check = .ok claim ∧ claim.root = expected := by
  unfold permits
  cases order.check <;> simp [Except.toOption, Option.any]

end Hydra.Controller.NamedDelivery.Publication.Managed
