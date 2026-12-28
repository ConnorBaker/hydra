module

public import HydraWebGatewayLaws.Jobsets.NativeAttribution.Browser
public import HydraJobsetSession.Protocol.JobsetGateway
public import HydraSessions.AuthorityCall
import all HydraWebGatewayLaws.Http.Endpoint

namespace Hydra.Web.Jobsets.NativeAttribution
open Hydra.WP Hydra.Web.Http.Observation Hydra.Protocol Hydra.Jobset
open Hydra.Protocol.JobsetGateway AuthorityCall

/-- One command, its projected global exchange, and its role-local policy.
A new GET after an outage uses a fresh invocation: a cut does not constitute
an answer or authorize a second send on this one. -/
public def HistoricalSession (service : Service) (s : WP.World) (command : Command)
    (answer : Result command) : Prop :=
  let replies := dispatched service s
  let localCall := caller command replies JobsetGateway.retryable
  (∀ role, Sessions.StraightLine.project role (exchange replies) = some (endpoints replies role)) ∧
  Delivered replies command answer ∧
  localCall.MTr .ready [.call command, .response command answer] (.answered answer) ∧
  localCall.MTr .ready [.call command, .cut command] .uncertain ∧
  ∀ events phase, localCall.MTr .uncertain events phase → events = [] ∧ phase = .uncertain

/-- Both sides of the outage use the exact retained handle. The response is
checked at its command index, not by equating JSON renderings. Even if an
invocation number is reused elsewhere, scope and epoch still have to match. -/
public theorem OutageReads.exchangeAt {address front registry forRun original raw expected ledger requests occurrence order}
    (trial : OutageReads address front registry forRun original raw expected ledger requests occurrence order)
    (live : Bool) (g : Fin 2) (k : Fin 3) :
    let r := (original k).receipt
    ∃ i s epoch detail, ∃ valid : RunDetail.corresponds r.scope.1 r.scope.2 epoch r.attempt.invocation.toNat detail,
      order live i = (g, k) ∧
      requests (occurrence live i) = some (address g, r.scope, DurableService.handle r, s) ∧
      r.binding.producer.historyEpoch = some epoch ∧ detail.run.source = r.binding.source ∧
      detail.selections = r.binding.selections ∧ detail.parent = DurableService.restartParent r ∧
      detail.run.evaluation.status = .succeeded ∧ (live = false → detail.run.status = .pending) ∧
      let service := front (address g) r.scope
      HistoricalSession service s (.run r.scope.1 r.scope.2 epoch r.attempt.invocation.toNat)
        (.observed (some (⟨detail, valid⟩, service.logsEnabled))) := by
  obtain ⟨i, ⟨slot, s, req, read⟩, _⟩ := trial.coverage live g k
  obtain ⟨epoch, detail, t, pinned, run, valid, src, selected, parent, eval, offline⟩ := read.status
  let r := (original k).receipt
  let f := front (address g) r.scope
  let cmd := Command.run r.scope.1 r.scope.2 epoch r.attempt.invocation.toNat
  let answer := Result.observed (command := cmd) (some (⟨detail, valid⟩, f.logsEnabled))
  have actual : dispatched f s cmd answer := ⟨t, (run_iff _).mpr ⟨run, by simp⟩⟩
  exact ⟨i, s, epoch, detail, valid, slot, req, pinned, src, selected, parent, eval, fun x => (offline x).1,
    Sessions.RequestReplyChoreo.endpoint_projection Role.client Role.service (by decide) _, delivered_iff.mpr actual,
    response_trace actual, cut_trace .., fun _ _ trace => cut_ends rfl trace⟩

end Hydra.Web.Jobsets.NativeAttribution
