module

public import HydraEvaluationShards.ShardAuthority.Registry
public import HydraSessions.AuthorityCall
import all HydraSessions.AuthorityCall
public import HydraEvaluationLaws.Execution.ShardReportAuthority
import all HydraEvaluationLaws.Execution.ShardAuthority
import all HydraEvaluationLaws.Execution.ShardReportAuthority

/-!
Specialize the shard receipt session to the deployed controller's report and
receipt values. The controller can observe the same cut before or after a report commits.
Replacing the producer preserves committed receipts. An earlier journal check
does not authorize a fresh admission after the replacement. This model takes
the authority operation at its effect, independently of a response reaching
the caller.
-/

namespace Hydra.Controller.ShardAuthority.ReportRefinement

open Cslib
open Hydra.Controller.ShardAuthority.Ledger (Parent Report ReportResult)
open Hydra.Controller.ShardAuthority Hydra.Protocol
open Hydra.Evaluation

public abbrev Citation := ShardReportIdentity.Report Parent (List String)
  (ShardReportAuthority.Producer String String) String
public abbrev Reply := ShardReportIdentity.Reply Parent (List String)
  (ShardReportAuthority.Producer String String) String
public abbrev Frontier := ShardAuthority.State String String String String String (List String)
public abbrev History := ShardReportIdentity.State Parent (List String)
  (ShardReportAuthority.Producer String String) String
public abbrev Ledger := Frontier × History

/-- Interpret the controller's citation, retaining its parent, scope, producer
fence, ordinal, segmented job name, and positive fact. -/
@[expose] public def cite (report : Report) : Citation :=
  ⟨report.parent, report.name, (report.shard, ⟨report.assignment.epoch, report.assignment.worker⟩),
    report.ordinal, report.fact⟩

/-- The controller registers selected work using the canonical citation returned
by either successful authority outcome. -/
@[expose] public def observe : ReportResult → Reply
  | .recorded canonical | .replayed canonical => .accepted (cite canonical)
  | .conflict => .conflict
  | .unauthorized => .unauthorized

/-- The policy and input of one parent admission authority. -/
public structure Contract where
  /-- The immutable parent and its input context. -/
  parent : Parent
  /-- Interpret the obligations and evidence used by the parent authority. -/
  policy : ShardAuthority.Policy String String String String (List String)
  /-- The cited row was committed by the attributed journal for this input. -/
  boundInput : Citation → Prop

/-- Interpret the parent operation at the current ledger. Completion of the
journal check is evidence for `boundInput`. The current frontier independently
determines the effect of a fresh submission. -/
@[expose] public noncomputable def Contract.perform (contract : Contract) (ledger : Ledger)
    (submitted : Report) : Reply × Ledger :=
  let (reply, reports) := ShardReportAuthority.admit ledger.1 contract.policy.denote contract.parent
    contract.boundInput ledger.2 (cite submitted)
  (reply, ledger.1, reports)

/-- Between disconnected calls, a fresh claim at the compared epoch can
replace the child while retaining the report history. -/
@[expose] public def Contract.replacement (contract : Contract) (before after : Ledger) : Prop :=
  ∃ operation scope worker obligation, before.1.records operation = none ∧
    before.1.frontier scope = some obligation ∧
    after = ((before.1.perform contract.policy operation (.claim scope obligation.epoch worker)).2, before.2)

/-- Reuse the request and reply choreography and its local retry session at
the report receipt boundary. -/
public noncomputable abbrev Contract.network (contract : Contract) (submitted : Report) :=
  AuthorityCall.network contract.perform submitted contract.replacement

/-- A successfully delivered report receipt in the projected CSLib endpoints
carries the parent's result for the exact submitted citation. -/
public theorem exchange_trace (contract : Contract) (ledger : Ledger) (submitted : Report)
    (initial : AuthorityCall.Value Report Reply) :
    ∃ final,
      AuthorityCall.endpointLts.MTr
        (AuthorityCall.initial (fun q answer => (contract.perform ledger q).1 = answer) submitted initial)
        [.com .client .service (.request submitted : AuthorityCall.Value Report Reply),
         .com .service .client (.response submitted (contract.perform ledger submitted).1 : AuthorityCall.Value Report Reply)] final ∧
      final.store .client () = .response submitted (contract.perform ledger submitted).1 ∧
      ∀ role, final.net role = .nil :=
  AuthorityCall.exchange_trace (perform := contract.perform) ledger submitted initial

/-- Hide the parent effects to recover the submitting role's well-typed
session. Every retry sends the exact original report. -/
public theorem project_trace {contract : Contract} {submitted : Report}
    {before after : AuthorityCall.World contract.perform submitted} {events}
    (trace : (contract.network submitted).MTr before events after) :
    (AuthorityCall.caller submitted (AuthorityCall.Supports contract.perform submitted)).MTr
      before.2.phase (events.filterMap id) after.2.phase :=
  AuthorityCall.trace_projection trace

/-- The paired observations in the two sides of the cut. In both cases the
caller retries the fixed report and then observes the reported outcome. -/
public def Recovers (contract : Contract) (submitted : Report) (before after : Ledger)
    (result : ReportResult) : Prop :=
  ∃ events, events.filterMap id =
    [.call submitted, .cut submitted, .call submitted, .response submitted (observe result)] ∧
    (contract.network submitted).MTr (before, .ready) events (after, .answered (observe result))

/-- The controller can see the same submission and cut whether the report
committed or not. A replacement precedes the retry. If the first report had
committed, the retry recovers its historical citation. If it had not, the
retry cannot add a fresh predecessor receipt. The earlier journal check was
valid in both cases. Treating it as authority to write would instead accept
the stale report. -/
public theorem replacement_across_cut (contract : Contract) (ledger : Ledger) (submitted : Report)
    (operation worker : String)
    (freshClaim : ledger.1.records operation = none)
    (checked : ShardReportAuthority.Authorized ledger.1 contract.policy.denote contract.parent
      contract.boundInput (cite submitted))
    (fresh : ledger.2.receipts (cite submitted).address = none)
    (unknown : ledger.2.canonical (cite submitted).logicalKey = none) :
    let installed := (ledger.1.perform contract.policy operation
      (.claim submitted.shard submitted.assignment.epoch worker)).2
    let committed := (ledger.2.admit (cite submitted) true).2
    let replaced : Ledger := (installed, ledger.2)
    let recovered : Ledger := (installed, committed)
    contract.perform replaced submitted = (.unauthorized, replaced) ∧
      contract.perform recovered submitted = (observe (.replayed submitted), recovered) ∧
      (replaced.2.admit (cite submitted) true).1 = .accepted (cite submitted) ∧
      Recovers contract submitted ledger replaced .unauthorized ∧
      Recovers contract submitted ledger recovered (.replayed submitted) := by
  dsimp only
  let installed := (ledger.1.perform contract.policy operation
    (.claim submitted.shard submitted.assignment.epoch worker)).2
  let committed := (ledger.2.admit (cite submitted) true).2
  let replaced : Ledger := (installed, ledger.2)
  let afterCommit : Ledger := (ledger.1, committed)
  let recovered : Ledger := (installed, committed)
  obtain ⟨obligation, found, active⟩ := checked.2.2.1
  have current : obligation.epoch = submitted.assignment.epoch := active.1
  have first := ledger.2.admit_first (cite submitted) fresh unknown
  have recorded : contract.perform ledger submitted = (.accepted (cite submitted), afterCommit) := by
    classical
    simp only [Contract.perform, ShardReportAuthority.admit, ite_eq_left checked.1, decide_eq_true checked,
      afterCommit, committed]
    rw [show ledger.2.admit (cite submitted) true = (.accepted (cite submitted), committed) from
      Prod.ext first.1 rfl]
  have fenced : contract.perform replaced submitted = (.unauthorized, replaced) := by
    have denied := ShardReportAuthority.claim_fences_reports ledger.1 contract.policy operation submitted.shard
      submitted.assignment.epoch worker freshClaim obligation found current contract.parent contract.boundInput ledger.2
      (cite submitted) fresh rfl (Nat.le_refl _)
    simp [Contract.perform, replaced, installed, denied]
  have replayed : contract.perform recovered submitted = (observe (.replayed submitted), recovered) := by
    have replay := ShardReportAuthority.replay_receipt installed contract.policy.denote contract.parent
      contract.boundInput committed (cite submitted) (cite submitted) checked.1 first.2.2
    simp [Contract.perform, recovered, replay, observe]
  have replacedBefore : contract.replacement ledger replaced :=
    ⟨operation, submitted.shard, worker, obligation, freshClaim, found, by simp [replaced, installed, current]⟩
  have replacedAfter : contract.replacement afterCommit recovered :=
    ⟨operation, submitted.shard, worker, obligation, freshClaim, found, by
      simp [afterCommit, recovered, installed, current]⟩
  refine ⟨fenced, replayed, first.1, ?_, AuthorityCall.recovered_reply_trace ledger afterCommit recovered _ _
    recorded replacedAfter replayed⟩
  refine ⟨[some (.call submitted), some (.cut submitted), none, some (.call submitted), none,
    some (.response submitted .unauthorized)], rfl, ?_⟩
  open AuthorityCall.Step in
  exact .stepL (send ledger) (.stepL (cutBefore ledger) (.stepL (disconnected replacedBefore)
    (.stepL (retry replaced) (.stepL (apply fenced)
      (.stepL (deliver replaced (ShardReportIdentity.Reply.unauthorized : Reply) ⟨replaced, replaced, fenced⟩)
        .refl)))))

end Hydra.Controller.ShardAuthority.ReportRefinement
