module

public import HydraRegistryLaws.Execution.RealizationRegistration
public import HydraRegistryLaws.Protocol.JobsetRegistration
public import HydraWorkerLaws.ExecutionAuthority.CompletionSession
public import HydraNixExecutionLaws.NativeResult
public import HydraWorkerServerLaws.Grpc
public import HydraWebGatewayLaws.Jobsets.ReadObservation
public import HydraQueueLaws.Registry.RealizationInventory
public import HydraWebGatewayLaws.Jobsets.Remote
public import HydraQueueLaws.Registry.PositiveDiscovery
public import HydraWeb.Jobsets.NativeAdmission
public import HydraWeb.Jobsets.DurableEvaluator
public import HydraAdmission.EvaluationEnrollment.Selection
public import HydraEvaluationLaws.Remote.Poll
public import HydraQueueLaws.Registry.ReportMaterialization.Runtime
import all HydraRegistryLaws.Execution.RealizationRegistration
import all HydraRegistryRealizationApi.Types
import all HydraEvaluationApi.Journal
import all HydraWeb.Jobsets.NativeAdmission
import all HydraWeb.Jobsets.NativeWorker
import all HydraWeb.Jobsets.DurableEvaluator
import all HydraWebGatewayLaws.Jobsets.InvocationAllocation
import all HydraQueueLaws.Registry.ReportMaterialization.Runtime

/-! Attribution of native success references across recovery, inventory
reads for direct worker observers, and open-journal realization checks. -/

namespace Hydra.Web.Jobsets.NativeAttribution

open Hydra.Agent Hydra.Completion Hydra.Protocol.JobsetRegistration
open Hydra.Controller.JobsetRunRegistry (Allocation Run)
open Hydra.Evaluator.Journal (Attempt)
open Hydra.Agent.ExecutionAuthority.CompletionHistory (Ledger)

section Core

public abbrev Address := ByteArray × ByteArray
public abbrev Command := Service.Command Address ByteArray ByteArray
public abbrev Registry := Realization.Registration.State Attempt (List String) String ByteArray
public abbrev Intent := Realization.Registration.Intent Attempt (List String) String ByteArray
public abbrev Evaluations := GrantRecovery.State UInt64 UInt64 String

/-- Four observations within one configured registration and grant scope.
They can advance independently across a replacement. -/
public structure Cut where
  calls : List Command
  evaluations : Evaluations
  intents : Registry
  worker : Ledger

/-- One scoped trigger, a segmented selection and a decoded native reference.
The evaluator and worker use separate key spaces. -/
public structure Sample where
  address : Address
  run : Run ByteArray ByteArray
  evaluation : GrantRecovery.Request UInt64 String
  assignment : Nat
  name : List String
  output : String
  ordinal : Nat
  evidence : ByteArray
  prior : Option Nat
  handle : NativeResult.Dispatch
  bytes : ByteArray
  receipt : NativeResult.Receipt handle

public def Sample.attemptKey (x : Sample) : Key := ⟨x.run.attempt.invocation, x.run.attempt.number⟩
public def Sample.origin (x : Sample) : Realization.Registration.Origin Attempt (List String) String :=
  ⟨x.run.attempt, x.name, x.output⟩

/-- Local observations required from a gateway using the single evaluator
route. Its first operation is zero. The worker must have won its assignment.
No comparison across gateway observations occurs here. -/
public structure Seen (a : Allocation) (s : Cut) (x : Sample) : Prop where
  registered : (AllocationHistory.recover a s.calls).history x.address = some x.run
  evaluator : s.evaluations.records (x.attemptKey, 0) = some ⟨x.evaluation, .granted x.assignment⟩
  selection : s.intents.bindings x.origin = some ⟨x.ordinal, x.evidence, x.handle.key⟩
  granted : s.worker.authority.records (x.handle.key, x.handle.dispatch.operation) =
    some ⟨⟨x.handle.dispatch.claimant, x.prior, x.handle.dispatch.descriptor⟩,
      .granted x.handle.dispatch.assignment⟩
  winner : s.worker.authority.authority x.handle.key = .terminal x.handle.dispatch.assignment .succeeded
  terminal : s.worker.read x.handle.key = .terminal (.succeeded x.bytes)
  decoded : NativeResult.read x.handle x.bytes = some x.receipt
  descriptor : ∃ expected, LaunchDescriptor.decode x.handle.dispatch.descriptor = .ok (.exact expected) ∧
    expected.outputName = x.output

public def updates (upper : Nat) (s t : Registry) : Prop := ∃ i : Intent, (s.ensure upper i).2 = t

/-- Finite extensions of each history. Unchanged authorities may stutter. -/
public structure Extends (upper : Nat) (s t : Cut) : Prop where
  trigger : s.calls <+: t.calls
  evaluation : Relation.ReflTransGen GrantRecovery.State.Step s.evaluations t.evaluations
  selections : Relation.ReflTransGen (updates upper) s.intents t.intents
  completion : Relation.ReflTransGen ExecutionAuthority.CompletionHistory.Step s.worker t.worker

private theorem kept {upper : Nat} {s t : Registry} {origin binding}
    (suffix : Relation.ReflTransGen (updates upper) s t) (valid : s.Valid)
    (found : s.bindings origin = some binding) : t.Valid ∧ t.bindings origin = some binding := by
  induction suffix with
  | refl => exact ⟨valid, found⟩
  | tail _ step ih =>
    obtain ⟨i, rfl⟩ := step
    exact ⟨Realization.Registration.State.ensure_preserves_valid _ upper i ih.1,
      Realization.Registration.State.binding_preserved _ upper i _ _ ih.2⟩

public def SameRequest (x y : Sample) : Prop := x.address = y.address ∧ x.name = y.name ∧ x.output = y.output

public def Exact (x y : Sample) : Prop :=
  SameRequest x y ∧ x.run = y.run ∧ x.evaluation = y.evaluation ∧ x.assignment = y.assignment ∧
    x.ordinal = y.ordinal ∧ x.evidence = y.evidence ∧ x.prior = y.prior ∧ x.handle = y.handle ∧
    x.bytes = y.bytes ∧ x.receipt.result = y.receipt.result

variable {a : Allocation} {s t : Cut} {x y : Sample} {upper : Nat}

/-- The reported output is the name requested by the original selection. -/
public theorem Seen.output (seen : Seen a s x) : x.receipt.result.outputName = x.output := by
  obtain ⟨expected, decoded, name⟩ := seen.descriptor; exact (x.receipt.known_output decoded).2.1.trans name

private theorem projected {u v : Ledger}
    (steps : Relation.ReflTransGen ExecutionAuthority.CompletionHistory.Step u v) :
    Relation.ReflTransGen GrantRecovery.State.Step u.authority v.authority := by
  induction steps with
  | refl => exact .refl
  | @tail w _ _ step ih =>
    cases step with
    | reserve k => exact ih.tail (.reserve _ k)
    | grant k op req => exact ih.tail (.grant _ k op req)
    | resolve k c n decision => rw [Evidenced.State.resolve_forget]; exact ih.tail (.resolve _ k c n decision.status)

/-- Every historical observation survives, including the winning assignment.
No successful second read or continued physical availability is required. -/
public theorem Seen.retained (seen : Seen a s x) (steps : Extends upper s t) (valid : s.intents.Valid) :
    Seen a t x := by
  have suffix := projected steps.completion
  exact ⟨AllocationHistory.persists steps.trigger seen.registered,
    GrantRecovery.State.records_survive_steps steps.evaluation seen.evaluator,
    (kept steps.selections valid seen.selection).2,
    GrantRecovery.State.records_survive_steps suffix seen.granted,
    (ExecutionAuthority.Worker.Report.keep seen.winner suffix).1,
    ExecutionAuthority.CompletionHistory.retained steps.completion seen.terminal,
    seen.decoded, seen.descriptor⟩

/-- Repeating a scoped trigger and selection fixes the original registration,
both grants, selected report evidence, terminal reference and decoded result.
No identity of bytes, descriptors or paths is required between the reads. -/
public theorem recovered (first : Seen a s x) (second : Seen a t y) (steps : Extends upper s t)
    (valid : s.intents.Valid) (same : SameRequest x y) : Exact x y := by
  have preserved := first.retained steps valid
  have run := Option.some.inj ((same.1 ▸ preserved.registered).symm.trans second.registered)
  have hkey : x.attemptKey = y.attemptKey := by simp only [Sample.attemptKey, run]
  have eq := Option.some.inj ((hkey ▸ preserved.evaluator).symm.trans second.evaluator)
  simp only [Semantics.WithReceipts.Record.mk.injEq, GrantRecovery.Receipt.granted.injEq] at eq
  have origin : x.origin = y.origin := by simp only [Sample.origin, run, same.2.1, same.2.2]
  have bound := Option.some.inj ((origin ▸ preserved.selection).symm.trans second.selection)
  simp only [Realization.Registration.Binding.mk.injEq] at bound
  have bytes := Evidenced.Decision.succeeded.inj (Evidenced.Observation.terminal.inj
    ((bound.2.2 ▸ preserved.terminal).symm.trans second.terminal))
  have matchResult := Hydra.Agent.Grpc.Completion.read_unique (bytes ▸ first.decoded) second.decoded
  have prior := Option.some.inj ((matchResult.1 ▸ preserved.granted).symm.trans second.granted)
  simp only [Semantics.WithReceipts.Record.mk.injEq, GrantRecovery.Request.mk.injEq, true_and, and_true] at prior
  exact ⟨same, run, eq.1, eq.2, bound.1, bound.2.1, prior, matchResult.1, bytes, matchResult.2⟩

/-- Conversely the same terminal reference can belong to only one original
scoped trigger and selection across protected cuts. -/
public theorem identifies (first : Seen a s x) (second : Seen a t y) (steps : Extends upper s t)
    (valid : s.intents.Valid) (same : x.bytes = y.bytes) : Exact x y := by
  have matchResult := Hydra.Agent.Grpc.Completion.read_unique (same ▸ first.decoded) second.decoded
  obtain ⟨safe, selected⟩ := kept steps.selections valid first.selection
  have origin := safe.2 _ _ _ _ selected second.selection (congrArg (·.key) matchResult.1)
  simp only [Sample.origin, Realization.Registration.Origin.mk.injEq] at origin
  obtain ⟨_, _, allocation⟩ := a.exists_reserve
  have run := AllocationHistory.same_invocation allocation allocation (fun _ => .inl steps.trigger)
    first.registered second.registered (congrArg Attempt.invocation origin.1)
  exact recovered first second steps valid ⟨run.2.1, origin.2⟩

/-- Identical evidence, name and output across two attempts. A fresh registry
from a stale empty cut can hand out the same worker key to another run.
A registry on the same history instead preserves the first key on replay. -/
public theorem fork_reuses_key (report : ByteArray) :
    let empty : Registry := .empty 0
    let left : Intent := ⟨⟨⟨7, 0⟩, ["ci", "job"], "out"⟩, 0, report⟩
    let right : Intent := {left with origin := {left.origin with attempt := ⟨8, 0⟩}}
    let one := empty.ensure 2 left
    let two := one.2.ensure 2 right
    one.1 = .registered ⟨0, 0⟩ ∧ two.1 = .registered ⟨1, 0⟩ ∧
      (two.2.ensure 2 left).1 = .registered ⟨0, 0⟩ ∧ (empty.ensure 2 right).1 = .registered ⟨0, 0⟩ := by
  intro empty left right one two
  exact ⟨rfl, rfl, by rw [Realization.Registration.State.ensure_replay _ _ _ ⟨0, 0⟩ rfl], rfl⟩

end Core

section Inventory

open Hydra.Jobset (Build RunDetail)
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Hydra.WP
open scoped Hydra.Controller.RealizationInventory
open Hydra.Controller.RealizationInventory (mapped Reflects)

variable {service : RemoteService} {s t : World}

/-- Each inspected registration has exactly the original scalar worker response
before the receiving check decides whether to expose its path. -/
public theorem inspected {observed : Option RunObservation} {worker : NativeWorker.Observer}
    {row : SelectedIntent × Key} {result : NativeFamily.Row}
    (installed : Hydra.Web.Jobsets.Stores.worker (RemoteService.stores service) = some worker)
    (call : Hydra.Web.Jobsets.readNative worker observed row s = .ok result t) :
    result.intent = row.1 ∧ result.key = row.2 ∧
    RemoteService.readUnreserved service observed row.1 row.2 s = .ok result.build t := by
  open Hydra.WP Std.WP in
  apply Triple.of_ok call; unfold Hydra.Web.Jobsets.readNative
  set_option experimental.vcgen true in vcgen <;> subst_vars
  · rfl
  · rfl
  · unfold RemoteService.readUnreserved NativeWorker.Observer.observePublication; dsimp only
    erw [EIO.bind_of_ok _ ‹WorkEvidence.decode _ _ = _›]; simp only [installed, bind_assoc]
    erw [EIO.bind_of_ok _ ‹worker.inspect _ _ _ _ = _›]; simp only [pure_bind]; exact EIO.pure_eq _ _

/-- Invert the installed native run read, retaining the exact requests,
inspections and family decision that supplied the displayed builds. -/
public theorem family_read {receipt : DurableReceipt} {shown : DurableService.Displayed receipt}
    {pool : NativeWorker.Pool} (direct : RemoteService.scheduled service = none)
    (unreserved : Hydra.Web.Jobsets.Stores.reservedPublication (RemoteService.stores service) = none)
    (worker : Hydra.Web.Jobsets.Stores.worker (RemoteService.stores service) = some pool.observer)
    (h : Hydra.Web.Jobsets.RemoteService.readRun service receipt s = .ok shown t) :
    ∃ all observed u v rows withheld a b c,
      (Hydra.Web.Jobsets.Stores.intents (RemoteService.stores service)).observe u = .ok all v ∧
      (all.filter (·.1.origin.attempt == receipt.attempt)).mapM
          (Hydra.Web.Jobsets.readNative pool.observer observed) a = .ok rows b ∧
      NativeFamily.unavailable pool.observer.destination receipt.binding.selections rows b = .ok withheld c ∧
      shown.val.builds = rows.map (fun row => NativeFamily.display withheld row.build) := by
  obtain ⟨observed, all, u, v, _, a, _, _, _, _, read, _, hbranch, hfin⟩ :=
    RemoteService.readRun_unscheduled_builds direct h
  unfold readUnscheduledPending at hbranch; rw [direct, unreserved, worker] at hbranch
  obtain ⟨rows, _, first, hbranch⟩ := EIO.bind_ok hbranch
  obtain ⟨withheld, c', family, done⟩ := EIO.bind_ok hbranch; obtain ⟨rfl, rfl⟩ := EIO.pure_ok done
  have pairs := mapped hfin; rw [Array.toList_map, List.forall₂_map_left_iff] at pairs
  refine ⟨all, observed, u, v, rows, withheld, _, _, c', read, first, family,
    Array.ext (by simpa [displayRun, ← Array.length_toList] using pairs.length_eq.symm) fun i hi1 hi2 => ?_⟩
  obtain ⟨_, _, same⟩ := pairs.get (by simpa using hi2) (by simpa [displayRun] using hi1)
  simpa [displayRun, List.get_eq_getElem] using (BaseIO.pure_mk_iff.mp (EIO.lift_BaseIO_ok same)).1.symm

private theorem same (x y : Attempt) : (x == y) = true ↔ x = y := by
  change (x.invocation == y.invocation && x.number == y.number) = true ↔ _; cases x; cases y; simp

private theorem worker_selection {observed : Option RunObservation} {row : SelectedIntent × Key}
    {build : Build} {pool : NativeWorker.Pool}
    (_worker : Hydra.Web.Jobsets.Stores.worker (RemoteService.stores service) = some pool.observer)
    (read : RemoteService.readUnreserved service observed row.1 row.2 s = .ok build t) :
    build.selection = ⟨row.1.origin.name, row.1.origin.selection⟩ := by
  open Hydra.WP Std.WP in
  apply Triple.of_ok read; unfold RemoteService.readUnreserved
  set_option experimental.vcgen true in vcgen <;> subst_vars <;> rfl

/-- One row of the original inventory and the build returned by its direct
read. A same-attempt row can still carry the wrong registration key. -/
public structure ReadRow (service : RemoteService) (observed : Option RunObservation)
    (all : Array (SelectedIntent × Key)) (receipt : DurableReceipt) (row : SelectedIntent × Key) (build : Build) : Prop where
  member : row ∈ all
  attempt : row.1.origin.attempt = receipt.attempt
  selection : build.selection = ⟨row.1.origin.name, row.1.origin.selection⟩
  inspected : ∃ a b raw withheld, RemoteService.readUnreserved service observed row.1 row.2 a = .ok raw b ∧
    NativeFamily.display withheld raw = build

/-- A visible path was already present in exactly this scalar response. -/
public theorem ReadRow.called {observed all receipt row build path}
    (record : ReadRow service observed all receipt row build) (visible : build.outputPath = some path) :
    ∃ a b, RemoteService.readUnreserved service observed row.1 row.2 a = .ok build b := by
  obtain ⟨a, b, _, _, read, rfl⟩ := record.inspected
  unfold NativeFamily.display at *; split <;> try exact ⟨a, b, read⟩
  split <;> first | exact ⟨a, b, read⟩ | simp_all

/-- Historical builds use the exact sequence of observed registrations
for this attempt, even while accounting is pending. The page and inventory
are separate reads. This law does not validate either provider. -/
public theorem history {project jobset epoch : String} {id : Nat} {detail : RunDetail} {pool : NativeWorker.Pool}
    (direct : RemoteService.scheduled service = none)
    (unreserved : Hydra.Web.Jobsets.Stores.reservedPublication (RemoteService.stores service) = none)
    (worker : Hydra.Web.Jobsets.Stores.worker (RemoteService.stores service) = some pool.observer)
    (read : (RemoteService.durable service).readHistory (RemoteService.targets service)
      (Hydra.Web.Jobsets.RemoteService.readRun service) project jobset epoch id s = .ok (some detail) t) :
    ∃ rows r receipt shown all observed u v,
      (RemoteService.durable service).inventoryPage (project, jobset) (id - 1).toUInt64 1 s = .ok rows r ∧
      rows[0]? = some receipt ∧ receipt.attempt.invocation.toNat = id ∧
      receipt.binding.producer.historyEpoch = some epoch ∧
      Hydra.Web.Jobsets.RemoteService.readRun service receipt r = .ok shown t ∧
      detail = ⟨project, jobset, epoch, receipt.binding.selections, shown.val, DurableService.restartParent receipt⟩ ∧
      (Hydra.Web.Jobsets.Stores.intents (RemoteService.stores service)).observe u = .ok all v ∧
      List.Forall₂ (ReadRow service observed all receipt)
        (all.filter (·.1.origin.attempt == receipt.attempt)).toList detail.run.builds.toList := by
  obtain ⟨_, _, _, rows, r, receipt, shown, page, first, inv, epoch, seen, rfl⟩ := DurableService.history_iff.mp read
  obtain ⟨all, observed, u, v, _, withheld, _, _, _, raw, details, _, shownRows⟩ := family_read direct unreserved worker seen
  have pairs := mapped details
  refine ⟨rows, r, receipt, shown, all, observed, u, v, page, first, inv, epoch, seen, rfl, raw, ?_⟩
  change List.Forall₂ _ _ shown.val.builds.toList; rw [shownRows, Array.toList_map, List.forall₂_map_right_iff]
  refine List.forall₂_iff_get.mpr ⟨pairs.length_eq, fun i left right => ?_⟩
  obtain ⟨a, b, called⟩ := pairs.get left right
  have mem := List.get_mem _ (⟨i, left⟩ : Fin (all.filter (·.1.origin.attempt == receipt.attempt)).toList.length)
  rw [Array.mem_toList_iff, Array.mem_filter] at mem; have read := (inspected worker called).2.2
  refine ⟨mem.1, (same ..).mp mem.2, ?_, a, b, _, withheld, read, rfl⟩
  rw [← worker_selection worker read]; unfold NativeFamily.display
  split <;> try rfl
  split <;> rfl

/-- Given sound inventory rows and the same attempt and segmented
selection, the gateway read the original ordinal, evidence and key.
No assumption of distinct evidence or completeness is needed. -/
public theorem Seen.read_item {a : Controller.JobsetRunRegistry.Allocation} {cut : Cut} {x : Sample}
    {observed : Option RunObservation} {all : Array (SelectedIntent × Key)} {receipt : DurableReceipt}
    {row : SelectedIntent × Key} {build : Build}
    (seen : Seen a cut x) (shown : ReadRow service observed all receipt row build)
    (reflected : Reflects cut.intents all) (run : receipt.attempt = x.run.attempt)
    (selected : build.selection = ⟨x.name, x.output⟩) {path} (visible : build.outputPath = some path) :
    row = (⟨x.origin, x.ordinal, x.evidence⟩, x.handle.key) ∧
    ∃ u v, RemoteService.readUnreserved service observed ⟨x.origin, x.ordinal, x.evidence⟩
      x.handle.key u = .ok build v := by
  have origin : row.1.origin = x.origin := by
    have attempt := shown.attempt.trans run; have choice := shown.selection.symm.trans selected
    rcases row with ⟨⟨⟨_, _, _⟩, _, _⟩, _⟩; simp_all [Sample.origin]
  have stored := reflected _ shown.member; rw [origin, seen.selection] at stored
  rcases row with ⟨⟨_, _, _⟩, _⟩; cases stored; cases origin; exact ⟨rfl, shown.called visible⟩

end Inventory

section Open

open Hydra.Controller Hydra.Evaluator
open RemoteEvaluationWork (Descriptor)
open ReportMaterialization Hydra.WP EvaluationAdmission

variable {r : DurableReceipt} {x : Sample} {scope : Scope} {token authority : String}
  {pool : Pool} {endpoint : Grpc.Endpoint} {reconstructionBytes : Nat} {p : Producer} {s t u v : World}

/-- An open-journal check requires the exact grant prepared from the
decoded registration. A historical grant alone confers no launch permission. -/
public theorem checked_grant (decoded : DurableService.Decodes scope token x.run r)
    (issued : pool.forRun authority endpoint r reconstructionBytes s = .ok p t)
    (checked : p.checkOpen u = .ok () v) :
    ∃ work : Descriptor, ∃ assignment,
      let call : RemoteEvaluationWork.GrantCall := ⟨x.attemptKey, 0, ⟨0, none, work.encode⟩⟩
      Producer.call p = call ∧
      (Producer.store p).lookupGrantReceipt call.key call.operation call.request u =
        .ok (some (.recorded (.granted assignment))) v ∧
      r.binding.producer.authority = some authority ∧ work.attempt = x.run.attempt ∧ work.authority = authority ∧
      work.profile = r.binding.producer.profile ∧ work.profileBinding.toUTF8 = r.binding.producer.journalSource ∧
      some work.operation = r.binding.producer.operation ∧ work.source = r.binding.producer.reportSource := by
  obtain ⟨auth, _, work, hop, made, grant⟩ := EvaluationAdmission.forRun_exact issued
  obtain ⟨attempt, journal, profile, bytes, same, src, _⟩ := EvaluationEnrollment.created made
  unfold Producer.checkOpen at checked; obtain ⟨_, _, looked, ok⟩ := EIO.bind_ok checked
  split at ok; case h_2 => exact (EIO.throw_ok_absurd ok).elim
  obtain ⟨_, rfl⟩ := EIO.pure_ok ok; change p.call = _ at grant; rw [grant] at looked
  simp only [Sample.attemptKey, ← decoded.attempt]
  exact ⟨work, _, grant, looked, auth, attempt, journal, profile, bytes,
    hop.symm ▸ congrArg some same, by rw [ProducerBinding.reportSource, hop, src]⟩

local notation "Event" => Iets.Report × String
local notation "Row" => Journal.ReportAt Event
local notation "Table" => Ingestion.ReportTable Nat String (Array String) Iets.Job Iets.Diagnostic EvaluationOutcome
local notation "Citation" => AcceptedReport Nat String (Array String)

private def interpret (event : Event) := (event.1.name, event.1.result)
private def select (run : DurableReceipt) (c : Citation) := run.selectedOutputs c.name (c.job.outputs.map Prod.fst)
private def evidence (c : Citation) (_ : String) := WorkEvidence.encode c.job.drvPath c.job.outputs

/-- One configured output of a positive report, with the complete output
array in its evidence. Unknown output paths remain admissible. -/
public def Positive (run : DurableReceipt) (row : Row) (item : Intent) : Prop :=
  ∃ job rule path, row.report.1.result = .ok job ∧ rule ∈ run.binding.selections ∧
    rule.name = row.report.1.name ∧ (rule.output, path) ∈ job.outputs ∧
    item = ⟨⟨run.attempt, row.report.1.name, rule.output⟩, row.ordinal, WorkEvidence.encode job.drvPath job.outputs⟩

private theorem offered {table next : Table} {row : Row} {item : Intent} {citation : Option Citation}
    (accepted : Core.selectRow observeJob r.attempt table ⟨row.ordinal, interpret row.report⟩ = .ok (next, citation))
    (member : item ∈ Runtime.requests (select r) evidence citation) : Positive r row item := by
  cases citation with
  | none => contradiction
  | some c =>
    obtain ⟨_, selected, rfl⟩ := List.mem_map.mp member
    obtain ⟨rule, valid, rfl⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp selected)
    obtain ⟨mem, agrees⟩ := Array.mem_filter.mp valid
    simp only [Bool.and_eq_true, beq_iff_eq, Array.contains_iff_mem, Array.mem_map] at agrees
    obtain ⟨name, ⟨out, path⟩, declared, eq⟩ := agrees; cases (eq : out = rule.output)
    unfold Core.selectRow at accepted; dsimp only [interpret] at accepted; split at accepted
    · cases result : row.report.1.result <;> rw [result] at accepted <;> cases accepted
      exact ⟨_, rule, path, result, mem, name, declared, rfl⟩
    · cases accepted
    · split at accepted <;> try contradiction
      split at accepted <;> cases accepted
    · contradiction

private theorem selectRow_kept {before next : Table} {row : Row} {citation : Option Citation}
    (step : Core.selectRow observeJob r.attempt before ⟨row.ordinal, interpret row.report⟩ = .ok (next, citation)) :
    next.source = before.source ∧
    (∀ (n : List String) a, before.reports[n]? = some a → next.reports[n]? = some a) ∧
    (citation ≠ none → next.reports[row.report.1.name]? = some row.report.1.result) := by
  cases phase : before.phase with
  | sealed => simp [Core.selectRow, Ingestion.ReportTable.offer, phase, Evaluation.Phase.offerDisposition] at step
  | «open» =>
    cases prior : before.reports[row.report.1.name]? with
    | none =>
      simp [Core.selectRow, interpret, Ingestion.ReportTable.offer, phase, prior, Evaluation.Phase.offerDisposition] at step
      rw [← step.1]; exact ⟨rfl, fun n a found => by
        have ne : row.report.1.name ≠ n := fun same => by rw [← same, prior] at found; contradiction
        simp [Std.HashMap.getElem?_insert, ne, found], by simp⟩
    | some old =>
      have same : before = next ∧ citation = none := by
        cases old <;> cases e : row.report.1.result <;>
          simp [Core.selectRow, interpret, Ingestion.ReportTable.offer, phase, prior,
            Evaluation.Phase.offerDisposition, e] at step <;> split_ifs at step <;> simp_all
      simp [← same.1, same.2]

private theorem from_rows {before after : Table × List Intent} {rows : List Row}
    (fold : rows.foldlM (Runtime.appendRow interpret observeJob r.attempt (select r) evidence) before = some after) :
    after.1.source = before.1.source ∧
    (∀ (n : List String) a, before.1.reports[n]? = some a → after.1.reports[n]? = some a) ∧
    ∀ item ∈ after.2, item ∈ before.2 ∨ ∃ row ∈ rows, Positive r row item ∧
      after.1.reports[row.report.1.name]? = some row.report.1.result := by
  induction rows generalizing before with
  | nil => cases fold; simp
  | cons row rows ih =>
    rw [List.foldlM_cons] at fold; unfold Runtime.appendRow at fold
    cases step : Core.selectRow observeJob r.attempt before.1 ⟨row.ordinal, interpret row.report⟩ with
    | error => rw [step] at fold; cases fold
    | ok pair =>
      rw [step] at fold; obtain ⟨source, retain, here⟩ := selectRow_kept step
      obtain ⟨same, later, selected⟩ := ih (before := (pair.1, before.2 ++ Runtime.requests (select r) evidence pair.2)) fold
      refine ⟨same.trans source, fun n a found => later n a (retain n a found), fun item mem => ?_⟩
      rcases selected item mem with old | ⟨other, there, pos⟩
      · rcases List.mem_append.mp old with old | fresh
        · exact .inl old
        · exact .inr ⟨row, .head _, offered step fresh, later _ _ (here (fun eq => by rw [eq] at fresh; contradiction))⟩
      · exact .inr ⟨other, .tail _ there, pos⟩

local notation "Checkpoint" => Core.State ByteArray Nat String (Array String) Event Iets.Job Iets.Diagnostic EvaluationOutcome
local notation "Progress" => Core.Progress ByteArray Nat String (Array String) Event Iets.Job Iets.Diagnostic EvaluationOutcome String ByteArray
local notation "Register" => RealizationHandoff.Registry Journal.Attempt (List String) String ByteArray
local notation "Note" => Intent → Completion.Key → IO Unit
local notation "Reader" => Journal.Reader ByteArray Event EvaluationOutcome

variable {registry : Register} {note : Note}

private theorem notified {receipts : List (Intent × Completion.Key)} {item : Intent} {key : Completion.Key}
    (rounds : Runtime.Rounds registry note s receipts t) (mem : (item, key) ∈ receipts) :
    ∃ a b c, registry.ensure item a = .ok (.registered key) b ∧ note item key b = .ok () c := by
  induction rounds with
  | nil => contradiction
  | push _ reg got ih =>
    rcases List.mem_append.mp mem with old | last
    · exact ih old
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp last); exact ⟨_, _, _, reg, got⟩

/-- The successful materializer step specialized to the ordinary Iets
gateway. An independent check must supply the reader for this producer. -/
public def Applied (run : DurableReceipt) (prior : Checkpoint) (reader : Reader) (limit : Nat)
    (reg : Register) (callback : Note) (progress : Progress) (a b : World) : Prop :=
  prior.cursor.attempt = run.attempt ∧ prior.cursor.source = run.binding.producer.reportSource ∧
  prior.cursor.outcome = none ∧
  Core.step reader interpret observeJob reg prior limit (select run) evidence callback a = .ok (.ok progress) b

variable {reader : Reader} {prior : Checkpoint} {limit : Nat} {progress : Progress} {a b : World}

/-- Each returned pair came from an actual page of the supplied reader,
a selected positive job, a registration reply and a returning callback. -/
public theorem Applied.positive {item : Intent} {key : Completion.Key}
    (applied : Applied r prior reader limit registry note progress a b)
    (issued : (item, key) ∈ progress.registrations) :
    (∃ page stop, reader.readPage r.attempt prior.cursor.next limit a = .ok (.page page) stop ∧
      page.attempt = r.attempt ∧ page.source = r.binding.producer.reportSource ∧
      ∃ row ∈ page.reports, Positive r row item ∧
        progress.state.table.source = prior.table.source ∧
        progress.state.table.reports[row.report.1.name]? = some row.report.1.result) ∧
    (∃ i j k, registry.ensure item i = .ok (.registered key) j ∧ note item key j = .ok () k) := by
  obtain ⟨att, src, active, step⟩ := applied
  obtain ⟨_, stop, _, poll, fold, rounds, _, saved⟩ := Runtime.step_returns _ _ _ _ _ _ _ _ _ _ step
  obtain ⟨_, page, read, accepted, same, _⟩ := Remote.Poll.observed active poll
  rw [att] at read fold; rw [same] at fold
  have got := Array.mem_toList_iff.mpr issued
  obtain ⟨source, _, entries⟩ := from_rows fold
  obtain old | ⟨row, found, positive, retained⟩ := entries item (List.mem_map.mpr ⟨_, got, rfl⟩)
  · contradiction
  refine ⟨⟨page, stop, read, accepted.sameAttempt.trans att, accepted.sameSource.trans src,
    row, Array.mem_toList_iff.mp found, positive, ?_, ?_⟩, notified rounds got⟩ <;> [rw [saved]; rw [saved]] <;>
    split <;> first | exact source | exact retained

/-- An equal report body at the same ordinal cannot justify a returned
registration from a page carrying a different attributed operation. -/
public theorem Applied.operation {item : Intent} {key : Completion.Key} {first other profile : ByteArray}
    {page : Journal.Page ByteArray Event EvaluationOutcome} {stop : World}
    (applied : Applied r prior reader limit registry note progress a b)
    (issued : (item, key) ∈ progress.registrations) (original : r.binding.producer.operation = some first)
    (valid : Profiles.validOperation first) (otherValid : Profiles.validOperation other)
    (read : reader.readPage r.attempt prior.cursor.next limit a = .ok (.page page) stop)
    (attributed : page.source = Profiles.journalBinding profile (some other)) : first = other := by
  obtain ⟨⟨_, _, got, _, source, _⟩, _⟩ := applied.positive issued
  rw [read] at got; cases got; rw [ProducerBinding.reportSource, original] at source
  exact (Profiles.journalBinding_attributed_eq valid otherValid (source.symm.trans attributed)).2

/-- The grant lookup and one returned registration must both be represented
in the cut. The lookup need not be a current dispatch. -/
public structure Reflected (cut : Cut) (producer : Producer) (u v : World) (reg : Register)
    (item : Intent) (key : Completion.Key) : Prop where
  evaluator : ∀ call n, Producer.call producer = call →
    (Producer.store producer).lookupGrantReceipt call.key call.operation call.request u =
      .ok (some (.recorded (.granted n))) v →
    cut.evaluations.records (call.key, call.operation) = some ⟨call.request, .granted n⟩
  intent : (∃ i j, reg.ensure item i = .ok (.registered key) j) →
    cut.intents.bindings item.origin = some ⟨item.ordinal, item.evidence, key⟩

/-- A retained native success whose worker key occurs in the successful
step traces to this scoped run, its evaluator grant and its selected
positive row. The valid registry identifies the intent by key. No equality
of work evidence or report contents across observations is assumed. -/
public theorem Seen.from_open {allocation : JobsetRunRegistry.Allocation} {cut : Cut} {item : Intent}
    (seen : Seen allocation cut x) (valid : cut.intents.Valid)
    (address : x.address = (DurableService.scopeBytes scope, token.toUTF8))
    (decoded : DurableService.Decodes scope token x.run r)
    (issued : pool.forRun authority endpoint r reconstructionBytes s = .ok p t)
    (checked : p.checkOpen u = .ok () v) (reflected : Reflected cut p u v registry item x.handle.key)
    (applied : Applied r prior reader limit registry note progress a b)
    (selected : (item, x.handle.key) ∈ progress.registrations) :
    ∃ work : Descriptor, ∃ page stop row job path,
      (Protocol.JobsetRegistration.AllocationHistory.recover allocation cut.calls).history
        (DurableService.scopeBytes scope, token.toUTF8) = some x.run ∧
      x.evaluation = ⟨0, none, work.encode⟩ ∧ Producer.call p = ⟨x.attemptKey, 0, x.evaluation⟩ ∧
      (Producer.store p).lookupGrantReceipt x.attemptKey 0 x.evaluation u =
        .ok (some (.recorded (.granted x.assignment))) v ∧
      work.attempt = x.run.attempt ∧ work.authority = authority ∧ r.binding.producer.authority = some authority ∧
      work.profile = r.binding.producer.profile ∧ work.profileBinding.toUTF8 = r.binding.producer.journalSource ∧
      some work.operation = r.binding.producer.operation ∧
      reader.readPage work.attempt prior.cursor.next limit a = .ok (.page page) stop ∧
      page.attempt = work.attempt ∧ page.source = work.source ∧ row ∈ page.reports ∧
      row.ordinal = x.ordinal ∧ row.report.1.name = x.name ∧ row.report.1.result = .ok job ∧
      (x.output, path) ∈ job.outputs ∧
      progress.state.table.interpret.result.membership x.name = some (prior.table.source, job) ∧
      (∃ rule ∈ r.binding.selections, rule.name = x.name ∧ rule.output = x.output) ∧
      x.evidence = WorkEvidence.encode job.drvPath job.outputs ∧
      x.receipt.result.outputName = x.output ∧ item = ⟨x.origin, x.ordinal, x.evidence⟩ ∧
      ∃ i j k, registry.ensure item i = .ok (.registered x.handle.key) j ∧ note item x.handle.key j = .ok () k := by
  obtain ⟨work, assignment, uses, looked, auth, att, owner, profile, bytes, op, source⟩ :=
    checked_grant decoded issued checked
  have eq := Option.some.inj (seen.evaluator.symm.trans (reflected.evaluator _ _ uses looked))
  simp only [Semantics.WithReceipts.Record.mk.injEq, Completion.GrantRecovery.Receipt.granted.injEq] at eq
  obtain ⟨⟨page, stop, read, attempt, journal, row, member, positive, sourceEq, retained⟩, i, j, k, ensured, callback⟩ :=
    applied.positive selected
  have registered := reflected.intent ⟨_, _, ensured⟩
  have origin := valid.2 _ _ _ _ registered seen.selection rfl; rw [origin] at registered
  have same := Option.some.inj (registered.symm.trans seen.selection)
  simp only [Realization.Registration.Binding.mk.injEq] at same
  have exactItem : item = ⟨x.origin, x.ordinal, x.evidence⟩ := by rw [← origin, ← same.1, ← same.2.1]
  obtain ⟨job, rule, path, result, configured, name, present, rfl⟩ := positive
  simp only [Sample.origin, Realization.Registration.Origin.mk.injEq] at origin
  rw [decoded.attempt, ← att] at read attempt
  refine ⟨work, page, stop, row, job, path, address ▸ seen.registered, eq.1, eq.1 ▸ uses,
    eq.1 ▸ eq.2 ▸ looked, att, owner, auth, profile, bytes, op, read, attempt, journal.trans source.symm,
    member, same.1, origin.2.1, result, origin.2.2 ▸ present, ?_,
    ⟨rule, configured, name.trans origin.2.1, origin.2.2⟩, same.2.1.symm, seen.output, exactItem, i, j, k, ensured, callback⟩
  apply (Evaluation.Result.membership_iff_lookup _ _ _ _).mpr
  refine ⟨sourceEq.symm, (Evaluation.Discovery.lookup_present_iff _ _ _).mpr ?_⟩; rwa [result, origin.2.1] at retained

end Open

end Hydra.Web.Jobsets.NativeAttribution
