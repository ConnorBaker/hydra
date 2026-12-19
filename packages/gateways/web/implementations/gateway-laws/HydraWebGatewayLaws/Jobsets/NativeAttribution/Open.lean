module

public import HydraQueueLaws.Registry.PositiveDiscovery
public import HydraWebGatewayLaws.Jobsets.NativeAttribution
public import HydraWebGatewayLaws.Jobsets.GatewayObservation
public import HydraWeb.Jobsets.EvaluationAdmission
public import HydraWeb.Jobsets.NativeAdmission
public import HydraWeb.Jobsets.DurableEvaluator
public import HydraAdmission.EvaluationEnrollment.Selection
public import HydraQueue.ReportMaterialization
import HydraFoundationProof.WP
public import HydraEvaluationLaws.Remote.Poll
public import HydraQueueLaws.Registry.ReportMaterialization.Runtime
import all HydraWeb.Jobsets.EvaluationAdmission
import all HydraWeb.Jobsets.Durable
import all HydraWebGatewayLaws.Jobsets.GatewayObservation
import all HydraWebGatewayLaws.Jobsets.NativeAttribution
import all HydraQueue.ReportMaterialization
import all HydraQueueLaws.Registry.ReportMaterialization.Runtime

/-! Recover one registered selection while the single reserved evaluator's
journal is open. The observations are separate successful calls. Their
transport, storage history and placement on one execution remain adapter
obligations. The caller supplies the reader and an anchored cursor.
This checks the interpreted row and emitted evidence. Matching the worker's
derivation and reported path, and verifying current destination retention,
require further observations. -/

namespace Hydra.Web.Jobsets.NativeAttribution

open Hydra.Controller Hydra.Evaluator
open RemoteEvaluationWork (Descriptor)
open ReportMaterialization
local notation "Token" => ST.Internal.Void IO.RealWorld

open EvaluationAdmission
variable {r : DurableReceipt} {x : Sample} {scope : Scope} {token authority : String}
  {pool : Pool} {endpoint : Grpc.Endpoint} {reconstructionBytes : Nat} {p : Producer} {s t u v : Token}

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
      r.binding.producer.authority = some authority ∧
      work.attempt = x.run.attempt ∧ work.authority = authority ∧
      work.profile = r.binding.producer.profile ∧
      work.profileBinding.toUTF8 = r.binding.producer.journalSource ∧
      some work.operation = r.binding.producer.operation ∧
      work.source = r.binding.producer.reportSource := by
  have step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u0 v0 : Token}
      (hx : (x >>= f) u0 = .ok b v0) : ∃ a w, x u0 = .ok a w ∧ f a w = .ok b v0 := by
    open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
  unfold Pool.forRun at issued
  dsimp only at issued
  split at issued
  case isFalse => exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok issued; vcgen
  rename_i auth
  cases operation : r.binding.producer.operation <;> rw [operation] at issued
  case none => exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok issued; vcgen
  rename_i op
  dsimp only at issued
  unfold Pool.producer at issued
  dsimp only at issued
  split at issued
  case isFalse => exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok issued; vcgen
  obtain ⟨work, _, created, next⟩ := step issued
  obtain ⟨ep, w1, _, done⟩ := step next
  have hdone : Producer.mk pool.store ep
      ⟨⟨r.attempt.invocation, r.attempt.number⟩, 0, ⟨claimant, none, work.encode⟩⟩ = p ∧ w1 = t := by
    open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok done; vcgen <;> simp_all
  obtain ⟨hp, rfl⟩ := hdone
  cases hp
  have made : Descriptor.create r.attempt authority r.binding.producer.profile
      r.binding.producer.journalSource op = .ok work := by
    cases h : Descriptor.create r.attempt authority r.binding.producer.profile
        r.binding.producer.journalSource op <;> rw [h] at created
    · exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok created; vcgen; simp_all
    · rename_i desc
      have hw : desc = work := by
        open Hydra.WP Std.WP in set_option experimental.vcgen true in
        exact (show desc = work ∧ _ from by apply Triple.of_ok created; vcgen; simp_all).1
      rw [hw]
  obtain ⟨attempt, journal, profile, bytes, same, src, _⟩ := EvaluationEnrollment.created made
  unfold Producer.checkOpen at checked
  obtain ⟨reply, w2, looked, ok⟩ := step checked
  split at ok
  case h_2 => exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok ok; vcgen
  have hw2 : w2 = v := by
    open Hydra.WP Std.WP in set_option experimental.vcgen true in
    exact (show _ = () ∧ w2 = v from by apply Triple.of_ok ok; vcgen; simp_all).2
  subst hw2
  simp only [Sample.attemptKey, ← decoded.attempt]
  exact ⟨work, _, rfl, looked, beq_iff_eq.mp auth, attempt, journal, profile, bytes,
    congrArg some same, by rw [ProducerBinding.reportSource, operation, src]⟩

local notation "Event" => Iets.Report × String
local notation "Row" => Journal.ReportAt Event
local notation "Table" => Ingestion.ReportTable Nat String (Array String) Iets.Job Iets.Diagnostic EvaluationOutcome
local notation "Citation" => AcceptedReport Nat String (Array String)

private def interpret (event : Event) := (event.1.name, event.1.result)
private def select (run : DurableReceipt) (c : Citation) :=
  run.selectedOutputs c.name (c.job.outputs.map Prod.fst)
private def evidence (c : Citation) (_ : String) := WorkEvidence.encode c.job.drvPath c.job.outputs

/-- One configured output of a positive report, with the complete output
array in its evidence. Unknown output paths remain admissible. -/
public def Positive (run : DurableReceipt) (row : Row) (item : Intent) : Prop :=
  ∃ job rule path, row.report.1.result = .ok job ∧ rule ∈ run.binding.selections ∧
    rule.name = row.report.1.name ∧ (rule.output, path) ∈ job.outputs ∧
    item = ⟨⟨run.attempt, row.report.1.name, rule.output⟩, row.ordinal,
      WorkEvidence.encode job.drvPath job.outputs⟩

private theorem offered {table next : Table} {row : Row} {item : Intent} {citation : Option Citation}
    (accepted : Core.selectRow observeJob r.attempt table ⟨row.ordinal, interpret row.report⟩ =
      .ok (next, citation))
    (member : item ∈ Runtime.requests (select r) evidence citation) :
    Positive r row item := by
  cases citation with
  | none => contradiction
  | some c =>
    obtain ⟨output, selected, rfl⟩ := List.mem_map.mp member
    have chosen := Array.mem_toList_iff.mp selected
    obtain ⟨rule, valid, rfl⟩ := Array.mem_map.mp chosen
    obtain ⟨mem, agrees⟩ := Array.mem_filter.mp valid
    simp only [Bool.and_eq_true, beq_iff_eq, Array.contains_iff_mem, Array.mem_map] at agrees
    obtain ⟨name, ⟨out, path⟩, declared, eq⟩ := agrees
    change out = rule.output at eq
    subst out
    unfold Core.selectRow at accepted
    dsimp only [interpret] at accepted
    split at accepted
    · cases result : row.report.1.result <;> rw [result] at accepted <;> cases accepted
      exact ⟨_, rule, path, result, mem, name, declared, rfl⟩
    · cases accepted
    · split at accepted <;> try contradiction
      split at accepted <;> cases accepted
    · contradiction

private theorem kept {before next : Table} {row : Row} {citation : Option Citation}
    (step : Core.selectRow observeJob r.attempt before ⟨row.ordinal, interpret row.report⟩ =
      .ok (next, citation)) :
    next.source = before.source ∧
    (∀ (n : List String) a, before.reports[n]? = some a → next.reports[n]? = some a) ∧
    (citation ≠ none → next.reports[row.report.1.name]? = some row.report.1.result) := by
  cases phase : before.phase with
  | sealed =>
    simp [Core.selectRow, Ingestion.ReportTable.offer, phase, Evaluation.Phase.offerDisposition] at step
  | «open» =>
    cases prior : before.reports[row.report.1.name]? with
    | none =>
      simp [Core.selectRow, interpret, Ingestion.ReportTable.offer, phase, prior,
        Evaluation.Phase.offerDisposition] at step
      rw [← step.1]
      refine ⟨rfl, ?_, by simp⟩
      intro n a found
      have ne : row.report.1.name ≠ n := by intro same; rw [← same, prior] at found; contradiction
      simp [Std.HashMap.getElem?_insert, ne, found]
    | some old =>
      have same : before = next ∧ citation = none := by
        cases old <;> cases e : row.report.1.result <;>
          simp [Core.selectRow, interpret, Ingestion.ReportTable.offer, phase, prior,
            Evaluation.Phase.offerDisposition, e] at step <;>
          split_ifs at step <;> simp_all
      simp [← same.1, same.2]

private theorem from_rows {before after : Table × List Intent} {rows : List Row}
    (fold : rows.foldlM (Runtime.appendRow interpret observeJob r.attempt (select r) evidence)
      before = some after) :
    after.1.source = before.1.source ∧
    (∀ (n : List String) a, before.1.reports[n]? = some a → after.1.reports[n]? = some a) ∧
    ∀ item ∈ after.2, item ∈ before.2 ∨ ∃ row ∈ rows, Positive r row item ∧
      after.1.reports[row.report.1.name]? = some row.report.1.result := by
  induction rows generalizing before with
  | nil => cases fold; simp
  | cons row rows ih =>
    rw [List.foldlM_cons] at fold
    unfold Runtime.appendRow at fold
    cases step : Core.selectRow observeJob r.attempt before.1 ⟨row.ordinal, interpret row.report⟩ with
    | error e => rw [step] at fold; cases fold
    | ok pair =>
      obtain ⟨next, citation⟩ := pair
      rw [step] at fold
      obtain ⟨source, retain, here⟩ := kept step
      obtain ⟨same, later, selected⟩ :=
        ih (before := (next, before.2 ++ Runtime.requests (select r) evidence citation)) fold
      refine ⟨same.trans source, fun n a found => later n a (retain n a found), ?_⟩
      intro item mem
      rcases selected item mem with old | ⟨other, there, pos⟩
      · rcases List.mem_append.mp old with old | fresh
        · exact .inl old
        · exact .inr ⟨row, .head _, offered step fresh,
            later _ _ (here (by intro eq; subst citation; contradiction))⟩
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
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp last)
      exact ⟨_, _, _, reg, got⟩

/-- The successful materializer step specialized to the ordinary Iets
gateway. An independent check must supply the reader for this producer. -/
public def Applied (run : DurableReceipt) (prior : Checkpoint) (reader : Reader) (limit : Nat)
    (reg : Register) (callback : Note) (progress : Progress) (a b : Token) : Prop :=
  prior.cursor.attempt = run.attempt ∧ prior.cursor.source = run.binding.producer.reportSource ∧
  prior.cursor.outcome = none ∧
  Core.step reader interpret observeJob reg prior limit (select run) evidence callback a =
    .ok (.ok progress) b

variable {reader : Reader} {prior : Checkpoint} {limit : Nat} {progress : Progress} {a b : Token}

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
  obtain ⟨polled, stop, table, poll, fold, rounds, _, saved⟩ := Runtime.step_returns _ _ _ _ _ _ _ _ _ _ step
  obtain ⟨_, page, read, accepted, same, _⟩ := Remote.Poll.observed active poll
  rw [att] at read fold
  rw [same] at fold
  have got := Array.mem_toList_iff.mpr issued
  have member : item ∈ progress.registrations.toList.map Prod.fst := List.mem_map.mpr ⟨_, got, rfl⟩
  obtain ⟨source, _, entries⟩ := from_rows fold
  obtain old | ⟨row, found, positive, retained⟩ := entries item member
  · contradiction
  refine ⟨⟨page, stop, read, accepted.sameAttempt.trans att, accepted.sameSource.trans src,
    row, Array.mem_toList_iff.mp found, positive, ?_, ?_⟩, notified rounds got⟩
  · rw [saved]; split <;> exact source
  · rw [saved]; split <;> exact retained

/-- An equal report body at the same ordinal cannot justify a returned
registration from a page carrying a different attributed operation. -/
public theorem Applied.operation {item : Intent} {key : Completion.Key} {first other profile : ByteArray}
    {page : Journal.Page ByteArray Event EvaluationOutcome} {stop : Token}
    (applied : Applied r prior reader limit registry note progress a b)
    (issued : (item, key) ∈ progress.registrations)
    (original : r.binding.producer.operation = some first)
    (valid : Profiles.validOperation first) (otherValid : Profiles.validOperation other)
    (read : reader.readPage r.attempt prior.cursor.next limit a = .ok (.page page) stop)
    (attributed : page.source = Profiles.journalBinding profile (some other)) :
    first = other := by
  obtain ⟨⟨_, _, got, _, source, _⟩, _⟩ := applied.positive issued
  rw [read] at got
  cases got
  rw [ProducerBinding.reportSource, original] at source
  exact (Profiles.journalBinding_attributed_eq valid otherValid (source.symm.trans attributed)).2

/-- The grant lookup and one returned registration must both be represented
in the cut. The lookup need not be a current dispatch. -/
public structure Reflected (cut : Cut) (producer : Producer) (u v : Token) (reg : Register)
    (item : Intent) (key : Completion.Key) : Prop where
  /-- Record the exact operation, request and granted assignment. -/
  evaluator : ∀ call n, Producer.call producer = call →
    (Producer.store producer).lookupGrantReceipt call.key call.operation call.request u =
      .ok (some (.recorded (.granted n))) v →
    cut.evaluations.records (call.key, call.operation) = some ⟨call.request, .granted n⟩
  /-- Preserve the returned intent and worker key in the same registry. -/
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
    (checked : p.checkOpen u = .ok () v)
    (reflected : Reflected cut p u v registry item x.handle.key)
    (applied : Applied r prior reader limit registry note progress a b)
    (selected : (item, x.handle.key) ∈ progress.registrations) :
    ∃ work : Descriptor, ∃ page stop row job path,
      (Protocol.JobsetRegistration.AllocationHistory.recover allocation cut.calls).history
        (DurableService.scopeBytes scope, token.toUTF8) = some x.run ∧
      x.evaluation = ⟨0, none, work.encode⟩ ∧
      Producer.call p = ⟨x.attemptKey, 0, x.evaluation⟩ ∧
      (Producer.store p).lookupGrantReceipt x.attemptKey 0 x.evaluation u =
        .ok (some (.recorded (.granted x.assignment))) v ∧
      work.attempt = x.run.attempt ∧ work.authority = authority ∧
      r.binding.producer.authority = some authority ∧
      work.profile = r.binding.producer.profile ∧
      work.profileBinding.toUTF8 = r.binding.producer.journalSource ∧
      some work.operation = r.binding.producer.operation ∧
      reader.readPage work.attempt prior.cursor.next limit a = .ok (.page page) stop ∧
      page.attempt = work.attempt ∧ page.source = work.source ∧
      row ∈ page.reports ∧ row.ordinal = x.ordinal ∧ row.report.1.name = x.name ∧
      row.report.1.result = .ok job ∧ (x.output, path) ∈ job.outputs ∧
      progress.state.table.interpret.result.membership x.name = some (prior.table.source, job) ∧
      (∃ rule ∈ r.binding.selections, rule.name = x.name ∧ rule.output = x.output) ∧
      x.evidence = WorkEvidence.encode job.drvPath job.outputs ∧
      x.receipt.result.outputName = x.output ∧ item = ⟨x.origin, x.ordinal, x.evidence⟩ ∧
      ∃ i j k, registry.ensure item i = .ok (.registered x.handle.key) j ∧
        note item x.handle.key j = .ok () k := by
  obtain ⟨work, assignment, uses, looked, auth, att, owner, profile, bytes, op, source⟩ :=
    checked_grant decoded issued checked
  have grant := reflected.evaluator _ _ uses looked
  have eq := Option.some.inj (seen.evaluator.symm.trans grant)
  simp only [Completion.GrantRecovery.Record.mk.injEq, Completion.GrantRecovery.Receipt.granted.injEq] at eq
  obtain ⟨⟨page, stop, read, attempt, journal, row, member, positive, sourceEq, retained⟩, i, j, k, ensured, callback⟩ :=
    applied.positive selected
  have registered := reflected.intent ⟨_, _, ensured⟩
  have origin := valid.2 _ _ _ _ registered seen.selection rfl
  rw [origin] at registered
  have same := Option.some.inj (registered.symm.trans seen.selection)
  simp only [Realization.Registration.Binding.mk.injEq] at same
  have exactItem : item = ⟨x.origin, x.ordinal, x.evidence⟩ := by
    rw [← origin, ← same.1, ← same.2.1]
  obtain ⟨job, rule, path, result, configured, name, present, rfl⟩ := positive
  simp only [Sample.origin, Realization.Registration.Origin.mk.injEq] at origin
  rw [decoded.attempt, ← att] at read attempt
  refine ⟨work, page, stop, row, job, path, address ▸ seen.registered, eq.1, ?_, ?_, att, owner, auth,
    profile, bytes, op, read, attempt, journal.trans source.symm, member, same.1, origin.2.1,
    result, ?_, ?_, ⟨rule, configured, name.trans origin.2.1, origin.2.2⟩, same.2.1.symm, seen.output, exactItem,
    i, j, k, ensured, callback⟩
  · rwa [eq.1]
  · rw [eq.1, eq.2]
    exact looked
  · rwa [← origin.2.2]
  · apply (Evaluation.Result.membership_iff_lookup _ _ _ _).mpr
    refine ⟨sourceEq.symm, (Evaluation.Discovery.lookup_present_iff _ _ _).mpr ?_⟩
    rw [result, origin.2.1] at retained
    exact retained

end Hydra.Web.Jobsets.NativeAttribution
