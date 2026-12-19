module

public import HydraSystemLaws.Queue.NamedEvaluationMaterialization.RangeRecovery
import all HydraSystemLaws.Queue.NamedEvaluationMaterialization.RangeRecovery
import all HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Interrupted
import all HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Visit
import all HydraSystemLaws.Queue.NamedEvaluationMaterialization.History
import all HydraSystemLaws.Queue.NamedEvaluationMaterialization.Readback
import all HydraSystemLaws.Queue.NamedEvaluationMaterialization.Recovery
import all HydraRegistryLaws.Execution.RealizationRegistration
import all HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Prior
import all HydraQueueSQLite.NamedEvaluationMaterialization
import all HydraQueueLaws.Registry.ReportMaterialization.History
import all HydraRegistryLaws.Protocol.ReportMaterialization
import all HydraEvaluationApi.Remote
import all HydraIngestion.Remote
import HydraFoundationProof.WP

/-! Replaying consecutive open pages through a durable named scheduler cursor. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Visit

open Hydra.Completion (Key)
open Hydra.Completion.ResourceReservation (Limit Store)
open Hydra.Completion.ResourceReservedSQLite (RecordedGrant)
open Hydra.Controller.RemoteEvaluationWork
open Hydra.Controller.ReportMaterialization
open Hydra.Evaluator
open Hydra.Protocol.ReportMaterialization (recorded)
open Hydra.Evaluator.Remote.PageHistory (Applied)
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem eio_pure_eq {ε α : Type} (a : α) (s : Token) :
    (pure a : EIO ε α) s = .ok a s := by
  apply Triple.ok_of
  set_option experimental.vcgen true in vcgen

private theorem eio_throw_eq {ε α : Type} (e : ε) (s : Token) :
    (throw e : EIO ε α) s = .error e s := by
  apply Triple.error_of
  set_option experimental.vcgen true in vcgen

private theorem io_ofExcept_eq {ε α : Type} [ToString ε] (a : α) (s : Token) :
    (IO.ofExcept (.ok a : Except ε α) : IO α) s = .ok a s := by
  apply Triple.ok_of
  set_option experimental.vcgen true in vcgen
  · rename_i _ heq; cases heq; rfl
  · rename_i _ heq; cases heq
local notation "Writer" => RealizationHandoff.Registry Journal.Attempt (List String) String ByteArray
local notation "Batch" => Journal.Page ByteArray (Iets.Report × String) IetsJournal.TerminalOutcome
local notation "Model" => Hydra.Realization.Registration.State Journal.Attempt (List String) String ByteArray
local notation "Row" => Journal.ReportAt (Iets.Report × String)
local notation "Pairs" => List (Item ByteArray × Key)

local notation "Attempts" => List (Bool × Pairs)

variable {sqlite ledger : System.FilePath} {scope : SQLite.Scope}
    {limits : Array Limit} {rules : Array Rule} {grant : RecordedGrant}
    {work : Descriptor} {raw : List ByteArray} {stream xs : List Row}
    {source : Remote.PageHistory.Snapshot → Prop} {state final : Model}
    {pairs all saved : Pairs} {attempts : Attempts} {commit : Bool}
    {event : Iets.Report × String} {outcome : IetsJournal.TerminalOutcome}

/-- The actual selected route up to the cursor read. The configured
policy is checked against the grant at each visit, including retries. -/
public def Ready {ε : Type} (sqlite : System.FilePath) (registrations : RegistrationSource)
    (store : Store) (resolve : String → Option (Endpoint ε)) (endpoint : Endpoint ε)
    (config : Config) (rules : Array Rule) (grant : RecordedGrant) (work : Descriptor)
    (entry position : Token) : Prop :=
  NamedCapacity.interpret grant.call.request.descriptor = .ok work ∧
  rules = config.selections.filter (fun rule =>
    rule.authority == work.authority && rule.profile == work.profile) ∧
  rules.isEmpty = false ∧ config.reportPage.getD 32 = 1 ∧
  resolve work.authority = some endpoint ∧
  IetsInventoryProfile.ofBinding work.profileBinding = .ok none ∧
  ∃ checked, Checked sqlite registrations grant rules entry checked ∧
    NamedCapacity.confirm store endpoint grant.call checked = .ok (.ok (work, grant.assignment)) position

/-- A selected visit with a completed registration loop. The byte at
the current offset must already be protected for this relay. Later
bytes in the common stream need not exist yet. Checkpoint publication
is an observation of storage, independent of the reply. -/
public inductive OpenVisit (sqlite ledger : System.FilePath) (scope : SQLite.Scope)
    (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant) (work : Descriptor)
    (source : Remote.PageHistory.Snapshot → Prop) (raw : List ByteArray) (xs : List Row)
    (state final : Model) (event : Iets.Report × String) (pairs : Pairs) (commit : Bool) : Prop where
  /-- Any visit can use a newly opened reader and registry. The registry
  comparison is ordered after all effects of the previous visit. -/
  | issued {ε : Type} {endpoint : Endpoint ε} {journal : SQLite.Journal} {registry : Writer}
      {start : Hydra.AuthorityPromotion.State ByteArray} {report : ByteArray}
      {prior : SQLite.Rows} {a b c s t x y : Token}
      (opened : Opened sqlite ledger journal) (pinned : journal.scope = scope)
      (ready : ∃ registrations store resolve config entry,
        Ready sqlite registrations store resolve endpoint config rules grant work entry a)
      (position : journal.position grant a = .ok ⟨xs.length, none⟩ b)
      (pull : ReportRanges.History.OpenRelay start source (some work.authority) endpoint.reader
        work.attempt xs.length x y)
      (admitted : Admission journal grant work ⟨xs.length, none⟩ event b x y c)
      (covered : work.source :: raw.take (xs.length + 1) <+: start.protectedLog)
      (stored : raw[xs.length]? = some report)
      (parsed : IetsJournal.decodeReport report = .ok event)
      (lookup : Lookup sqlite ledger journal.scope grant xs xs.length #[⟨xs.length, event⟩] c)
      (read : journal.prior grant #[⟨xs.length, event⟩] c = .ok prior s)
      (bounds : ∀ row ∈ prior, row.ordinal < xs.length)
      (passed : Pass registry limits rules grant work prior #[⟨xs.length, event⟩] s t true pairs none)
      (linear : Linear state pairs final)
      (write : CheckpointWrite journal grant ⟨xs.length, none⟩
        (openPage work xs.length event) t true commit) :
      OpenVisit sqlite ledger scope limits rules grant work source raw xs state final event pairs commit

/-- Every visit uses the original byte at this position, with a positive
registry response for exactly the ordered requests of this page. -/
public theorem OpenVisit.calls
    (visit : OpenVisit sqlite ledger scope limits rules grant work source raw xs state final event pairs commit) :
    (∃ report, raw[xs.length]? = some report ∧ IetsJournal.decodeReport report = .ok event) ∧
    pairs.map Prod.fst = (due limits rules grant work (xs.map (·.report.1.name))
      [⟨xs.length, event⟩]).filterMap (submit grant) ∧
    Runtime.Keeps state final ∧ ∀ p ∈ pairs, recorded final p.1 p.2 := by
  cases visit with
  | issued opened _ _ _ _ _ _ stored parsed lookup read bounds passed linear _ =>
    have exactPage := (passed.requests (.unknown none) (xs := xs)
      (lookup.agrees opened read bounds)).2 rfl
    exact ⟨⟨_, stored, parsed⟩, exactPage.2.2, linear.retained⟩

/-- After an unpublished checkpoint, retrying that offset uses exactly
the same evidence and receives the same keys in order. -/
public theorem OpenVisit.retry {next : Model} {other : Iets.Report × String} {again : Pairs}
    (failed : OpenVisit sqlite ledger scope limits rules grant work source raw xs state final event pairs false)
    (retried : OpenVisit sqlite ledger scope limits rules grant work source raw xs final next other again commit) :
    event = other ∧ pairs = again := by
  obtain ⟨⟨b, h, first⟩, order, _, recorded⟩ := failed.calls
  obtain ⟨⟨b', h', second⟩, order', held, recorded'⟩ := retried.calls
  obtain rfl := Option.some.inj (h.symm.trans h')
  obtain rfl := Except.ok.inj (first.symm.trans second)
  exact ⟨rfl, Runtime.same_pairs next pairs again (order.trans order'.symm)
    (fun p mem => held _ _ (recorded p mem)) recorded'⟩

/-- A later occurrence of an occupied name receives no registrations.
The successful loop premise excludes a conflicting answer. -/
public theorem OpenVisit.repeat
    (visit : OpenVisit sqlite ledger scope limits rules grant work source raw xs state final event pairs commit)
    (old : event.1.name ∈ xs.map (·.report.1.name)) : pairs = [] := by
  simpa [due, demand, old] using visit.calls.2.1

/-- One assigned producer and policy across restarts. Record every
completed pass, counting only published checkpoints toward the cursor.
Supply the source qualification and indexed producer bytes across
all visits. Each consumer checks the assignment and rule set. -/
public inductive OpenRun (sqlite ledger : System.FilePath) (scope : SQLite.Scope)
    (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant) (work : Descriptor)
    (source : Remote.PageHistory.Snapshot → Prop) (raw : List ByteArray) :
    List Row → Model → Attempts → Prop where
  /-- A fresh cursor can begin on a registry with earlier bindings. -/
  | start (initial : Model) :
      OpenRun sqlite ledger scope limits rules grant work source raw [] initial []
  /-- A published page advances one ordinal. Losing its reply does not
  decide whether publication took place. -/
  | step {xs state final event pairs commit attempts : _}
      (earlier : OpenRun sqlite ledger scope limits rules grant work source raw xs state attempts)
      (visit : OpenVisit sqlite ledger scope limits rules grant work source raw xs state final event pairs commit) :
      OpenRun sqlite ledger scope limits rules grant work source raw
        (if commit then xs ++ [⟨xs.length, event⟩] else xs) final
        (attempts ++ [(commit, pairs)])

/-- The successful, checkpointed calls in attempt order. -/
public def savedCalls (attempts : Attempts) : Pairs :=
  attempts.flatMap fun attempt => if attempt.1 then attempt.2 else []

/-- Each contributing visit really polled the checked byte and original
producer. The resulting history has one ordered list of receipts, including
retries, and a second list containing precisely the published passes. -/
public theorem OpenRun.history
    (run : OpenRun sqlite ledger scope limits rules grant work source raw xs state attempts)
    (aligned : Aligned raw stream) :
    History sqlite ledger scope limits rules grant work stream outcome xs ⟨xs.length, none⟩ state
      (attempts.flatMap Prod.snd) (savedCalls attempts) := by
  induction run with
  | start initial => exact .start initial
  | @step xs state final event pairs commit attempts _ visit ih =>
    cases visit with
    | @issued ε endpoint journal registry start report prior a b c s t x y opened pinned _ pos pull admitted
        covered stored parsed lookup read bounds passed linear write =>
      have localRow : (raw.take (xs.length + 1))[xs.length]? = some report := by
        rw [List.getElem?_take_of_lt (Nat.lt_succ_self _), stored]
      obtain ⟨_, rawPoll⟩ := relay_fresh (before := ⟨xs.length, none⟩)
        ih.recovered.frontier rfl pull covered localRow parsed
      have poll := admitted.poll rfl rawPoll
      have more := extended (before := ⟨xs.length, none⟩) ih.recovered.prefixRows rfl
        (List.prefix_refl stream) (by
          obtain ⟨_, _, entry⟩ := aligned _ _ stored
          exact (List.getElem?_eq_some_iff.mp entry).choose) aligned stored parsed
      have result := History.visit (endpoint := endpoint) ih opened pinned pos poll more rfl
        (by intro _ _ h; cases h) lookup read bounds passed (.unknown none)
        (by simpa using linear) write
      cases commit <;> simpa [savedCalls, openPage] using result

/-- The observed cursors of the contributing visits explain the exact
committed prefix. The next ordinal counts durable effects, including
those that returned an exception. -/
public theorem OpenRun.frontier
    (run : OpenRun sqlite ledger scope limits rules grant work source raw xs state attempts)
    (aligned : Aligned raw stream) :
    xs = stream.take (attempts.filter Prod.fst).length ∧
      (savedCalls attempts).map Prod.fst = requests limits rules grant work xs ∧
      ∀ p ∈ attempts.flatMap Prod.snd, recorded state p.1 p.2 := by
  have ok := (run.history (outcome := .completed) aligned).recovered
  have count : xs.length = (attempts.filter Prod.fst).length := by
    clear ok
    induction run with
    | start => rfl
    | @step _ _ _ _ _ commit _ _ _ ih => cases commit <;> simp [ih]
  exact ⟨by rw [← count]; exact List.prefix_iff_eq_take.mp ok.prefixRows,
    ok.exactRequests, fun p h => (ok.retained p h).1⟩

/-- Recover both the evidence used for the first selected answer and
the actual sequence of registry calls containing it. These are the
occurrences that can be followed into submission and checked Start.
No worker availability or Start is inferred here. -/
public theorem OpenRun.selected
    (run : OpenRun sqlite ledger scope limits rules grant work source raw xs state attempts)
    (aligned : Aligned raw stream)
    {rule : Rule} {job : Iets.Job} {path : Option String} {line earlier rest ordinal}
    (found : xs = earlier ++ ⟨ordinal, ⟨rule.name, .ok job⟩, line⟩ :: rest)
    (fresh : rule.name ∉ earlier.map (·.report.1.name))
    (chosen : rule ∈ rules) (output : (rule.output, path) ∈ job.outputs) :
    ordinal = earlier.length ∧
    ∃ bytes key,
      let item : Item ByteArray := ⟨⟨parent grant, rule.name, rule.output⟩, ordinal, bytes⟩
      build limits rules grant ⟨work.attempt, ⟨grant.call, work.source, work.authority⟩,
        ordinal, rule.name, job⟩ rule.output = .ok bytes ∧
      (item, key) ∈ savedCalls attempts ∧ recorded state item key ∧
      (∀ bound, state.ensure bound item = (.registered key, state)) ∧
      ∃ journal registry prior before page s t u v calls,
        Opened sqlite ledger journal ∧ journal.scope = scope ∧
        Registered registry limits rules grant work prior page.reports s t ∧
        Runtime.Rounds registry (fun _ _ => pure ()) s calls t ∧ (item, key) ∈ calls ∧
        registry.ensure item u = .ok (.registered key) v ∧
        CheckpointWrite journal grant before page t true true := by
  have history := run.history (outcome := .completed) aligned
  obtain ⟨bytes, key, built, member, binding⟩ := history.first found fresh chosen output
  refine ⟨?_, bytes, key, built, member, binding,
    fun bound => state.ensure_replay bound _ _ binding, history.receipt member⟩
  have atRow := congrArg (fun rows => rows[earlier.length]?) history.recovered.ordinals
  simp [found] at atRow
  omega

open Hydra.Protocol.EvaluationPages

/-- Mismatched identities, gaps and stale pages cannot be mistaken for
successful fresh polls. This also covers an old page sent again after
the durable cursor advanced, even if every byte still matches. -/
public theorem refused_page {ε : Type} {endpoint : Endpoint ε}
    {before : SQLite.Position} {limit : Nat} {page : Batch} {s t : Token}
    (read : (IetsJournal.reader endpoint.reader).readPage work.attempt before.next limit s =
      .ok (.page page) t)
    (invalid : ¬ Accepts ⟨work.attempt, work.source, before.next, before.terminal⟩ limit page) :
    ∀ result u, Remote.pollFresh (IetsJournal.reader endpoint.reader) work.attempt work.source
      before.next before.terminal limit s ≠ .ok (.ok result) u := by
  intro result u ok
  obtain ⟨_, raw, polled, valid, _⟩ := Remote.Poll.fresh
    (before := ⟨work.attempt, work.source, before.next, before.terminal⟩) ok
  rw [read] at polled
  cases polled
  exact invalid valid

variable {ε : Type} {registrations : RegistrationSource} {store : Store}
    {resolve : String → Option (Endpoint ε)} {endpoint : Endpoint ε} {config : Config}
    {journal : SQLite.Journal} {registry : Writer} {entry a b c : Token}
    {before : SQLite.Position} {page : Batch}

/-- When an old or future page arrives after reopening, or an answer
names another producer or source, the scheduler fails at the poll.
The exception carries the poll's return token. -/
public theorem Ready.rejected
    (ready : Ready sqlite registrations store resolve endpoint config rules grant work entry a)
    (position : journal.position grant a = .ok before b)
    (read : (admittedReader journal grant work before endpoint.reader).readPage work.attempt before.next 1 b =
      .ok (.page page) c)
    (wrong : page.start ≠ before.next ∨ page.attempt ≠ work.attempt ∨ page.source ≠ work.source) :
    ∃ reason, Remote.pollFresh (admittedReader journal grant work before endpoint.reader) work.attempt work.source
      before.next before.terminal 1 b = .ok (.error reason) c ∧
      Failed sqlite registrations store resolve journal registry limits config grant entry c
        (IO.userError s!"could not read the next evaluator report page: {repr reason}") := by
  have err : ∃ reason, reason ≠ Remote.Error.unknownAttempt ∧
      Remote.pollFresh (admittedReader journal grant work before endpoint.reader) work.attempt work.source
        before.next before.terminal 1 b = .ok (.error reason) c := by
    unfold Remote.pollFresh
    simp only [show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    erw [EIO.bind_of_ok _ read]
    by_cases same : page.start = before.next
    · simp only [same, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      by_cases att : page.attempt = work.attempt
      · have bad : page.source ≠ work.source := (wrong.resolve_left (not_not.mpr same)).resolve_left
          (not_not.mpr att)
        refine ⟨.wrongSource, by decide, ?_⟩
        simp only [Remote.validatePage, att, ↓reduceIte, bad, bind, Except.bind]
        exact eio_pure_eq _ c
      · refine ⟨.wrongAttempt, by decide, ?_⟩
        simp only [Remote.validatePage, att, ↓reduceIte, bind, Except.bind]
        exact eio_pure_eq _ c
    · refine ⟨.wrongStart before.next page.start, by simp, ?_⟩
      simp only [bne_iff_ne, ne_eq, same, not_false_eq_true, ↓reduceIte]
      exact eio_pure_eq _ c
  obtain ⟨reason, known, polled⟩ := err
  refine ⟨reason, polled, ?_⟩
  obtain ⟨parsed, matched, active, width, route, mode, check, checked, confirmed⟩ := ready
  unfold Failed advance advanceUsing
  have ok : IO.ofExcept (NamedCapacity.interpret grant.call.request.descriptor) entry =
      .ok work entry := by rw [parsed]; exact io_ofExcept_eq _ entry
  unfold Checked at checked
  erw [EIO.bind_of_ok _ ok]
  simp only [rulesFor, ← matched]
  erw [EIO.bind_of_ok _ checked]
  simp only [active, Bool.false_eq_true, ↓reduceIte, route]
  erw [EIO.bind_of_ok _ confirmed]
  simp only [beq_self_eq_true, ↓reduceIte]
  have ordinary : IO.ofExcept (IetsInventoryProfile.ofBinding work.profileBinding) a = .ok none a := by
    rw [mode]; exact io_ofExcept_eq _ a
  erw [EIO.bind_of_ok _ ordinary]
  simp only [Option.isNone_none, ↓reduceIte, width]
  erw [EIO.bind_of_ok _ position, EIO.bind_of_ok _ polled]
  cases reason <;> first | contradiction | (dsimp only; exact EIO.bind_of_error _ (eio_throw_eq _ _))

/-- A successful append on this path also witnesses the actual
scheduler return. For a lost acknowledgment use Registered.aborts.
An abandoned write does not imply either return. -/
public theorem Ready.acknowledged {s t u : Token} {prior : SQLite.Rows}
    (ready : Ready sqlite registrations store resolve endpoint config rules grant work entry a)
    (position : journal.position grant a = .ok before b)
    (polled : Remote.pollFresh (admittedReader journal grant work before endpoint.reader) work.attempt work.source
      before.next before.terminal 1 b = .ok (.ok page) c)
    (proceed : (page.reports.isEmpty && page.terminal.isNone) = false)
    (read : journal.prior grant page.reports c = .ok prior s)
    (bounds : ∀ row ∈ prior, row.ordinal < before.next)
    (done : Submitted sqlite registrations journal registry limits rules grant work prior before page s t (.ok () u)) :
    Returned sqlite registrations store resolve journal registry limits config grant entry u := by
  obtain ⟨parsed, matched, active, width, route, mode, check, checked, confirmed⟩ := ready
  obtain ⟨_, table, items, registered, rfl, wrote⟩ := done
  refine ⟨!page.reports.isEmpty && page.terminal.all (before.next + page.reports.size < ·.reportCount), ?_⟩
  unfold advance advanceUsing
  have ok : IO.ofExcept (NamedCapacity.interpret grant.call.request.descriptor) entry =
      .ok work entry := by rw [parsed]; exact io_ofExcept_eq _ entry
  unfold Checked at checked
  erw [EIO.bind_of_ok _ ok]
  simp only [rulesFor, ← matched]
  erw [EIO.bind_of_ok _ checked]
  simp only [active, Bool.false_eq_true, ↓reduceIte, route]
  erw [EIO.bind_of_ok _ confirmed]
  simp only [beq_self_eq_true, ↓reduceIte]
  have ordinary : IO.ofExcept (IetsInventoryProfile.ofBinding work.profileBinding) a = .ok none a := by
    rw [mode]; exact io_ofExcept_eq _ a
  erw [EIO.bind_of_ok _ ordinary]
  simp only [Option.isNone_none, ↓reduceIte, width]
  erw [EIO.bind_of_ok _ position, EIO.bind_of_ok _ polled]
  dsimp only
  erw [EIO.bind_of_ok _ (eio_pure_eq page c)]
  simp only [proceed, Bool.false_eq_true, ↓reduceIte]
  erw [EIO.bind_of_ok _ read,
    EIO.bind_of_ok _ (restored_at (grant := grant) (work := work) (s := s)
      (step := fun row __s =>
        if row.ordinal < before.next then pure (ForInStep.yield (__s.offer row.report.1.name row.report.1.result).2)
        else do
          throw (IO.userError "another consumer advanced the report cursor")
          pure (ForInStep.yield (__s.offer row.report.1.name row.report.1.result).2))
      (fun row table lt => by simp only [lt, ↓reduceIte]; exact eio_pure_eq _ _) bounds),
    EIO.bind_of_ok _ registered]
  dsimp only
  erw [EIO.bind_of_ok _ wrote]
  exact eio_pure_eq _ u

end Hydra.Controller.NamedEvaluationMaterialization.Visit
