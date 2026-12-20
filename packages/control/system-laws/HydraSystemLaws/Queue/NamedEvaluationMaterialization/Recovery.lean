module

public import HydraFoundationProof.WP
public import HydraQueueSQLiteLaws.ReportMaterialization.Streaming
public import HydraSystemLaws.Queue.NamedEvaluationMaterialization.History
import all HydraEvaluationApi.Remote
import all HydraIngestion.Remote
import all HydraQueueLaws.Registry.ReportMaterialization.History
import all HydraQueueLaws.Registry.ReportMaterialization.Interrupted
import all HydraQueueSQLite.NamedEvaluationMaterialization
import all HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Interrupted
import all HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Prior
import all HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Visit
import all HydraRegistryLaws.Execution.RealizationRegistration
import all HydraRegistryLaws.Protocol.ReportMaterialization
import all HydraSystemLaws.Queue.NamedEvaluationMaterialization.History

/-! Failed-visit prefix recovery, protected open-report handoff, and
consecutive open-page replay through a durable named scheduler cursor. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Visit

open Hydra.Completion (Key)
open Hydra.Completion.ResourceReservation (Limit Store)
open Hydra.Completion.ResourceReservedSQLite (RecordedGrant)
open Hydra.Controller.RemoteEvaluationWork
open Hydra.Controller.ReportMaterialization
open Hydra.Evaluator
open Hydra.Evaluator.Remote.PageHistory (Applied)
open Hydra.Protocol.EvaluationPages (Accepts)
open Hydra.Protocol.ReportMaterialization (recorded)
open Hydra.WP Std.WP

local notation "Writer" => RealizationHandoff.Registry Journal.Attempt (List String) String ByteArray
local notation "Batch" => Journal.Page ByteArray (Iets.Report × String) IetsJournal.TerminalOutcome
local notation "Model" => Hydra.Realization.Registration.State Journal.Attempt (List String) String ByteArray
local notation "Row" => Journal.ReportAt (Iets.Report × String)
local notation "Pairs" => List (Item ByteArray × Key)
local notation "Event" => Iets.Report × String
local notation "Attempts" => List (Bool × Pairs)

section Recovery

variable {scope : SQLite.Scope} {sqlite ledger : System.FilePath} {journal : SQLite.Journal}
    {registry : Writer}
    {limits : Array Limit} {rules : Array Rule} {grant : RecordedGrant} {work : Descriptor}
    {stream xs ys : List Row} {outcome : IetsJournal.TerminalOutcome} {before after : SQLite.Position}
    {state final current : Model} {all saved more receipts pairs hidden : Pairs}
    {page : Batch} {prior : SQLite.Rows} {s t u : World} {complete : Bool}
    {lost : Option (Item ByteArray)} {left right : List (Nat × Item ByteArray)}

private theorem Linear.prepend {ps : Pairs} {gap : List (Nat × Item ByteArray)}
    (steps : Linear (Runtime.history state gap) ps final) : Linear state ps final := by
  generalize eq : Runtime.history state gap = start at steps
  cases steps with
  | gap _ calls =>
    subst start; simpa only [Runtime.history, List.foldl_append] using Linear.gap state (gap ++ calls)
  | call before positive later =>
    subst start
    exact .call (gap ++ before) (by simpa only [Runtime.history, List.foldl_append] using positive) later

private theorem Linear.append {ps qs : Pairs} (first : Linear state ps final)
    (second : Linear final qs current) : Linear state (ps ++ qs) current := by
  induction first with
  | gap _ _ => exact second.prepend
  | call before positive _ ih => exact .call before positive (ih second)

/-- The deployed named consumer uses the pure callback. For each actual
positive parent reply the registry supplies its own transition, possibly
with intervening client operations. The callback adds no state change. -/
public theorem linear_rounds {rep : World → Model → Prop}
    (rounds : Runtime.Rounds registry (fun _ _ => pure ()) s pairs t)
    (initial : rep s state)
    (positive : ∀ a b start item key, rep a start →
      registry.ensure item a = .ok (.registered key) b →
      ∃ finish, Linear start [(item, key)] finish ∧ rep b finish) :
    ∃ finish, Linear state pairs finish ∧ rep t finish := by
  induction rounds with
  | nil => exact ⟨state, .gap state [], initial⟩
  | push _ registered callback ih =>
    obtain rfl := (EIO.pure_ok callback).2
    obtain ⟨_, earlier, represented⟩ := ih
    obtain ⟨_, step, later⟩ := positive _ _ _ _ _ represented registered
    exact ⟨_, earlier.append step, later⟩

private theorem receipt_prefix {ps qs : Pairs}
    (order : ps.map Prod.fst <+: qs.map Prod.fst)
    (first : ∀ p ∈ ps, recorded current p.1 p.2)
    (second : ∀ p ∈ qs, recorded current p.1 p.2) : ps <+: qs := by
  obtain ⟨_, split⟩ := order
  obtain ⟨head, tail, eq, same, _⟩ := List.map_eq_append_iff.mp split.symm
  have exactHead := Runtime.same_pairs current head ps same
    (fun p h => second p (eq ▸ List.mem_append_left tail h)) first
  exact ⟨tail, by rw [eq, exactHead]⟩

private theorem shorter {α : Type} {a b c : List α} (x : a <+: c) (y : b <+: c)
    (le : a.length ≤ b.length) : a <+: b := by
  apply List.prefix_iff_eq_take.mpr
  exact (List.prefix_iff_eq_take.mp x).trans (by
    conv => rhs; rw [List.prefix_iff_eq_take.mp y, List.take_take, Nat.min_eq_left le])

private theorem selected_prefix {a b : List Row} (part : a <+: b) :
    requests limits rules grant work a <+: requests limits rules grant work b := by
  obtain ⟨_, rfl⟩ := part
  rw [requests_append]
  exact List.prefix_append _ _

/-- What another consumer can recover from a partial page, even when a
later conflicting row makes that whole page impossible to commit. The
count is of returned registrations on committed pages, not SQL rows. -/
public structure Recovery (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant)
    (work : Descriptor) (rows ys : List Row) (attempt receipts : Pairs) : Prop where
  /-- Exact order, keys and multiplicity as soon as this many selections are covered. -/
  exactPrefix : attempt <+: receipts ↔ attempt.length ≤ receipts.length
  /-- The selected portion cannot extend beyond the whole polled range. -/
  within : attempt.map Prod.fst <+: requests limits rules grant work rows
  /-- Covering all polled rows is sufficient, even with different page boundaries. -/
  covered : rows.length ≤ ys.length → rows <+: ys ∧ attempt <+: receipts

/-- Compare any observed prefix of parent calls with a contributing
history for the same grant and producer in a common registry. -/
public theorem History.compare
    (earlier : History sqlite ledger scope limits rules grant work stream outcome xs before state all saved)
    (order : (pairs ++ hidden).map Prod.fst <+:
      (due limits rules grant work (xs.map (·.report.1.name)) page.reports.toList).filterMap (submit grant))
    (source : xs ++ page.reports.toList <+: stream)
    (linear : Linear state (pairs ++ hidden) final)
    (later : History sqlite ledger scope limits rules grant work stream outcome ys after current more receipts)
    (common : Runtime.history final left = Runtime.history current right) :
    Recovery limits rules grant work (xs ++ page.reports.toList) ys
      (saved ++ (pairs ++ hidden)) receipts := by
  have old := earlier.recovered; have new := later.recovered
  have within : (saved ++ (pairs ++ hidden)).map Prod.fst <+:
      Visit.requests limits rules grant work (xs ++ page.reports.toList) := by
    obtain ⟨suffix, eq⟩ := order; rw [List.map_append, old.exactRequests, requests_append]
    exact ⟨suffix, by rw [← eq, List.append_assoc]⟩
  have keys : (saved ++ (pairs ++ hidden)).map Prod.fst <+: receipts.map Prod.fst →
      saved ++ (pairs ++ hidden) <+: receipts := fun order => by
    apply receipt_prefix (current := Runtime.history current right) order
    · intro pair mem; rw [← common]; apply Runtime.history_keeps final left
      rcases List.mem_append.mp mem with prior | fresh
      · exact linear.retained.1 _ _ (old.retained _ (old.returned _ prior)).1
      · exact linear.retained.2 _ fresh
    · exact fun p mem => Runtime.history_keeps current right _ _ (new.retained _ (new.returned _ mem)).1
  refine ⟨⟨List.IsPrefix.length_le, fun enough => keys ?_⟩, within, fun enough => ?_⟩
  · exact shorter (within.trans (selected_prefix source)) (new.exactRequests ▸ selected_prefix new.prefixRows) (by simpa using enough)
  · have rows := shorter source new.prefixRows enough
    exact ⟨rows, keys (new.exactRequests ▸ within.trans (selected_prefix rows))⟩

/-- The contributing writer can differ from the client which failed. For
any authenticated read frontier, having enough receipts suffices if the
authority histories have a common continuation. -/
public theorem Pass.recovery
    (pass : Pass registry limits rules grant work prior page.reports s t complete pairs lost)
    (effect : Hidden lost hidden)
    (earlier : History sqlite ledger scope limits rules grant work stream outcome xs before state all saved)
    (opened : Opened sqlite ledger journal)
    (pinned : journal.scope = scope)
    (lookup : Lookup sqlite ledger scope grant xs before.next page.reports u)
    (read : journal.prior grant page.reports u = .ok prior s)
    (bounds : ∀ row ∈ prior, row.ordinal < before.next)
    (source : xs ++ page.reports.toList <+: stream)
    (linear : Linear state (pairs ++ hidden) final)
    (later : History sqlite ledger scope limits rules grant work stream outcome ys after current more receipts)
    (common : Runtime.history final left = Runtime.history current right) :
    Recovery limits rules grant work (xs ++ page.reports.toList) ys
      (saved ++ (pairs ++ hidden)) receipts := by
  rw [← pinned] at lookup
  exact earlier.compare (pass.requests effect (lookup.agrees opened read bounds)).1
    source linear later common

/-- The named adapter forwards this request to the parent registry at the same IO state. -/
public def Forwarded (registry : Writer) (grant : RecordedGrant) (work : Descriptor)
    (item : Item (Except String ByteArray)) (bytes : ByteArray) (t : World) : Prop :=
  (attributedRegistry registry (parent grant) work.attempt).ensure item t =
    registry.ensure (rekey grant item bytes) t

/-- A cut inside one parent registration. Only the classifier up to
this row and the earlier positive calls have returned. The physical
trace must justify that execution reached this call. No return from
it, or even classification of a later row, is required. -/
public theorem at_call {first : List Row} {earlier rest : List (Item (Except String ByteArray))}
    {item : Item (Except String ByteArray)} {bytes : ByteArray}
    (through : first <+: page.reports.toList)
    (classified : Classified limits rules grant work prior first.toArray (earlier ++ item :: rest))
    (confirmed : Confirmed registry grant work.attempt s earlier t)
    (producer : item.origin.attempt = work.attempt)
    (built : item.evidence = .ok bytes)
    (opened : Opened sqlite ledger journal)
    (pinned : journal.scope = scope)
    (lookup : Lookup sqlite ledger scope grant xs before.next page.reports u)
    (read : journal.prior grant page.reports u = .ok prior s)
    (bounds : ∀ row ∈ prior, row.ordinal < before.next) :
    ∃ pairs, Runtime.Rounds registry (fun _ _ => pure ()) s pairs t ∧
      pairs.length = earlier.length ∧
      Forwarded registry grant work item bytes t ∧
      pairs.map Prod.fst ++ [rekey grant item bytes] <+:
        (due limits rules grant work (xs.map (·.report.1.name)) page.reports.toList).filterMap (submit grant) := by
  obtain ⟨pairs, rounds, count, same⟩ := confirmed.parentRounds
  refine ⟨pairs, rounds, count, ?_, ?_⟩
  · have sameAttempt : (work.attempt == work.attempt) = true := by
      change ((work.attempt.invocation == work.attempt.invocation) && (work.attempt.number == work.attempt.number)) = true; simp
    simp only [Forwarded, attributedRegistry, producer, sameAttempt, ↓reduceIte, built, IO.ofExcept_ok_eq, pure_bind]; rfl
  · change pairs.map Prod.fst = earlier.filterMap (submit grant) at same
    rw [← pinned] at lookup; rw [← due_congr (fun r mem _ => lookup.agrees opened read bounds r mem)]
    obtain ⟨tail, eq⟩ := through; have order := classified.exact; rw [List.toList_toArray] at order
    have submitted : submit grant item = some (rekey grant item bytes) := by simp [submit, built, Except.toOption]
    rw [← eq, due_append, ← order, List.filterMap_append, List.filterMap_append, same, List.filterMap_cons, submitted]; simp

/-- A selected visit reaches a failed registration or a failed checkpoint
submission. Its guards refer to the exact enrolled grant, confirmed work,
producer, poll and prior observations used by the deployed sweep. -/
public theorem failed_visit {ε : Type} {registrations : RegistrationSource}
    {store : Store} {resolve : String → Option (Endpoint ε)} {endpoint : Endpoint ε}
    {config : Config} {a b c d : World} {cause : IO.Error}
    (parsed : NamedCapacity.interpret grant.call.request.descriptor = .ok work)
    (matched : rules = config.selections.filter (fun rule =>
      rule.authority == work.authority && rule.profile == work.profile))
    (checked : Checked sqlite registrations grant rules a b)
    (active : rules.isEmpty = false)
    (route : resolve work.authority = some endpoint)
    (confirmed : NamedCapacity.confirm store endpoint grant.call b = .ok (.ok (work, grant.assignment)) c)
    (mode : IetsInventoryProfile.ofBinding work.profileBinding = .ok none)
    (position : journal.position grant c = .ok before d)
    (poll : Remote.pollFresh (admittedReader journal grant work before endpoint.reader) work.attempt work.source
      before.next before.terminal (config.reportPage.getD 32) d = .ok (.ok page) u)
    (proceed : (page.reports.isEmpty && page.terminal.isNone) = false)
    (read : journal.prior grant page.reports u = .ok prior s)
    (bounds : ∀ row ∈ prior, row.ordinal < before.next)
    (stop : (∃ reason, Rejected registry limits rules grant work prior page.reports s t reason ∧
        cause = diagnostic reason) ∨
      (∃ n, Interrupted registry limits rules grant work prior page.reports s t n cause) ∨
      ∃ v, Submitted sqlite registrations journal registry limits rules grant work prior before page s v (.error cause t)) :
    Failed sqlite registrations store resolve journal registry limits config grant a t cause ∧
      page.attempt = work.attempt ∧ page.source = work.source ∧ page.start = before.next ∧
      ∃ v complete pairs lost,
        Pass registry limits rules grant work prior page.reports s v complete pairs lost ∧
        (if complete then AppendResult journal grant before page.reports page.terminal v (.error cause t)
          else v = t) := by
  obtain ⟨_, raw, _, valid, same⟩ := poll_fresh_raw poll
  have identity : page.attempt = work.attempt ∧ page.source = work.source ∧ page.start = before.next :=
    same ▸ ⟨valid.sameAttempt, valid.sameSource, valid.sameStart⟩
  rcases stop with ⟨_, rejected, rfl⟩ | ⟨_, failed⟩ | ⟨v, submitted⟩
  · obtain ⟨pairs, pass⟩ := rejected.pass
    exact ⟨rejected.aborts parsed matched checked active route confirmed mode position poll read bounds,
      identity.1, identity.2.1, identity.2.2, t, false, pairs, none, pass, rfl⟩
  · obtain ⟨pairs, lost, pass⟩ := failed.pass
    exact ⟨failed.aborts parsed matched checked active route confirmed mode position poll read bounds,
      identity.1, identity.2.1, identity.2.2, t, false, pairs, lost, pass, rfl⟩
  · obtain ⟨_, _, _, loop, rfl, error⟩ := submitted
    obtain ⟨pairs, pass⟩ := Registered.pass ⟨_, _, loop⟩
    exact ⟨Registered.aborts ⟨_, _, _, loop, rfl, error⟩ proceed parsed matched checked active route confirmed mode position poll read bounds,
      identity.1, identity.2.1, identity.2.2, v, true, pairs, none, pass, _, error⟩

/-- Apply the authority law one call at a time. A hidden receipt is
allowed only for the parent invocation which actually raised an error.
For a refusal the represented state stops at the last positive reply. -/
public theorem Pass.linear {rep : World → Model → Prop}
    (pass : Pass registry limits rules grant work prior page.reports s t complete pairs lost)
    (initial : rep s state)
    (positive : ∀ a b start item key, rep a start →
      registry.ensure item a = .ok (.registered key) b →
      ∃ finish, Linear start [(item, key)] finish ∧ rep b finish)
    (error : ∀ a b start item cause, rep a start →
      registry.ensure item a = .error cause b →
      ∃ extra finish, Hidden (some item) extra ∧ Linear start extra finish ∧ rep b finish) :
    ∃ v extra finish, Runtime.Rounds registry (fun _ _ => pure ()) s pairs v ∧
      Hidden lost extra ∧ Linear state (pairs ++ extra) finish ∧ rep (if lost.isSome then t else v) finish := by
  obtain ⟨v, rounds, failed⟩ := pass.calls
  obtain ⟨middle, prefixCalls, represented⟩ := linear_rounds rounds initial positive
  cases lost with
  | none => exact ⟨v, [], middle, rounds, .unknown _, by simpa using prefixCalls, represented⟩
  | some item =>
    obtain ⟨cause, raised⟩ := failed item rfl
    obtain ⟨extra, finish, effect, suffixCalls, last⟩ := error _ _ _ _ _ represented raised
    exact ⟨v, extra, finish, rounds, effect, prefixCalls.append suffixCalls, last⟩

/-- Reading a matching range through the SQLite handle supplies the row
bound and retained seal. The explanation of that observed checkpoint
can use a different writer, later suffix or page partition. -/
public theorem Pass.readback {r z : World} {reopened : SQLite.Journal}
    (pass : Pass registry limits rules grant work prior page.reports s t complete pairs lost)
    (effect : Hidden lost hidden)
    (earlier : History sqlite ledger scope limits rules grant work stream outcome xs before state all saved)
    (opened : Opened sqlite ledger journal)
    (pinned : journal.scope = scope)
    (lookup : Lookup sqlite ledger scope grant xs before.next page.reports u)
    (read : journal.prior grant page.reports u = .ok prior s)
    (bounds : ∀ row ∈ prior, row.ordinal < before.next)
    (source : xs ++ page.reports.toList <+: stream)
    (linear : Linear state (pairs ++ hidden) final)
    (later : History sqlite ledger scope limits rules grant work stream outcome ys after current more receipts)
    (common : Runtime.history final left = Runtime.history current right)
    (handle : Opened sqlite ledger reopened)
    (same : reopened.scope = scope)
    (matched : reopened.readback grant before page.reports page.terminal r = .ok (some after) z) :
    Recorded sqlite ledger scope grant before page.reports page.terminal r z after ∧
      xs ++ page.reports.toList <+: ys ∧ saved ++ (pairs ++ hidden) <+: receipts ∧
      (∀ m, page.terminal = some m → after.terminal = some m) ∧
      ∀ p ∈ saved ++ (pairs ++ hidden), recorded current p.1 p.2 := by
  have recovery := pass.recovery effect earlier opened pinned lookup read bounds source linear later common
  have observed := handle.recorded matched
  obtain ⟨rows, order⟩ := recovery.covered (by
    simpa [earlier.recovered.frontier, later.recovered.frontier] using observed.covers)
  exact ⟨same ▸ observed, rows, order, observed.retains, fun p mem =>
    (later.recovered.retained p (later.recovered.returned _ (order.subset mem))).1⟩

/-- A state reached at an arbitrary cut of one retained sequence of
registry operations. Other clients can interleave with this consumer. -/
@[expose] public def AtCut (base : Model) (calls : List (Nat × Item ByteArray)) (state : Model) : Prop :=
  ∃ earlier, earlier <+: calls ∧ Runtime.history base earlier = state

private theorem AtCut.keeps {base : Model} {calls : List (Nat × Item ByteArray)}
    (cut : AtCut base calls state) : Runtime.Keeps state (Runtime.history base calls) := by
  obtain ⟨prefixOps, ⟨tail, rfl⟩, rfl⟩ := cut
  simp only [Runtime.history, List.foldl_append]
  exact Runtime.history_keeps _ tail

/-- A crash at a classifiable request needs no attributed registry effect.
If the retained page later covers that request, the contributing writer
obtained a positive reply for it. The key is forced even for an earlier
unanswered effect anywhere on the same registry history. -/
public theorem History.interrupted_call {first : List Row}
    {earlier rest : List (Item (Except String ByteArray))}
    {item : Item (Except String ByteArray)} {bytes : ByteArray}
    {base : Model} {calls : List (Nat × Item ByteArray)} {rep : World → Model → Prop}
    {r z : World} {reopened : SQLite.Journal}
    (old : History sqlite ledger scope limits rules grant work stream outcome xs before state all saved)
    (opened : Opened sqlite ledger journal) (pinned : journal.scope = scope)
    (lookup : Lookup sqlite ledger scope grant xs before.next page.reports u)
    (read : journal.prior grant page.reports u = .ok prior s)
    (bounds : ∀ row ∈ prior, row.ordinal < before.next)
    (source : xs ++ page.reports.toList <+: stream)
    (through : first <+: page.reports.toList)
    (classified : Classified limits rules grant work prior first.toArray (earlier ++ item :: rest))
    (confirmed : Confirmed registry grant work.attempt s earlier t)
    (producer : item.origin.attempt = work.attempt)
    (built : item.evidence = .ok bytes)
    (initial : rep s state)
    (positive : ∀ a b start request key, rep a start →
      registry.ensure request a = .ok (.registered key) b →
      ∃ finish, Linear start [(request, key)] finish ∧ rep b finish)
    (stopped : ∀ m, rep t m → AtCut base calls m)
    (later : History sqlite ledger scope limits rules grant work stream outcome ys after current more receipts)
    (observed : AtCut base calls current)
    (handle : Opened sqlite ledger reopened) (same : reopened.scope = scope)
    (matched : reopened.readback grant before page.reports page.terminal r = .ok (some after) z) :
    let request := rekey grant item bytes
    Recorded sqlite ledger scope grant before page.reports page.terminal r z after ∧
    Forwarded registry grant work item bytes t ∧ xs ++ page.reports.toList <+: ys ∧
      ∃ pairs key, Runtime.Rounds registry (fun _ _ => pure ()) s pairs t ∧
        pairs.length = earlier.length ∧ saved ++ pairs ++ [(request, key)] <+: receipts ∧
        (∀ upper, current.ensure upper request = (.registered key, current)) ∧
        (∀ m k, AtCut base calls m → recorded m request k → k = key) ∧
        ∃ (writer : Writer) (a b : World), writer.ensure request a = .ok (.registered key) b := by
  let request := rekey grant item bytes
  obtain ⟨ps, rounds, count, forwarded, order⟩ :=
    at_call through classified confirmed producer built opened pinned lookup read bounds
  obtain ⟨finish, linear, reached⟩ := linear_rounds rounds initial positive
  have retained := (stopped _ reached).keeps
  have rows := shorter source later.recovered.prefixRows (by
    simpa [old.recovered.frontier, later.recovered.frontier] using (handle.recorded matched).covers)
  have selected : (saved ++ ps).map Prod.fst ++ [request] <+: receipts.map Prod.fst := by
    rw [List.map_append, old.recovered.exactRequests, List.append_assoc, later.recovered.exactRequests]
    refine List.IsPrefix.trans ?_ (selected_prefix rows)
    rw [requests_append]; obtain ⟨tail, split⟩ := order; exact ⟨tail, by rw [← split, List.append_assoc]⟩
  obtain ⟨⟨i, key⟩, member, eq⟩ := List.mem_map.mp (selected.subset (List.mem_append_right _ (List.mem_singleton_self _)))
  change i = request at eq; subst i
  have binding := (later.recovered.retained _ (later.recovered.returned _ member)).1
  have present := observed.keeps _ _ binding
  refine ⟨same ▸ handle.recorded matched, forwarded, rows, ps, key, rounds, count, ?_,
    fun upper => current.ensure_replay upper _ _ binding, ?_, ?_⟩
  · apply receipt_prefix (current := Runtime.history base calls) (by simpa using selected)
    · intro p mem; rcases List.mem_append.mp mem with first | last
      · apply retained; rcases List.mem_append.mp first with previous | new
        · exact linear.retained.1 _ _ (old.recovered.retained _ (old.recovered.returned _ previous)).1
        · exact linear.retained.2 _ new
      · cases List.mem_singleton.mp last; exact present
    · exact fun p mem => observed.keeps _ _ (later.recovered.retained _ (later.recovered.returned _ mem)).1
  · intro m k cut known; have other := cut.keeps _ _ known; unfold recorded at present other
    cases other.symm.trans present; rfl
  · obtain ⟨_, writer, _, _, _, _, _, a, b, _, _, _, _, _, _, reply, _⟩ := later.receipt member
    exact ⟨writer, a, b, reply⟩

end Recovery

section RangeRecovery

variable {ε : Type} {endpoint : Endpoint ε} {sqlite ledger : System.FilePath} {journal : SQLite.Journal}
    {registry : Writer} {limits : Array Limit} {rules : Array Rule} {grant : RecordedGrant}
    {work : Descriptor} {before : SQLite.Position} {s t u v : World} {event : Event}
    {start : Hydra.AuthorityPromotion.State ByteArray} {source : Remote.PageHistory.Snapshot → Prop}
    {raw : List ByteArray} {report : ByteArray} {authority : Option String}

/-- One decoded open report at the exact grant frontier. -/
@[expose] public def openPage (work : Descriptor) (n : Nat) (event : Event) : Batch :=
  ⟨work.attempt, work.source, n, #[⟨n, event⟩], none⟩

variable {xs : List Row}

/-- OpenRelay gives the exact fresh poll used by the named scheduler.
The prior history supplies the length of the already consumed prefix. -/
public theorem relay_fresh
    (frontier : xs.length = before.next) (unsealed : before.terminal = none)
    (pull : ReportRanges.History.OpenRelay start source authority endpoint.reader work.attempt before.next s t)
    (covered : work.source :: raw <+: start.protectedLog)
    (stored : raw[before.next]? = some report)
    (parsed : IetsJournal.decodeReport report = .ok event) :
    (∃ snap, source snap ∧ Applied start snap ∧ snap.source = work.source ∧
      raw <+: snap.rows ∧ snap.outcome = none) ∧
    Remote.pollFresh (IetsJournal.reader endpoint.reader) work.attempt work.source
      before.next before.terminal 1 s = .ok (.ok (openPage work before.next event)) t := by
  let cursor : Remote.Cursor ByteArray Event IetsJournal.TerminalOutcome :=
    ⟨work.attempt, work.source, (xs.map (·.report)).toArray, before.terminal⟩
  have next : cursor.next = before.next := by simp [cursor, Remote.Cursor.next, frontier]
  obtain ⟨witness, result, poll, rows, _, _, terminal⟩ :=
    (show Streaming.OpenPull start source authority endpoint.reader cursor s t by unfold Streaming.OpenPull; rw [next]; exact pull).poll
      covered (by rw [next]; exact stored) parsed unsealed
  refine ⟨witness, ?_⟩
  have incomplete : cursor.outcome = none := by simp [Remote.Cursor.outcome, Remote.Cursor.completedMarker, cursor, unsealed]
  simp only [Remote.poll, show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, incomplete, Option.isSome_none] at poll
  apply Triple.of_ok poll; set_option experimental.vcgen true in vcgen
  · simp_all
  · rename_i cause u hpoll_eq _ hpage hEq hu; rw [hpage, hu] at hpoll_eq; cases hEq
    obtain ⟨_, input, _, valid, rfl⟩ := poll_fresh_raw (pos := ⟨cursor.next, cursor.terminal⟩) (by simpa [cursor] using hpoll_eq)
    rw [← next]; convert hpoll_eq using 1; simp only at rows terminal
    simp [openPage, rows, terminal, valid.sameAttempt, valid.sameSource, valid.sameStart]

/-- The consumer checked prior answers and classified the complete page. -/
public def CheckedPage (journal : SQLite.Journal) (grant : RecordedGrant) (work : Descriptor)
    (before : SQLite.Position) (rows : SQLite.Rows) (s t : World) : Prop :=
  checkRows journal grant work before rows s = .ok () t

/-- The actual admission reader can return a valid active page only by
recovering an accepted prefix or by successfully admitting the same live
reply. The storage meaning of those callbacks is an adapter obligation. -/
public theorem required_admission {page : Batch} {limit : Nat} {terminal : SQLite.Seal}
    (read : (admittedReader journal grant work before endpoint.reader).readPage
      work.attempt before.next limit s = .ok (.page page) t)
    (exactStart : page.start = before.next)
    (valid : Remote.validatePage work.attempt work.source before.next before.terminal page limit =
      .ok terminal)
    (active : (page.reports.isEmpty && terminal.isNone) = false) :
    (∃ rows, journal.pending grant before s = .ok (some (rows, page.terminal)) t ∧
      page.reports = rows.take limit) ∨
    (∃ x y z, journal.pending grant before s = .ok none x ∧
      (IetsJournal.reader endpoint.reader).readPage work.attempt before.next limit x = .ok (.page page) y ∧
      CheckedPage journal grant work before page.reports y z ∧
      journal.accept grant before page.reports terminal z = .ok () t) := by
  dsimp only [CheckedPage]
  apply Triple.of_ok read; unfold admittedReader
  set_option experimental.vcgen true in vcgen
  · simp_all
    grind
  all_goals revert active
  all_goals simp_all
  all_goals first
    | grind
    | (cases ‹Option (Array Row × SQLite.Seal)› with
      | none => simp
      | some p => exact absurd rfl (‹∀ rows terminal, _ ≠ some (rows, terminal)› p.1 p.2))

/-- The raw reader reply and its normalized marker, with the actual
admission calls. A pending answer may be wider than this visit. Its
provenance across transactions requires protected storage history. -/
public def PollAdmission {ε : Type} (endpoint : Endpoint ε) (journal : SQLite.Journal)
    (grant : RecordedGrant) (work : Descriptor) (before : SQLite.Position)
    (limit : Nat) (s t : World) (raw page : Batch) : Prop :=
  Remote.pollFresh (admittedReader journal grant work before endpoint.reader) work.attempt work.source
    before.next before.terminal limit s = .ok (.ok page) t ∧
  (admittedReader journal grant work before endpoint.reader).readPage work.attempt before.next limit s =
    .ok (.page raw) t ∧
  raw.start = before.next ∧ page = {raw with terminal := page.terminal} ∧
  Remote.validatePage work.attempt work.source before.next before.terminal raw limit =
    .ok page.terminal ∧
  ((∃ rows, journal.pending grant before s = .ok (some (rows, raw.terminal)) t ∧
      page.reports = rows.take limit ∧
      rows = page.reports ++ rows.extract page.reports.size) ∨
    (∃ x y z, journal.pending grant before s = .ok none x ∧
      (IetsJournal.reader endpoint.reader).readPage work.attempt before.next limit x = .ok (.page raw) y ∧
      CheckedPage journal grant work before page.reports y z ∧
      journal.accept grant before page.reports page.terminal z = .ok () t))

/-- Unpack the successful poll without confusing a retained marker with
a marker supplied by the producer on this read. -/
public theorem poll_admission {page input : Batch} {limit : Nat}
    (polled : Remote.pollFresh (admittedReader journal grant work before endpoint.reader)
      work.attempt work.source before.next before.terminal limit s = .ok (.ok page) t)
    (read : (admittedReader journal grant work before endpoint.reader).readPage
      work.attempt before.next limit s = .ok (.page input) t)
    (active : (page.reports.isEmpty && page.terminal.isNone) = false) :
    PollAdmission endpoint journal grant work before limit s t input page := by
  refine ⟨polled, read, ?_⟩
  obtain ⟨exactStart, marker, valid, rfl⟩ : input.start = before.next ∧
      ∃ marker, Remote.validatePage work.attempt work.source before.next before.terminal input limit = .ok marker ∧
        page = {input with terminal := marker} := by
    apply Triple.of_ok polled; unfold Remote.pollFresh
    set_option experimental.vcgen true in vcgen <;> simp_all [bind, Except.bind]
    cases valid : Remote.validatePage work.attempt work.source before.next before.terminal input limit with
    | error => simp_all
    | ok marker =>
      simp_all [pure, Except.pure]
      cases marker <;> simp_all
      have h := ‹(if _ then _ else _) = Except.ok page›; split at h <;> cases h; rfl
  refine ⟨exactStart, rfl, valid, ?_⟩
  rcases required_admission (endpoint := endpoint) read exactStart valid active with ⟨rows, pending, prefixRows⟩ | live
  · refine .inl ⟨rows, pending, prefixRows, ?_⟩
    dsimp only; rw [prefixRows]; simp
    by_cases h : limit ≤ rows.size
    · rw [Nat.min_eq_left h, Array.extract_append_extract]; simp [Nat.max_eq_right h]
    · have le : rows.size ≤ limit := by omega
      simp [Nat.min_eq_right le]; apply Array.toList_inj.mp
      simp [List.take_of_length_le (show rows.toList.length ≤ limit by simpa)]
  · exact .inr live

/-- Even a key learned through a hidden effect has a specific admission
path at its first answer. The same poll ends where the registration pass
begins. This does not authenticate a pending answer independently. -/
public theorem History.admitted_origin {scope : SQLite.Scope} {stream : List Row}
    {outcome : IetsJournal.TerminalOutcome} {pos : SQLite.Position} {state : Model}
    {all saved : Pairs} {intent : RealizationHandoff.SelectedIntent} {key : Key}
    (history : History sqlite ledger scope limits rules grant work stream outcome xs pos state all saved)
    (positive : (intent, key) ∈ all) :
    ∃ (ε : Type) (endpoint : Endpoint ε) (journal : SQLite.Journal) (before : SQLite.Position)
      (limit : Nat) (s t : World) (page input : Batch) (row : Row) (index : Nat),
      Opened sqlite ledger journal ∧ journal.scope = scope ∧
      PollAdmission endpoint journal grant work before limit s t input page ∧
      CitedPass journal limits rules grant work page.reports t intent key ∧
      input.reports.toList[index]? = some row ∧
      stream[intent.ordinal]? = some row ∧ intent.ordinal = before.next + index ∧
      (∃ earlier later, stream = earlier ++ row :: later ∧ earlier.length = intent.ordinal ∧
        intent.origin.name ∉ earlier.map (·.report.1.name)) ∧
      SuppliesIntent limits rules grant work row intent := by
  obtain ⟨ε, endpoint, journal, before, limit, s, t, page, input, row, index, poll, read,
    atInput, atStream, ordinal, _, first, opened, pinned, calls, supplied⟩ := history.polled_origin positive
  have active : (page.reports.isEmpty && page.terminal.isNone) = false := by
    obtain ⟨_, other, observed, _, same⟩ := poll_fresh_raw poll
    rw [read] at observed; cases observed
    have bound := (List.getElem?_eq_some_iff.mp atInput).choose
    simp [same, Array.isEmpty, show input.reports.size ≠ 0 by simp at bound; omega]
  exact ⟨ε, endpoint, journal, before, limit, s, t, page, input, row, index, opened, pinned,
    poll_admission (endpoint := endpoint) poll read active, calls, atInput, atStream, ordinal, first, supplied⟩

/-- The relay can occur during this visit or before an interruption. The
second case uses the exact saved report without another producer read. -/
public def Admission (journal : SQLite.Journal) (grant : RecordedGrant) (work : Descriptor)
    (before : SQLite.Position) (event : Event) (s x y t : World) : Prop :=
  let rows : SQLite.Rows := #[⟨before.next, event⟩]
  (journal.pending grant before s = .ok none x ∧ ∃ z,
    CheckedPage journal grant work before rows y z ∧
    journal.accept grant before rows none z = .ok () t) ∨
  journal.pending grant before s = .ok (some (rows, none)) t

/-- A live or retained open report reaches the actual consumer poll. -/
public theorem Admission.poll {x y : World}
    (admitted : Admission journal grant work before event s x y t)
    (unsealed : before.terminal = none)
    (rawPoll : Remote.pollFresh (IetsJournal.reader endpoint.reader) work.attempt work.source
      before.next before.terminal 1 x = .ok (.ok (openPage work before.next event)) y) :
    Remote.pollFresh (admittedReader journal grant work before endpoint.reader) work.attempt work.source
      before.next before.terminal 1 s = .ok (.ok (openPage work before.next event)) t := by
  obtain ⟨n, marker⟩ := before; change marker = none at unsealed; subst marker
  have rawRead : (IetsJournal.reader endpoint.reader).readPage work.attempt n 1 x =
      .ok (.page (openPage work n event)) y := by
    obtain ⟨_, page, read, _, same⟩ := poll_fresh_raw (pos := ⟨n, none⟩) rawPoll
    exact (same ▸ read)
  have valid : Remote.validatePage work.attempt work.source n none (openPage work n event) 1 = .ok none := by
    simp [Remote.validatePage, openPage, bind, Except.bind]; rfl
  have read : (admittedReader journal grant work ⟨n, none⟩ endpoint.reader).readPage work.attempt n 1 s =
      .ok (.page (openPage work n event)) t := by
    apply Triple.ok_of; unfold admittedReader
    rcases admitted with ⟨unread, z, checked, saved⟩ | replay <;>
      (set_option experimental.vcgen true in vcgen <;> simp_all [CheckedPage, openPage] <;> grind)
  apply Triple.ok_of; unfold Remote.pollFresh
  set_option experimental.vcgen true in vcgen
  all_goals simp_all [openPage, bind, Except.bind, pure, Except.pure]

variable {registrations : RegistrationSource} {store : Store} {resolve : String → Option (Endpoint ε)}
    {config : Config} {a b c : World}

/-- On the selected route, a returned scheduler action with this
one-report poll had to run the registration loop and append that report.
Neither a quiet poll nor the unselected branch could give this result. -/
public theorem appended_open
    (done : Returned sqlite registrations store resolve journal registry limits config grant a t)
    (decoded : NamedCapacity.interpret grant.call.request.descriptor = .ok work)
    (matched : rules = config.selections.filter (fun rule =>
        rule.authority == work.authority && rule.profile == work.profile))
    (active : rules.isEmpty = false)
    (checked : Checked sqlite registrations grant rules a b)
    (route : resolve work.authority = some endpoint)
    (confirmed : NamedCapacity.confirm store endpoint grant.call b = .ok (.ok (work, grant.assignment)) c)
    (position : journal.position grant c = .ok before s)
    (width : config.reportPage.getD 32 = 1)
    (poll : Remote.pollFresh (admittedReader journal grant work before endpoint.reader) work.attempt work.source
      before.next before.terminal 1 s = .ok (.ok (openPage work before.next event)) u) :
    Appended journal registry limits rules grant work before (openPage work before.next event) u t := by
  obtain ⟨w, rs, p, parsed, policy, sel, branch⟩ := returned done
  cases Except.ok.inj (parsed.symm.trans decoded); rw [← matched] at policy; subst rs
  unfold Checked at sel checked; obtain rfl := (EST.Out.ok.inj (sel.symm.trans checked)).2
  rcases branch with ⟨empty, _⟩ | ⟨_, reader, q, routed, confirmation, _, observed⟩
  · simp [active] at empty
  obtain rfl := Option.some.inj (routed.symm.trans route)
  obtain rfl := (EST.Out.ok.inj (confirmation.symm.trans confirmed)).2
  obtain ⟨pos, x, result, y, atPos, got, alternatives⟩ := observed
  obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj (atPos.symm.trans position)
  rw [width] at got; obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj (got.symm.trans poll)
  rcases alternatives with ⟨bad, _⟩ | ⟨page, same, idle | ⟨_, advanced⟩⟩
  · contradiction
  · cases same; cases idle.1
  · cases same; exact advanced

variable {job : Iets.Job} {rule : Rule} {path : Option String} {line : String}

private theorem at_output {items : List (Item (Except String ByteArray))}
    {item : Item (Except String ByteArray)}
    (calls : Confirmed registry grant work.attempt s items t) (present : item ∈ items) :
    ∃ earlier rest bytes key i j, items = earlier ++ item :: rest ∧
      Confirmed registry grant work.attempt s earlier i ∧ item.evidence = .ok bytes ∧
      registry.ensure (rekey grant item bytes) i = .ok (.registered key) j := by
  induction calls with
  | nil => contradiction
  | @push earlier u v last bytes key prior _ built got ih =>
    rcases List.mem_append.mp present with old | final
    · obtain ⟨first, rest, b, k, i, j, eq, h⟩ := ih old
      exact ⟨first, rest ++ [last], b, k, i, j, by rw [eq]; simp, h⟩
    · cases List.mem_singleton.mp final; exact ⟨earlier, [], _, _, _, _, rfl, prior, built, got⟩

/-- Only calls actually reached from this prior read, in the ordered
registration loop for this page, need a matching reference transition. -/
public def Compared (registry : Writer) (base : Model) (calls : List (Nat × Item ByteArray))
    (journal : SQLite.Journal) (grant : RecordedGrant) (work : Descriptor)
    (rows : SQLite.Rows) (s : World) (items : List (Item (Except String ByteArray))) : Prop :=
  ∀ prior x earlier item rest bytes key i j,
    journal.prior grant rows s = .ok prior x →
    items = earlier ++ item :: rest →
    Confirmed registry grant work.attempt x earlier i →
    item.evidence = .ok bytes →
    registry.ensure (rekey grant item bytes) i = .ok (.registered key) j →
    ∃ front tail upper next, calls = front ++ (upper, rekey grant item bytes) :: tail ∧
      (Runtime.history base front).ensure upper (rekey grant item bytes) = (.registered key, next)

variable {base : Model} {calls : List (Nat × Item ByteArray)}

/-- The first answer for this selected name produces a positive parent
registration between the prior query and the checkpoint write. -/
public theorem selected_open
    (done : Appended journal registry limits rules grant work before
      (openPage work before.next (⟨rule.name, .ok job⟩, line)) u t)
    (opened : Opened sqlite ledger journal)
    (lookup : Lookup sqlite ledger journal.scope grant xs before.next
      #[⟨before.next, ⟨rule.name, .ok job⟩, line⟩] u)
    (fresh : rule.name ∉ xs.map (·.report.1.name))
    (chosen : rule ∈ rules) (output : (rule.output, path) ∈ job.outputs)
    (compared : Compared registry base calls journal grant work
      #[⟨before.next, ⟨rule.name, .ok job⟩, line⟩] u
      (due limits rules grant work (xs.map (·.report.1.name))
        [⟨before.next, ⟨rule.name, .ok job⟩, line⟩])) :
    ∃ prior x y bytes key i j,
      let rows : SQLite.Rows := #[⟨before.next, ⟨rule.name, .ok job⟩, line⟩]
      journal.prior grant rows u = .ok prior x ∧
      Confirmed registry grant work.attempt x
        (due limits rules grant work (xs.map (·.report.1.name)) rows.toList) y ∧
      build limits rules grant ⟨work.attempt, ⟨grant.call, work.source, work.authority⟩,
        before.next, rule.name, job⟩ rule.output = .ok bytes ∧
      registry.ensure ⟨⟨parent grant, rule.name, rule.output⟩, before.next, bytes⟩ i =
        .ok (.registered key) j ∧
      AppendResult journal grant before rows none y (.ok () t) ∧
      recorded (Runtime.history base calls) ⟨⟨parent grant, rule.name, rule.output⟩, before.next, bytes⟩ key := by
  obtain ⟨prior, x, y, read, calls, append⟩ := done.replayed opened lookup
  have selected := (mem_selectedOutputs_iff rules rule.name job rule.output).mpr ⟨⟨rule, chosen, rfl, rfl⟩, path, output⟩
  let item : Item (Except String ByteArray) :=
    ⟨⟨work.attempt, rule.name, rule.output⟩, before.next, build limits rules grant
      ⟨work.attempt, ⟨grant.call, work.source, work.authority⟩, before.next, rule.name, job⟩ rule.output⟩
  have present : item ∈ due limits rules grant work (xs.map (·.report.1.name)) [⟨before.next, ⟨rule.name, .ok job⟩, line⟩] := by
    simp only [due, demand, fresh, ↓reduceIte, List.append_nil]
    exact List.mem_map.mpr ⟨rule.output, Array.mem_toList_iff.mpr selected, rfl⟩
  obtain ⟨front, rest, bytes, key, i, j, eq, earlier, built, receipt⟩ := at_output calls present
  obtain ⟨history, tail, upper, next, atCall, transition⟩ := compared prior x front item rest bytes key i j read eq earlier built receipt
  refine ⟨prior, x, y, bytes, key, i, j, read, calls, built, receipt, append, ?_⟩
  rw [atCall]; have retained := (Runtime.hidden_receipt history transition tail).2
  unfold Runtime.history at transition retained ⊢; simp only [List.foldl_append, List.foldl_cons, transition]; exact retained

/-- Authenticate every protected byte row at its absolute ordinal in the
same producer history used by both checkpoint explanations. -/
public def Aligned (raw : List ByteArray) (stream : List Row) : Prop :=
  ∀ n bytes, raw[n]? = some bytes → ∃ event, IetsJournal.decodeReport bytes = .ok event ∧
    stream[n]? = some (⟨n, event⟩ : Row)

variable {stream ys : List Row} {after : SQLite.Position} {outcome : IetsJournal.TerminalOutcome}
    {state current : Model} {all saved more receipts : Pairs}
    {handle : SQLite.Journal} {r z : World}

private theorem extended
    (old : xs <+: stream) (frontier : xs.length = before.next)
    (later : ys <+: stream) (covers : before.next + 1 ≤ ys.length)
    (aligned : Aligned raw stream) (stored : raw[before.next]? = some report)
    (parsed : IetsJournal.decodeReport report = .ok event) :
    xs ++ [⟨before.next, event⟩] <+: ys := by
  obtain ⟨e, decoded, entry⟩ := aligned _ _ stored
  obtain rfl := Except.ok.inj (decoded.symm.trans parsed)
  obtain ⟨bound, atIndex⟩ := List.getElem?_eq_some_iff.mp entry
  apply shorter _ later (by simpa [frontier] using covers)
  apply List.prefix_iff_eq_take.mpr
  rw [List.length_append, List.length_singleton, frontier, List.take_succ_eq_append_getElem bound,
    atIndex, ← frontier, ← List.prefix_iff_eq_take.mp old]

/-- A selected answer in a protected open range passed the real scheduler's
grant and route checks, registered its parent intent, and reached append.
A later successful readback on the same ledger may include a competing
suffix. Its contributing history retains the same request and key. -/
public theorem History.open_receipt {x y : World}
    (old : History sqlite ledger journal.scope limits rules grant work stream outcome xs before state all saved)
    (done : Returned sqlite registrations store resolve journal registry limits config grant a t)
    (decoded : NamedCapacity.interpret grant.call.request.descriptor = .ok work)
    (matched : rules = config.selections.filter (fun rule =>
        rule.authority == work.authority && rule.profile == work.profile))
    (checked : Checked sqlite registrations grant rules a b)
    (route : resolve work.authority = some endpoint)
    (confirmed : NamedCapacity.confirm store endpoint grant.call b = .ok (.ok (work, grant.assignment)) c)
    (position : journal.position grant c = .ok before s)
    (width : config.reportPage.getD 32 = 1)
    (unsealed : before.terminal = none)
    (pull : ReportRanges.History.OpenRelay start source (some work.authority) endpoint.reader
      work.attempt before.next x y)
    (admitted : Admission journal grant work before (⟨rule.name, .ok job⟩, line) s x y u)
    (covered : work.source :: raw <+: start.protectedLog)
    (aligned : Aligned raw stream) (stored : raw[before.next]? = some report)
    (parsed : IetsJournal.decodeReport report = .ok (⟨rule.name, .ok job⟩, line))
    (opened : Opened sqlite ledger journal)
    (lookup : Lookup sqlite ledger journal.scope grant xs before.next
      #[⟨before.next, ⟨rule.name, .ok job⟩, line⟩] u)
    (fresh : rule.name ∉ xs.map (·.report.1.name))
    (chosen : rule ∈ rules) (output : (rule.output, path) ∈ job.outputs)
    (reopened : Opened sqlite ledger handle) (same : handle.scope = journal.scope)
    (readback : handle.readback grant before #[⟨before.next, ⟨rule.name, .ok job⟩, line⟩] none r =
        .ok (some after) z)
    (later : History sqlite ledger journal.scope limits rules grant work stream outcome ys after current more receipts)
    (compared : Compared registry base calls journal grant work
      #[⟨before.next, ⟨rule.name, .ok job⟩, line⟩] u
      (due limits rules grant work (xs.map (·.report.1.name))
        [⟨before.next, ⟨rule.name, .ok job⟩, line⟩])) (observed : AtCut base calls current) :
    let rows : SQLite.Rows := #[⟨before.next, ⟨rule.name, .ok job⟩, line⟩]
    (∃ snap, source snap ∧ Applied start snap ∧ snap.source = work.source ∧
      raw <+: snap.rows ∧ snap.outcome = none) ∧
    Remote.pollFresh (admittedReader journal grant work before endpoint.reader) work.attempt work.source
      before.next before.terminal 1 s =
        .ok (.ok (openPage work before.next (⟨rule.name, .ok job⟩, line))) u ∧
    Recorded sqlite ledger journal.scope grant before rows none r z after ∧
    xs ++ rows.toList <+: ys ∧
    ∃ prior x y bytes key i j,
      let request : Item ByteArray := ⟨⟨parent grant, rule.name, rule.output⟩, before.next, bytes⟩
      journal.prior grant rows u = .ok prior x ∧
      Confirmed registry grant work.attempt x
        (due limits rules grant work (xs.map (·.report.1.name)) rows.toList) y ∧
      build limits rules grant ⟨work.attempt, ⟨grant.call, work.source, work.authority⟩,
        before.next, rule.name, job⟩ rule.output = .ok bytes ∧
      registry.ensure request i = .ok (.registered key) j ∧
      AppendResult journal grant before rows none y (.ok () t) ∧
      (request, key) ∈ receipts ∧ recorded current request key ∧
      recorded (Runtime.history base calls) request key := by
  obtain ⟨snap, rawPoll⟩ := relay_fresh old.recovered.frontier unsealed pull covered stored parsed
  have poll := admitted.poll unsealed rawPoll
  have active : rules.isEmpty = false := Array.isEmpty_eq_false_iff.mpr fun empty => by simp [empty] at chosen
  have doneAt := appended_open done decoded matched active checked route confirmed position width poll
  obtain ⟨prior, x, y, bytes, key, i, j, read, rounds, built, got, appended, here⟩ :=
    selected_open doneAt opened lookup fresh chosen output compared
  have retained := reopened.recorded readback
  have rows := extended old.recovered.prefixRows old.recovered.frontier later.recovered.prefixRows
    (later.recovered.frontier ▸ retained.covers) aligned stored parsed
  refine ⟨snap, poll, same ▸ retained, rows, prior, x, y, bytes, key, i, j, read, rounds, built, got, appended, ?_⟩
  obtain ⟨_, split⟩ := rows
  obtain ⟨_, _, built', member, binding⟩ := later.first (by rw [← split, List.append_assoc]; rfl) fresh chosen output
  obtain rfl := Except.ok.inj (built'.symm.trans built)
  have there := observed.keeps _ _ binding
  unfold recorded at here there; cases here.symm.trans there; exact ⟨member, binding, here⟩

/-- A positive binding at any protected cut fixes every definitive retry
answer at a later serving position, even after a change of writer.
The IO adapter must implement ensure at that position. An IO error
supplies no answer. -/
public theorem protected_retry
    {initial final : Hydra.AuthorityPromotion.State (Nat × Item ByteArray)}
    {epoch : Nat} {view : List (Nat × Item ByteArray)}
    {request : Item ByteArray} {key : Key} {answer}
    (binding : recorded (Runtime.history base calls) request key)
    (covered : calls <+: initial.protectedLog)
    (steps : Relation.ReflTransGen Hydra.AuthorityPromotion.State.Step initial final)
    (served : final.CanServe epoch view)
    (retry : registry.ensure request s = .ok answer t)
    (adapter : ∀ result, registry.ensure request s = .ok result t →
      ∃ upper, ((Runtime.history base view).ensure upper request).1 = result) :
    answer = .registered key ∧
      ∀ limit, (Runtime.history base view).ensure limit request =
        (.registered key, Runtime.history base view) := by
  have keep := covered.trans (Hydra.AuthorityPromotion.State.served_prefix_of_steps steps served)
  have retained := AtCut.keeps (base := base) (calls := view) ⟨calls, keep, rfl⟩ request key binding
  have replay := fun n => (Runtime.history base view).ensure_replay n request key retained
  obtain ⟨upper, same⟩ := adapter answer retry
  rw [replay] at same
  exact ⟨same.symm, replay⟩

end RangeRecovery

section OpenRange

variable {sqlite ledger : System.FilePath} {scope : SQLite.Scope}
    {limits : Array Limit} {rules : Array Rule} {grant : RecordedGrant}
    {work : Descriptor} {raw : List ByteArray} {stream xs : List Row}
    {source : Remote.PageHistory.Snapshot → Prop} {state final : Model}
    {pairs all saved : Pairs} {attempts : Attempts} {commit : Bool}
    {event : Event} {outcome : IetsJournal.TerminalOutcome}

/-- The actual selected route up to the cursor read. The configured
policy is checked against the grant at each visit, including retries. -/
public def Ready {ε : Type} (sqlite : System.FilePath) (registrations : RegistrationSource)
    (store : Store) (resolve : String → Option (Endpoint ε)) (endpoint : Endpoint ε)
    (config : Config) (rules : Array Rule) (grant : RecordedGrant) (work : Descriptor)
    (entry position : World) : Prop :=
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
    (state final : Model) (event : Event) (pairs : Pairs) (commit : Bool) : Prop where
  /-- Any visit can use a newly opened reader and registry. The registry
  comparison is ordered after all effects of the previous visit. -/
  | issued {ε : Type} {endpoint : Endpoint ε} {journal : SQLite.Journal} {registry : Writer}
      {start : Hydra.AuthorityPromotion.State ByteArray} {report : ByteArray}
      {prior : SQLite.Rows} {a b c s t x y : World}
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
    have exactPage := (passed.requests (.unknown none) (xs := xs) (lookup.agrees opened read bounds)).2 rfl
    exact ⟨⟨_, stored, parsed⟩, exactPage.2.2, linear.retained⟩

/-- After an unpublished checkpoint, retrying that offset uses exactly
the same evidence and receives the same keys in order. -/
public theorem OpenVisit.retry {next : Model} {other : Event} {again : Pairs}
    (failed : OpenVisit sqlite ledger scope limits rules grant work source raw xs state final event pairs false)
    (retried : OpenVisit sqlite ledger scope limits rules grant work source raw xs final next other again commit) :
    event = other ∧ pairs = again := by
  obtain ⟨⟨_, h, first⟩, order, _, recorded⟩ := failed.calls
  obtain ⟨⟨_, h', second⟩, order', held, recorded'⟩ := retried.calls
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
      obtain ⟨_, rawPoll⟩ := relay_fresh (before := ⟨xs.length, none⟩) ih.recovered.frontier rfl pull covered localRow parsed
      have more := extended (before := ⟨xs.length, none⟩) ih.recovered.prefixRows rfl (List.prefix_refl stream)
        (by obtain ⟨_, _, entry⟩ := aligned _ _ stored; exact (List.getElem?_eq_some_iff.mp entry).choose) aligned stored parsed
      have result := History.visit (endpoint := endpoint) ih opened pinned pos (admitted.poll rfl rawPoll) more rfl
        (by intro _ _ h; cases h) lookup read bounds passed (.unknown none) (by simpa using linear) write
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
    clear ok; induction run with | start => rfl | @step _ _ _ _ _ commit _ _ _ ih => cases commit <;> simp [ih]
  exact ⟨count ▸ List.prefix_iff_eq_take.mp ok.prefixRows, ok.exactRequests, fun p h => (ok.retained p h).1⟩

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
  simp [found] at atRow; omega

/-- Mismatched identities, gaps and stale pages cannot be mistaken for
successful fresh polls. This also covers an old page sent again after
the durable cursor advanced, even if every byte still matches. -/
public theorem refused_page {ε : Type} {endpoint : Endpoint ε}
    {before : SQLite.Position} {limit : Nat} {page : Batch} {s t : World}
    (read : (IetsJournal.reader endpoint.reader).readPage work.attempt before.next limit s =
      .ok (.page page) t)
    (invalid : ¬ Accepts ⟨work.attempt, work.source, before.next, before.terminal⟩ limit page) :
    ∀ result u, Remote.pollFresh (IetsJournal.reader endpoint.reader) work.attempt work.source
      before.next before.terminal limit s ≠ .ok (.ok result) u := by
  intro result u ok
  obtain ⟨_, raw, polled, valid, _⟩ := poll_fresh_raw ok
  rw [read] at polled; cases polled; exact invalid valid

variable {ε : Type} {registrations : RegistrationSource} {store : Store}
    {resolve : String → Option (Endpoint ε)} {endpoint : Endpoint ε} {config : Config}
    {journal : SQLite.Journal} {registry : Writer} {entry a b c : World}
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
    by_cases same : page.start = before.next
    · have step {reason : Remote.Error} (h : Remote.validatePage work.attempt work.source before.next before.terminal page 1 = .error reason) :
          Remote.pollFresh (admittedReader journal grant work before endpoint.reader) work.attempt work.source
            before.next before.terminal 1 b = .ok (.error reason) c := by
        apply Triple.ok_of; unfold Remote.pollFresh; set_option experimental.vcgen true in vcgen <;> simp_all [bind, Except.bind]
      by_cases att : page.attempt = work.attempt
      · have bad : page.source ≠ work.source := (wrong.resolve_left (not_not.mpr same)).resolve_left (not_not.mpr att)
        exact ⟨.wrongSource, by decide, step (by simp [Remote.validatePage, att, bad]; rfl)⟩
      · exact ⟨.wrongAttempt, by decide, step (by simp [Remote.validatePage, att]; rfl)⟩
    · refine ⟨.wrongStart before.next page.start, by simp, Triple.ok_of ?_⟩
      unfold Remote.pollFresh; set_option experimental.vcgen true in vcgen <;> simp_all
  obtain ⟨reason, known, polled⟩ := err; refine ⟨reason, polled, ?_⟩
  obtain ⟨parsed, matched, active, width, route, mode, check, checked, confirmed⟩ := ready
  unfold Checked at checked; unfold Failed advance advanceUsing; apply Triple.error_of
  set_option experimental.vcgen true in vcgen
  all_goals try exact (fun _ _ _ _ => True)
  all_goals simp_all +zetaDelta [rulesFor]
  all_goals grind

/-- A successful append on this path also witnesses the actual
scheduler return. For a lost acknowledgment use Registered.aborts.
An abandoned write does not imply either return. -/
public theorem Ready.acknowledged {s t u : World} {prior : SQLite.Rows}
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
  unfold Checked at checked; unfold advance advanceUsing
  apply Triple.ok_of
  set_option experimental.vcgen true in vcgen
  · exact fun pref _ b st => b = pref.foldl restore (initial grant work) ∧ st = s
  all_goals revert bounds
  all_goals simp_all +zetaDelta [rulesFor, List.foldl_append, Array.foldl_toList, restore, initial, build, parent]
  all_goals first | grind | (refine ⟨_, Array.mem_toList_iff.mp ?_, ‹_›⟩; simp_all)

end OpenRange

end Hydra.Controller.NamedEvaluationMaterialization.Visit
