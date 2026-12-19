module

public import HydraSystemLaws.Queue.NamedEvaluationMaterialization.Readback
import all HydraSystemLaws.Queue.NamedEvaluationMaterialization.History
import all HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Interrupted
import all HydraQueueSQLite.NamedEvaluationMaterialization
import all HydraQueueLaws.Registry.ReportMaterialization.Interrupted
import all HydraQueueLaws.Registry.ReportMaterialization.History
import all HydraRegistryLaws.Protocol.ReportMaterialization
import HydraFoundationProof.WP

/-! Compare the registration effects of a failed visit to the durable
prefix observed later. A different writer may have committed that prefix
in pages of different sizes. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Visit

open Hydra.Completion (Key)
open Hydra.Completion.ResourceReservation (Limit Store)
open Hydra.Completion.ResourceReservedSQLite (RecordedGrant)
open Hydra.Controller.RemoteEvaluationWork
open Hydra.Controller.ReportMaterialization
open Hydra.Evaluator
open Hydra.Protocol.ReportMaterialization (recorded)
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Writer" => RealizationHandoff.Registry Journal.Attempt (List String) String ByteArray
local notation "Batch" => Journal.Page ByteArray (Iets.Report × String) IetsJournal.TerminalOutcome
local notation "Model" => Hydra.Realization.Registration.State Journal.Attempt (List String) String ByteArray
local notation "Row" => Journal.ReportAt (Iets.Report × String)
local notation "Pairs" => List (Item ByteArray × Key)

variable {scope : SQLite.Scope} {sqlite ledger : System.FilePath} {journal : SQLite.Journal}
    {registry : Writer}
    {limits : Array Limit} {rules : Array Rule} {grant : RecordedGrant} {work : Descriptor}
    {stream xs ys : List Row} {outcome : IetsJournal.TerminalOutcome} {before after : SQLite.Position}
    {state final current : Model} {all saved more receipts pairs hidden : Pairs}
    {page : Batch} {prior : SQLite.Rows} {s t u : Token} {complete : Bool}
    {lost : Option (Item ByteArray)} {left right : List (Nat × Item ByteArray)}

private theorem Linear.prepend {ps : Pairs} {gap : List (Nat × Item ByteArray)}
    (steps : Linear (Runtime.history state gap) ps final) : Linear state ps final := by
  generalize eq : Runtime.history state gap = start at steps
  cases steps with
  | gap _ calls =>
    subst start
    simpa only [Runtime.history, List.foldl_append] using Linear.gap state (gap ++ calls)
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
public theorem linear_rounds {rep : Token → Model → Prop}
    (rounds : Runtime.Rounds registry (fun _ _ => pure ()) s pairs t)
    (initial : rep s state)
    (positive : ∀ a b start item key, rep a start →
      registry.ensure item a = .ok (.registered key) b →
      ∃ finish, Linear start [(item, key)] finish ∧ rep b finish) :
    ∃ finish, Linear state pairs finish ∧ rep t finish := by
  induction rounds with
  | nil => exact ⟨state, .gap state [], initial⟩
  | push _ registered callback ih =>
    have hvw : ∀ {a b : Token}, (pure () : IO Unit) a = .ok () b → a = b := fun h =>
      Triple.of_ok h (by set_option experimental.vcgen true in vcgen; assumption)
    obtain rfl := hvw callback
    obtain ⟨_, earlier, represented⟩ := ih
    obtain ⟨_, step, later⟩ := positive _ _ _ _ _ represented registered
    exact ⟨_, earlier.append step, later⟩

/-- An ordered prefix of parent requests determines an ordered prefix of
receipts in any common registry continuation, including repeated calls. -/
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
  have old := earlier.recovered
  have new := later.recovered
  have within : (saved ++ (pairs ++ hidden)).map Prod.fst <+:
      Visit.requests limits rules grant work (xs ++ page.reports.toList) := by
    obtain ⟨suffix, eq⟩ := order
    rw [List.map_append, old.exactRequests, requests_append]
    exact ⟨suffix, by rw [← eq, List.append_assoc]⟩
  have keys : (saved ++ (pairs ++ hidden)).map Prod.fst <+: receipts.map Prod.fst →
      saved ++ (pairs ++ hidden) <+: receipts := by
    intro order
    apply receipt_prefix (current := Runtime.history current right) order
    · intro pair mem
      rw [← common]
      apply Runtime.history_keeps final left
      rcases List.mem_append.mp mem with prior | fresh
      · exact linear.retained.1 _ _ (old.retained _ (old.returned _ prior)).1
      · exact linear.retained.2 _ fresh
    · exact fun p mem => Runtime.history_keeps current right _ _ (new.retained _ (new.returned _ mem)).1
  refine ⟨⟨List.IsPrefix.length_le, fun enough => keys ?_⟩, within, fun enough => ?_⟩
  · apply shorter (within.trans (selected_prefix source))
    · rw [new.exactRequests]; exact selected_prefix new.prefixRows
    · simpa using enough
  · have rows := shorter source new.prefixRows enough
    refine ⟨rows, keys ?_⟩
    rw [new.exactRequests]
    exact within.trans (selected_prefix rows)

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
    (item : Item (Except String ByteArray)) (bytes : ByteArray) (t : Token) : Prop :=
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
      change ((work.attempt.invocation == work.attempt.invocation) &&
        (work.attempt.number == work.attempt.number)) = true
      simp
    have okBytes : (IO.ofExcept (Except.ok bytes : Except String ByteArray)) t = .ok bytes t := by
      apply Triple.ok_of
      set_option experimental.vcgen true in vcgen <;> simp_all
    simp only [Forwarded, attributedRegistry, producer, sameAttempt, ↓reduceIte, built]
    rw [EIO.bind_of_ok _ okBytes]
    rfl
  · change pairs.map Prod.fst = earlier.filterMap (submit grant) at same
    rw [← pinned] at lookup
    rw [← due_congr (fun r mem _ => lookup.agrees opened read bounds r mem)]
    obtain ⟨tail, eq⟩ := through
    have order := classified.exact
    rw [List.toList_toArray] at order
    have submitted : submit grant item = some (rekey grant item bytes) := by
      simp [submit, built, Except.toOption]
    rw [← eq, due_append, ← order, List.filterMap_append, List.filterMap_append,
      same, List.filterMap_cons, submitted]
    simp

/-- A selected visit reaches a failed registration or a failed checkpoint
submission. Its guards refer to the exact enrolled grant, confirmed work,
producer, poll and prior observations used by the deployed sweep. -/
public theorem failed_visit {ε : Type} {registrations : RegistrationSource}
    {store : Store} {resolve : String → Option (Endpoint ε)} {endpoint : Endpoint ε}
    {config : Config} {a b c d : Token} {cause : IO.Error}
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
  let cursor : Hydra.Protocol.EvaluationPages.Cursor ByteArray IetsJournal.TerminalOutcome :=
    ⟨work.attempt, work.source, before.next, before.terminal⟩
  obtain ⟨_, raw, _, valid, same⟩ := Remote.Poll.fresh (before := cursor) poll
  have identity : page.attempt = work.attempt ∧ page.source = work.source ∧ page.start = before.next := by
    rw [same]
    exact ⟨valid.sameAttempt, valid.sameSource, valid.sameStart⟩
  rcases stop with ⟨_, rejected, rfl⟩ | ⟨_, failed⟩ | ⟨v, submitted⟩
  · obtain ⟨pairs, pass⟩ := rejected.pass
    exact ⟨rejected.aborts parsed matched checked active route confirmed mode position poll read bounds,
      identity.1, identity.2.1, identity.2.2, t, false, pairs, none, pass, rfl⟩
  · obtain ⟨pairs, lost, pass⟩ := failed.pass
    exact ⟨failed.aborts parsed matched checked active route confirmed mode position poll read bounds,
      identity.1, identity.2.1, identity.2.2, t, false, pairs, lost, pass, rfl⟩
  · obtain ⟨_, after, entries, loop, rfl, error⟩ := submitted
    have registered : Registered registry limits rules grant work prior page.reports s v := ⟨_, _, loop⟩
    obtain ⟨pairs, pass⟩ := registered.pass
    exact ⟨Registered.aborts ⟨_, _, _, loop, rfl, error⟩ proceed parsed matched checked active route confirmed mode position poll read bounds,
      identity.1, identity.2.1, identity.2.2, v, true, pairs, none, pass, _, error⟩

/-- Apply the authority law one call at a time. A hidden receipt is
allowed only for the parent invocation which actually raised an error.
For a refusal the represented state stops at the last positive reply. -/
public theorem Pass.linear {rep : Token → Model → Prop}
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
public theorem Pass.readback {r z : Token} {reopened : SQLite.Journal}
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
    {base : Model} {calls : List (Nat × Item ByteArray)} {rep : Token → Model → Prop}
    {r z : Token} {reopened : SQLite.Journal}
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
        ∃ (writer : Writer) (a b : Token), writer.ensure request a = .ok (.registered key) b := by
  let request := rekey grant item bytes
  obtain ⟨ps, rounds, count, forwarded, order⟩ :=
    at_call through classified confirmed producer built opened pinned lookup read bounds
  obtain ⟨finish, linear, reached⟩ := linear_rounds rounds initial positive
  have retained := (stopped _ reached).keeps
  have coverage := (handle.recorded matched).covers
  have rows := shorter source later.recovered.prefixRows (by
    simpa [old.recovered.frontier, later.recovered.frontier] using coverage)
  have selected : (saved ++ ps).map Prod.fst ++ [request] <+: receipts.map Prod.fst := by
    rw [List.map_append, old.recovered.exactRequests, List.append_assoc, later.recovered.exactRequests]
    refine List.IsPrefix.trans ?_ (selected_prefix rows)
    rw [requests_append]
    obtain ⟨tail, split⟩ := order
    exact ⟨tail, by rw [← split, List.append_assoc]⟩
  obtain ⟨⟨i, key⟩, member, eq⟩ := List.mem_map.mp (selected.subset (List.mem_append_right _ (List.mem_singleton_self _)))
  change i = request at eq
  subst i
  have binding := (later.recovered.retained _ (later.recovered.returned _ member)).1
  have present := observed.keeps _ _ binding
  refine ⟨same ▸ handle.recorded matched, forwarded, rows, ps, key, rounds, count, ?_, fun upper => current.ensure_replay upper _ _ binding,
    ?_, ?_⟩
  · apply receipt_prefix (current := Runtime.history base calls) (by simpa using selected)
    · intro p mem
      rcases List.mem_append.mp mem with first | last
      · apply retained
        rcases List.mem_append.mp first with previous | new
        · exact linear.retained.1 _ _ (old.recovered.retained _ (old.recovered.returned _ previous)).1
        · exact linear.retained.2 _ new
      · cases List.mem_singleton.mp last
        exact present
    · exact fun p mem => observed.keeps _ _ (later.recovered.retained _ (later.recovered.returned _ mem)).1
  · intro m k cut known
    have other := cut.keeps _ _ known
    unfold recorded at present other
    cases other.symm.trans present
    rfl
  · obtain ⟨_, writer, _, _, _, _, _, a, b, _, _, _, _, _, _, reply, _⟩ := later.receipt member
    exact ⟨writer, a, b, reply⟩

end Hydra.Controller.NamedEvaluationMaterialization.Visit
