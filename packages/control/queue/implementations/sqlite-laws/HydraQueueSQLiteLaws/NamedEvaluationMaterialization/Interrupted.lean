module

public import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Visit
public import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Prior
public import HydraQueueLaws.Registry.ReportMaterialization.History
public import HydraEvaluation.IetsInventoryProfile.Binding
import all HydraQueueLaws.Registry.ReportMaterialization.Interrupted
import all HydraRegistryLaws.Protocol.ReportMaterialization
import HydraFoundationProof.WP
import all HydraQueue.ReportMaterialization.Core
import all HydraQueueSQLite.NamedEvaluationMaterialization
import all HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Visit
import all HydraQueueLaws.Registry.ReportMaterialization.Runtime

/-! An IO failure at the named registration boundary can precede the
underlying registry call. A later append through that row under the same
policy and prior names rules out local evidence failure. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Visit

open Hydra.WP Std.WP

open Hydra.Completion.ResourceReservation (Limit)
open Hydra.Completion.ResourceReservedSQLite (RecordedGrant)
open Hydra.Controller.RemoteEvaluationWork
open Hydra.Controller.ReportMaterialization
open Hydra.Evaluator

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Writer" => RealizationHandoff.Registry Journal.Attempt (List String) String ByteArray
local notation "Pending" => Item (Except String ByteArray)
local notation "Batch" => Journal.Page ByteArray (Iets.Report × String) IetsJournal.TerminalOutcome

section
set_option experimental.vcgen true

private theorem pure_apply {ε α : Type} (x : α) (s : Token) :
    (pure x : EIO ε α) s = .ok x s := by
  apply Triple.ok_of
  vcgen

private theorem throw_apply {ε α : Type} (e : ε) (s : Token) :
    (throw e : EIO ε α) s = .error e s := by
  apply Triple.error_of
  vcgen

private theorem throw_bind_ne_ok {ε α β : Type} {e : ε} {f : α → EIO ε β} {b : β} {s t : Token} :
    (throw e >>= f) s = .ok b t → False := by
  intro h
  apply Triple.of_ok h
  vcgen

private theorem bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β} {b : β} {s t : Token} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen
    grind
  · rintro ⟨a, u, hx, hf⟩
    rw [EIO.bind_of_ok _ hx, hf]

private theorem io_ofExcept_ok {ε α : Type} [ToString ε] (a : α) (s : Token) :
    IO.ofExcept (Except.ok (ε := ε) a) s = .ok a s := by
  apply Triple.ok_of
  vcgen <;> grind

private theorem io_ofExcept_error {ε α : Type} [ToString ε] (e : ε) (s : Token) :
    IO.ofExcept (Except.error e : Except ε α) s = .error (IO.userError (toString e)) s := by
  apply Triple.error_of
  vcgen <;> grind

end

variable {s t : Token} {registry : Writer} {limits : Array Limit} {rules : Array Rule}
    {work : Descriptor} {grant : RecordedGrant} {prior rows : SQLite.Rows} {n : Nat} {cause : IO.Error}

/-- The registration phase of a selected visit, after confirmation,
polling and the ordinal guard on restored rows. -/
public def Interrupted (registry : Writer) (limits : Array Limit) (rules : Array Rule)
    (grant : RecordedGrant) (work : Descriptor) (prior rows : SQLite.Rows)
    (s t : Token) (n : Nat) (cause : IO.Error) : Prop :=
  Core.registerRows (fun row : Iets.Report × String => (row.1.name, row.1.result)) observeJob
    (attributedRegistry registry (parent grant) work.attempt) work.attempt
    (prior.toList.foldl restore (initial grant work)) rows
    (fun c => selectedOutputs rules c.name c.job) (build limits rules grant) (fun _ _ => pure ()) s =
      .ok (.error (.registrationIO n cause)) t

private theorem Interrupted.classified (failed : Interrupted registry limits rules grant work prior rows s t n cause) :
    ∃ first, ∃ row : Journal.ReportAt (Iets.Report × String), ∃ later earlier, ∃ item : Pending, ∃ rest u,
      rows.toList = first ++ row :: later ∧ row.ordinal = n ∧ item.ordinal = n ∧
      Classified limits rules grant work prior (first ++ [row]).toArray
        (earlier ++ item :: rest) ∧
      Confirmed registry grant work.attempt s earlier u ∧
      ((∃ reason, item.evidence = .error reason ∧ cause = IO.userError reason ∧ u = t) ∨
        ∃ bytes, item.evidence = .ok bytes ∧ registry.ensure (rekey grant item bytes) u = .error cause t) := by
  unfold Interrupted at failed
  obtain ⟨pairs, item, rest, first, row, later, z, next, u, split, atRow, atItem, producer,
    previous, _, last, rounds, lost⟩ :=
    Runtime.registerRows_lost _ _ _ _ _ _ _ _ _ _ _ failed
  have fold : Classified limits rules grant work prior (first ++ [row]).toArray
      (pairs.map Prod.fst ++ item :: rest) := by
    refine ⟨next, ?_⟩
    simp only [List.foldlM_append, previous, List.foldlM_cons,
      List.foldlM_nil, Option.bind_eq_bind, Option.bind_some, last]
    rfl
  refine ⟨first, row, later, _, item, rest, u, split, atRow, atItem, fold, positive rounds, ?_⟩
  have eq : (work.attempt == work.attempt) = true := by
    change ((work.attempt.invocation == work.attempt.invocation) &&
      (work.attempt.number == work.attempt.number)) = true
    simp
  simp only [attributedRegistry, producer, eq, ↓reduceIte] at lost
  cases h : item.evidence with
  | error reason =>
    rw [h] at lost
    erw [EIO.bind_of_error _ (io_ofExcept_error reason u)] at lost
    cases lost
    exact Or.inl ⟨reason, rfl, rfl, rfl⟩
  | ok bytes =>
    rw [h] at lost
    erw [EIO.bind_of_ok _ (io_ofExcept_ok bytes u)] at lost
    exact Or.inr ⟨bytes, rfl, lost⟩

/-- The confirmed parent calls form the ordered prefix before the interrupted
selection. Local evidence rejection leaves the token unchanged. Otherwise
the underlying registry threw while ensuring the exact parent intent. -/
public theorem Interrupted.requests (failed : Interrupted registry limits rules grant work prior rows s t n cause) :
    ∃ first, ∃ row : Journal.ReportAt (Iets.Report × String), ∃ later earlier, ∃ item : Pending, ∃ rest u,
      rows.toList = first ++ row :: later ∧ row.ordinal = n ∧ item.ordinal = n ∧
      due limits rules grant work (prior.toList.map (·.report.1.name)) (first ++ [row]) =
        earlier ++ item :: rest ∧
      Confirmed registry grant work.attempt s earlier u ∧
      ((∃ reason, item.evidence = .error reason ∧ cause = IO.userError reason ∧ u = t) ∨
        ∃ bytes, item.evidence = .ok bytes ∧ registry.ensure (rekey grant item bytes) u = .error cause t) := by
  obtain ⟨first, row, later, earlier, item, rest, u, split, atRow, atItem, fold, calls, stop⟩ :=
    failed.classified
  have order := fold.exact
  rw [List.toList_toArray] at order
  exact ⟨first, row, later, earlier, item, rest, u, split, atRow, atItem, order.symm, calls, stop⟩

private theorem confirmed_at {items earlier : List Pending} {item : Pending}
    (done : Confirmed registry grant work.attempt s items t)
    (selected : earlier ++ [item] <+: items) :
    ∃ u v bytes key, Confirmed registry grant work.attempt s earlier u ∧
      item.evidence = .ok bytes ∧ registry.ensure (rekey grant item bytes) u = .ok (.registered key) v := by
  induction done with
  | nil => simp at selected
  | push prior _ built receipt ih =>
    obtain ⟨tail, eq⟩ := selected
    cases tail using List.reverseRecOn with
    | nil =>
      rw [List.append_nil] at eq
      obtain ⟨rfl, same⟩ := List.append_inj' eq rfl
      cases same
      exact ⟨_, _, _, _, prior, built, receipt⟩
    | append_singleton rest final =>
      rw [← List.append_assoc] at eq
      exact ih ⟨rest, List.append_inj_left' eq rfl⟩

/-- A successful append through the failed row rules out local evidence
rejection. Both passes confirmed the same selection prefix. The underlying
call which threw and the one which returned use identical parent evidence.
No seal or agreement beyond this row is needed. The error does not tell
whether the first call committed or what key it might have allocated. -/
public theorem Interrupted.retry {journal : SQLite.Journal} {other : Writer} {x y : Token}
    {pos : SQLite.Position} {page : Batch}
    (failed : Interrupted registry limits rules grant work prior rows s t n cause)
    (done : Appended journal other limits rules grant work pos page x y)
    (through : ∀ first row later, rows.toList = first ++ row :: later → row.ordinal = n →
      first ++ [row] <+: page.reports.toList)
    (agree : ∀ seen u, journal.prior grant page.reports x = .ok seen u →
      (∀ row ∈ seen, row.ordinal < pos.next) →
      ∀ first row later, rows.toList = first ++ row :: later → row.ordinal = n →
      ∀ r ∈ first ++ [row], demand limits rules grant work [] r ≠ [] →
        (r.report.1.name ∈ seen.toList.map (·.report.1.name) ↔
          r.report.1.name ∈ prior.toList.map (·.report.1.name))) :
    ∃ earlier, ∃ item : Pending, ∃ bytes key u v w z seen,
      earlier ++ [item] <+: due limits rules grant work (prior.toList.map (·.report.1.name)) rows.toList ∧
      item.ordinal = n ∧ item.evidence = .ok bytes ∧
      Confirmed registry grant work.attempt s earlier u ∧
      registry.ensure (rekey grant item bytes) u = .error cause t ∧
      journal.prior grant page.reports x = .ok seen v ∧
      Confirmed other grant work.attempt v earlier w ∧
      other.ensure (rekey grant item bytes) w = .ok (.registered key) z := by
  obtain ⟨first, row, later, earlier, item, rest, u, split, index, atItem, order, confirmed, failure⟩ :=
    failed.requests
  obtain ⟨seen, v, _, _, observed, bounds, classified, replay, _⟩ := done
  have same := due_congr (agree seen v observed bounds first row later split index)
  obtain ⟨tail, eq⟩ := through first row later split index
  rw [classified.exact, ← eq, due_append, same, order] at replay
  obtain ⟨w, z, bytes, key, before, built, receipt⟩ := confirmed_at replay
    (earlier := earlier) (item := item) (by simp)
  rcases failure with ⟨_, rejected, _⟩ | ⟨_, ok, lost⟩
  · rw [built] at rejected
    contradiction
  · cases built.symm.trans ok
    refine ⟨earlier, item, bytes, key, u, v, w, z, seen, ?_, atItem, built, confirmed, lost, observed, before, receipt⟩
    rw [split, show first ++ row :: later = (first ++ [row]) ++ later by simp, due_append, order]
    simp

local notation "Model" => Hydra.Realization.Registration.State Journal.Attempt (List String) String ByteArray
local notation "Row" => Journal.ReportAt (Iets.Report × String)

private theorem represented {view : Token → Model → Prop} {initial : Model} {items : List Pending}
    (calls : Confirmed registry grant work.attempt s items t)
    (start : view s initial) (sound : Runtime.Reflects view registry (fun _ _ => pure ())) :
    ∃ final, view t final ∧ Runtime.Keeps initial final := by
  induction calls with
  | nil => exact ⟨initial, start, fun _ _ known => known⟩
  | push _ _ _ receipt ih =>
    obtain ⟨before, here, prior⟩ := ih
    obtain ⟨after, done, kept, _⟩ := sound _ _ _ before _ _ here receipt (pure_apply _ _)
    exact ⟨after, done, fun i k h => kept i k (prior i k h)⟩

/-- Replay a registration interrupted after a hidden positive transition.
Both prior queries answer against the same replayed rows. The registry
history links the lost call to the return of the retry's prior query.
That premise is additional evidence, never inferred from an IO exception.
The retry may read a different suffix after the interrupted row. -/
public theorem Interrupted.recovered {sqlite ledger : System.FilePath}
    {old journal : SQLite.Journal} {other : Writer} {a x y : Token}
    {pos : SQLite.Position} {page : Batch} {prefixRows : List Row}
    {view nextView : Token → Model → Prop} {initial : Model} {known : Hydra.Completion.Key}
    (history : Replay sqlite ledger other limits rules grant work prefixRows pos)
    (opened : Opened sqlite ledger old)
    (lookup : Lookup sqlite ledger old.scope grant prefixRows pos.next rows a)
    (read : old.prior grant rows a = .ok prior s)
    (bounds : ∀ row ∈ prior, row.ordinal < pos.next)
    (failed : Interrupted registry limits rules grant work prior rows s t n cause)
    (reopened : Opened sqlite ledger journal)
    (again : Lookup sqlite ledger journal.scope grant prefixRows pos.next page.reports x)
    (done : Appended journal other limits rules grant work pos page x y)
    (through : ∀ first row later, rows.toList = first ++ row :: later → row.ordinal = n →
      first ++ [row] <+: page.reports.toList)
    (start : view s initial)
    (sound : Runtime.Reflects view registry (fun _ _ => pure ()))
    (resumed : Runtime.Reflects nextView other (fun _ _ => pure ()))
    (commit : ∀ earlier (item : Pending) bytes u seen v before,
      earlier ++ [item] <+: due limits rules grant work (prior.toList.map (·.report.1.name)) rows.toList →
      item.ordinal = n → item.evidence = .ok bytes →
      Confirmed registry grant work.attempt s earlier u → view u before →
      registry.ensure (rekey grant item bytes) u = .error cause t →
      journal.prior grant page.reports x = .ok seen v →
      ∃ calls upper next later,
        (Runtime.history before calls).ensure upper (rekey grant item bytes) = (.registered known, next) ∧
        nextView v (Runtime.history next later)) :
    Replay sqlite ledger other limits rules grant work (prefixRows ++ page.reports.toList)
      ⟨pos.next + page.reports.size, page.terminal⟩ ∧
    ∃ earlier, ∃ item : Pending, ∃ bytes u v w z,
      earlier ++ [item] <+: due limits rules grant work (prior.toList.map (·.report.1.name)) rows.toList ∧
      item.ordinal = n ∧ item.evidence = .ok bytes ∧
      Confirmed registry grant work.attempt s earlier u ∧
      registry.ensure (rekey grant item bytes) u = .error cause t ∧
      Confirmed other grant work.attempt v earlier w ∧
      other.ensure (rekey grant item bytes) w = .ok (.registered known) z := by
  refine ⟨.append history reopened again done, ?_⟩
  have agree : ∀ seen u, journal.prior grant page.reports x = .ok seen u →
      (∀ row ∈ seen, row.ordinal < pos.next) →
      ∀ first row later, rows.toList = first ++ row :: later → row.ordinal = n →
      ∀ r ∈ first ++ [row], demand limits rules grant work [] r ≠ [] →
        (r.report.1.name ∈ seen.toList.map (·.report.1.name) ↔
          r.report.1.name ∈ prior.toList.map (·.report.1.name)) := by
    intro seen u readAgain bound first row later split number r mem _
    have asked := (through first row later split number).subset mem
    have original : r ∈ rows.toList := by
      rw [split]
      exact (show first ++ [row] <+: first ++ row :: later from ⟨later, by simp⟩).subset mem
    exact (again.agrees reopened readAgain bound r asked).trans (lookup.agrees opened read bounds r original).symm
  obtain ⟨earlier, item, bytes, key, u, v, w, z, seen, dueNow, number, built, previous, lost, priorRead,
    repeated, success⟩ := failed.retry done through agree
  obtain ⟨before, valid, _⟩ := represented previous start sound
  obtain ⟨calls, upper, next, later, hidden, linked⟩ :=
    commit earlier item bytes u seen v before dueNow number built previous valid lost priorRead
  have saved := (Runtime.hidden_receipt calls hidden later).2
  obtain ⟨state, present, kept⟩ := represented repeated linked resumed
  obtain ⟨final, _, more, found⟩ := resumed w z z state _ _ present success (pure_apply _ _)
  have same := more _ _ (kept _ _ saved)
  unfold Hydra.Protocol.ReportMaterialization.recorded at same found
  cases same.symm.trans found
  exact ⟨earlier, item, bytes, u, v, w, z, dueNow, number, built, previous, lost, repeated, success⟩

private theorem restored_at {pos : SQLite.Position}
    {step : Journal.ReportAt (Iets.Report × String) →
      Ingestion.ReportTable GrantCall ByteArray String Iets.Job Iets.Diagnostic IetsJournal.TerminalOutcome →
      IO (ForInStep (Ingestion.ReportTable GrantCall ByteArray String Iets.Job Iets.Diagnostic IetsJournal.TerminalOutcome))}
    (hstep : ∀ row table, row.ordinal < pos.next → step row table s = .ok (.yield (restore table row)) s)
    (bounds : ∀ row ∈ prior, row.ordinal < pos.next) :
    forIn prior (initial grant work) step s =
      .ok (prior.toList.foldl restore (initial grant work)) s := by
  rw [← Array.forIn_toList]
  simp only [← Array.mem_toList_iff] at bounds
  generalize prior.toList = xs at *
  generalize initial grant work = table
  induction xs generalizing table with
  | nil => rw [List.forIn_nil]; exact pure_apply _ _
  | cons row xs ih =>
    obtain ⟨lt, rest⟩ := List.forall_mem_cons.mp bounds
    rw [List.forIn_cons, EIO.bind_of_ok _ (hstep row table lt)]
    exact ih rest _

/-- The registration loop returned normally, including evidence construction,
before the consumer submitted this page to the checkpoint journal. -/
public def Registered (registry : Writer) (limits : Array Limit) (rules : Array Rule)
    (grant : RecordedGrant) (work : Descriptor) (prior rows : SQLite.Rows) (s t : Token) : Prop :=
  ∃ after pairs,
    Core.registerRows (fun row : Iets.Report × String => (row.1.name, row.1.result)) observeJob
      (attributedRegistry registry (parent grant) work.attempt) work.attempt
      (prior.toList.foldl restore (initial grant work)) rows
      (fun c => selectedOutputs rules c.name c.job) (build limits rules grant) (fun _ _ => pure ()) s =
        .ok (.ok (after, pairs)) t

local notation "ParentPair" => Item ByteArray × Hydra.Completion.Key

/-- Restore the producer on the citation while preserving the ordinal,
evidence and key that the parent registry acknowledged. -/
@[expose] public def producerPair (producer : Journal.Attempt) (pair : ParentPair) :
    Pending × Hydra.Completion.Key :=
  (⟨{pair.1.origin with attempt := producer}, pair.1.ordinal, .ok pair.1.evidence⟩, pair.2)

/-- A checkpoint receipt omits the parent because the inventory is
restricted to that parent. Its evidence is the exact encoded citation. -/
@[expose] public def encodeReceipt (pair : ParentPair) : SQLite.Receipt :=
  ⟨pair.1.origin.name, pair.1.origin.selection, pair.1.ordinal, Hydra.Sql.encodeBlob pair.1.evidence,
    pair.2.request, pair.2.generation⟩

private theorem attributed_rounds {pairs : List (Pending × Hydra.Completion.Key)}
    (rounds : Runtime.Rounds (attributedRegistry registry (parent grant) work.attempt)
      (fun _ _ => pure ()) s pairs t) :
    ∃ parents, Runtime.Rounds registry (fun _ _ => pure ()) s parents t ∧
      (∀ p ∈ parents, p.1.origin.attempt = parent grant) ∧
      pairs = parents.map (producerPair work.attempt) := by
  induction rounds with
  | nil => exact ⟨[], .nil, by simp, rfl⟩
  | @push ps u v w item key _ registered returned ih =>
    rw [pure_apply] at returned
    cases returned
    simp only [attributedRegistry] at registered
    split at registered
    · rename_i belongs
      obtain ⟨bytes, start, output, receipt⟩ := bind_ok.mp registered
      obtain ⟨built, rfl⟩ := ofExcept_ok output
      obtain ⟨parents, prior, attributed, same⟩ := ih
      refine ⟨_, .push prior receipt (pure_apply _ _), ?_, ?_⟩
      · intro p h
        rcases List.mem_append.mp h with old | fresh
        · exact attributed p old
        · obtain rfl := List.mem_singleton.mp fresh
          rfl
      · rw [same, List.map_append, List.map_singleton]
        have source := attempt_eq belongs
        cases item with
        | mk origin ordinal evidence =>
          cases origin
          simp_all only [producerPair]
    · exact False.elim (throw_bind_ne_ok registered)

private theorem mapped_receipts {sqlite : System.FilePath} {registrations : RegistrationSource}
    {pairs : Array (Pending × Hydra.Completion.Key)} {parents : List (ParentPair)}
    (same : pairs.toList = parents.map (producerPair work.attempt)) :
    (coverage registrations sqlite grant pairs).fresh = .ok (parents.map encodeReceipt).toArray := by
  let encode := fun (pair : Pending × Hydra.Completion.Key) => do
    let bytes ← pair.1.evidence
    pure (receipt (rekey grant pair.1 bytes) pair.2)
  have exactList (ps : List (ParentPair)) :
      (ps.map (producerPair work.attempt)).mapM encode = .ok (ps.map encodeReceipt) := by
    induction ps with
    | nil => rfl
    | cons p rest ih =>
      rw [List.map_cons, List.mapM_cons, ih]
      rfl
  change pairs.mapM encode = _
  rw [Array.mapM_eq_mapM_toList, same, exactList]
  rfl

/-- The actual observation used for a grant's parent inventory. -/
public def Inventory (sqlite : System.FilePath) (registrations : RegistrationSource)
    (grant : RecordedGrant) (observed : Array SQLite.Receipt) (s t : Token) : Prop :=
  registrations.inventory sqlite grant s = .ok observed t

/-- Preserve the keys from the registration loop through submission even
if the journal subsequently raises an error. No registry model is needed. -/
public theorem SubmittedAs.encoded {sqlite : System.FilePath} {registrations : RegistrationSource}
    {journal : SQLite.Journal} {pos : SQLite.Position} {page : Batch}
    {result : EST.Out IO.Error IO.RealWorld Unit}
    {evidence : SQLite.Coverage}
    (done : SubmittedAs sqlite registrations journal registry limits rules grant work prior pos page s t result evidence) :
    ∃ parents,
      Runtime.Rounds registry (fun _ _ => pure ()) s parents t ∧
      (∀ p ∈ parents, p.1.origin.attempt = parent grant) ∧
      (parents.map (producerPair work.attempt)).map Prod.fst =
        due limits rules grant work (prior.toList.map (·.report.1.name)) page.reports.toList ∧
      journal.append grant pos page.reports page.terminal evidence t = result ∧
      evidence.fresh = .ok (parents.map encodeReceipt).toArray ∧
      ∀ observed u v, evidence.observe u = .ok observed v →
        Inventory sqlite registrations grant observed u v := by
  obtain ⟨after, pairs, loop, rfl, wrote⟩ := done
  obtain ⟨fold, rounds⟩ := Runtime.registerRows_returns _ _ _ _ _ _ _ _ _ _ _ loop
  have classified : Classified limits rules grant work prior page.reports (pairs.toList.map Prod.fst) :=
    ⟨after, fold⟩
  obtain ⟨parents, calls, source, same⟩ := attributed_rounds rounds
  exact ⟨_, calls, source, by rw [← same, classified.exact], wrote,
    mapped_receipts same, fun _ _ _ h => h⟩

/-- Project the positively confirmed calls to the parent request and the
actual key returned at each occurrence. -/
private theorem Confirmed.parentRounds {items : List Pending}
    (done : Confirmed registry grant work.attempt s items t) :
    ∃ pairs, Runtime.Rounds registry (fun _ _ => pure ()) s pairs t ∧
      pairs.length = items.length ∧
      pairs.map Prod.fst = items.filterMap (fun i =>
        i.evidence.toOption.map (rekey grant i)) := by
  induction done with
  | nil => exact ⟨[], .nil, rfl, rfl⟩
  | @push earlier u v item bytes key _ _ built receipt ih =>
    obtain ⟨pairs, calls, count, same⟩ := ih
    exact ⟨_, .push calls receipt (pure_apply _ _), by simp [count], by simp [same, built, Except.toOption]⟩

/-- Registration receipts are available before any checkpoint response.
Each selected occurrence contributes one parent intent and key. This uses
the prior answers actually supplied to the loop. -/
public theorem Registered.receipts
    (done : Registered registry limits rules grant work prior rows s t) :
    let items := due limits rules grant work (prior.toList.map (·.report.1.name)) rows.toList
    ∃ pairs, Runtime.Rounds registry (fun _ _ => pure ()) s pairs t ∧
      pairs.length = items.length ∧
      pairs.map Prod.fst = items.filterMap (fun i =>
        i.evidence.toOption.map (rekey grant i)) := by
  obtain ⟨after, pairs, loop⟩ := done
  obtain ⟨fold, rounds⟩ := Runtime.registerRows_returns _ _ _ _ _ _ _ _ _ _ _ loop
  have classified : Classified limits rules grant work prior rows (pairs.toList.map Prod.fst) :=
    ⟨after, fold⟩
  dsimp only
  rw [← classified.exact]
  exact (positive rounds).parentRounds

/-- After a failed checkpoint append, a retry from the same frontier can
extend the page. Its returned parent intents and keys start with all the
original receipts in order, including repeats. Both prior reads must answer
against the same prefix. The caller establishes that the registry retained
its bindings through the append error and the next prior read. -/
public theorem Registered.retry {sqlite ledger : System.FilePath}
    {old journal : SQLite.Journal} {other : Writer} {a b x y : Token}
    {pos : SQLite.Position} {page retry : Batch} {prefixRows : List Row}
    {view nextView : Token → Model → Prop} {initial : Model}
    (history : Replay sqlite ledger other limits rules grant work prefixRows pos)
    (opened : Opened sqlite ledger old)
    (lookup : Lookup sqlite ledger old.scope grant prefixRows pos.next page.reports a)
    (read : old.prior grant page.reports a = .ok prior s)
    (bounds : ∀ row ∈ prior, row.ordinal < pos.next)
    (done : Registered registry limits rules grant work prior page.reports s t)
    (failed : AppendResult old grant pos page.reports page.terminal t (.error cause b))
    (reopened : Opened sqlite ledger journal)
    (again : Lookup sqlite ledger journal.scope grant prefixRows pos.next retry.reports x)
    (appended : Appended journal other limits rules grant work pos retry x y)
    (through : page.reports.toList <+: retry.reports.toList)
    (start : view s initial)
    (sound : Runtime.Reflects view registry (fun _ _ => pure ()))
    (resumed : Runtime.Reflects nextView other (fun _ _ => pure ()))
    (keep : ∀ final seen v, view t final →
      AppendResult old grant pos page.reports page.terminal t (.error cause b) →
      journal.prior grant retry.reports x = .ok seen v →
      ∃ next, nextView v next ∧ Runtime.Keeps final next) :
    Replay sqlite ledger other limits rules grant work (prefixRows ++ retry.reports.toList)
      ⟨pos.next + retry.reports.size, retry.terminal⟩ ∧
    ∃ pairs seen v w more,
      Runtime.Rounds registry (fun _ _ => pure ()) s pairs t ∧
      pairs.length = (due limits rules grant work (prefixRows.map (·.report.1.name)) page.reports.toList).length ∧
      pairs.map Prod.fst =
        (due limits rules grant work (prefixRows.map (·.report.1.name)) page.reports.toList).filterMap
          (fun i => i.evidence.toOption.map (rekey grant i)) ∧
      journal.prior grant retry.reports x = .ok seen v ∧
      Runtime.Rounds other (fun _ _ => pure ()) v (pairs ++ more) w ∧
      AppendResult journal grant pos retry.reports retry.terminal w (.ok () y) := by
  obtain ⟨pairs, oldCalls, count, exactOld⟩ := done.receipts
  rw [due_congr (fun row asked _ => lookup.agrees opened read bounds row asked)] at count exactOld
  obtain ⟨seen, v, w, newRead, confirmed, write⟩ := appended.replayed reopened again
  obtain ⟨all, newCalls, _, exactNew⟩ := confirmed.parentRounds
  obtain ⟨tail, longer⟩ := through
  rw [← longer, due_append, List.filterMap_append, ← exactOld] at exactNew
  obtain ⟨first, more, split, eq, _⟩ := List.map_eq_append_iff.mp exactNew
  obtain ⟨before, atEnd, _, known⟩ := oldCalls.retained start sound
  obtain ⟨next, nextStart, kept⟩ := keep before seen v atEnd failed newRead
  obtain ⟨last, _, retained, recorded⟩ := newCalls.retained nextStart resumed
  have same := Runtime.same_pairs last first pairs eq
    (fun p h => recorded p (split ▸ List.mem_append_left more h))
    (fun p h => retained _ _ (kept _ _ (known p h)))
  rw [split, same] at newCalls
  exact ⟨.append history reopened again appended, pairs, seen, v, w, more, oldCalls, count, exactOld,
    newRead, newCalls, write⟩

/-- Failure of the actual private action launched by the report sweep. -/
public def Failed {ε : Type} (sqlite : System.FilePath) (registrations : RegistrationSource)
    (store : Hydra.Completion.ResourceReservation.Store) (resolve : String → Option (Endpoint ε))
    (journal : SQLite.Journal) (registry : Writer) (limits : Array Limit) (config : Config)
    (grant : RecordedGrant) (s t : Token) (cause : IO.Error) : Prop :=
  advance sqlite registrations store resolve journal registry limits config grant s = .error cause t

/-- A returned page error other than a registration IO failure. -/
public def Rejected (registry : Writer) (limits : Array Limit) (rules : Array Rule)
    (grant : RecordedGrant) (work : Descriptor) (prior rows : SQLite.Rows)
    (s t : Token) (reason : Error) : Prop :=
  Core.registerRows (fun row : Iets.Report × String => (row.1.name, row.1.result)) observeJob
    (attributedRegistry registry (parent grant) work.attempt) work.attempt
    (prior.toList.foldl restore (initial grant work)) rows
    (fun c => selectedOutputs rules c.name c.job) (build limits rules grant) (fun _ _ => pure ()) s =
      .ok (.error reason) t ∧
  ∀ n cause, reason ≠ .registrationIO n cause

/-- A row rejected by the classifier starts no new registration. A refusal
instead identifies a parent request with successfully constructed evidence.
The tail counts only the selections left in the current row. -/
public def Rejection (registry : Writer) (grant : RecordedGrant) (rows : SQLite.Rows)
    (first : List Row) (rest : List Pending) (u t : Token) (reason : Error) : Prop :=
  (∃ row later, rows.toList = first ++ row :: later ∧ rest = [] ∧ u = t ∧
    (reason = .conflictingReport row.ordinal row.report.1.name ∨ reason = .closed row.ordinal)) ∨
  ∃ item tail bytes, rest = item :: tail ∧ item.evidence = .ok bytes ∧
    ((reason = .registrationConflict item.ordinal ∧
      registry.ensure (rekey grant item bytes) u = .ok .conflict t) ∨
     (reason = .registrationExhausted item.ordinal ∧
      registry.ensure (rekey grant item bytes) u = .ok .exhausted t))

variable {reason : Error}

/-- The first rejected row or request follows exactly these confirmed
parent calls. No assumption on classification of any later row is needed. -/
public theorem Rejected.requests (failed : Rejected registry limits rules grant work prior rows s t reason) :
    ∃ first earlier rest u, first <+: rows.toList ∧
      Classified limits rules grant work prior first.toArray (earlier ++ rest) ∧
      Confirmed registry grant work.attempt s earlier u ∧
      Rejection registry grant rows first rest u t reason := by
  obtain ⟨failed, other⟩ := failed
  obtain ⟨pairs, first, row, later, z, split, previous, stop⟩ :=
    Runtime.registerRows_stopped _ _ _ _ _ _ _ _ _ (.ok reason) failed
  rcases stop with ⟨_, eq, bad, order, rounds⟩ |
      ⟨item, rest, next, u, _, producer, _, last, rounds, reply⟩
  · cases eq
    refine ⟨first, _, [], t, ⟨_, split.symm⟩, ⟨z.1, ?_⟩, positive rounds,
      .inl ⟨row, later, split, rfl, rfl, ?_⟩⟩
    · rw [List.toList_toArray, List.append_nil, ← order]
      exact previous
    · unfold Core.selectRow at bad
      dsimp only at bad
      repeat' split at bad
      all_goals cases bad
      all_goals first | exact Or.inl rfl | exact Or.inr rfl
  · refine ⟨first ++ [row], _, item :: rest, u, ⟨later, by simp [split]⟩, ⟨next, ?_⟩,
      positive rounds, .inr ?_⟩
    · simp only [List.foldlM_append, previous, List.foldlM_cons,
        List.foldlM_nil, Option.bind_eq_bind, Option.bind_some, last]
      rfl
    have eq : (work.attempt == work.attempt) = true := by
      change ((work.attempt.invocation == work.attempt.invocation) &&
        (work.attempt.number == work.attempt.number)) = true
      simp
    cases reply with
    | unanswered => exact False.elim (other _ _ rfl)
    | conflict answer | exhausted answer =>
      simp only [attributedRegistry, producer, eq, ↓reduceIte] at answer
      cases h : item.evidence with
      | error =>
        rw [h] at answer
        erw [EIO.bind_of_error _ (io_ofExcept_error _ _)] at answer
        cases answer
      | ok bytes =>
        rw [h] at answer
        erw [EIO.bind_of_ok _ (io_ofExcept_ok _ _)] at answer
        refine ⟨item, rest, bytes, rfl, h, ?_⟩
        first | exact .inl ⟨rfl, answer⟩ | exact .inr ⟨rfl, answer⟩

/-- The named visit loses the distinction between exhaustion and conflict
when it converts a registration refusal to a caller-visible diagnostic. -/
@[expose] public def diagnostic : Error → IO.Error
  | .registrationIO _ cause => cause
  | .conflictingReport ordinal name =>
    IO.userError s!"conflicting evaluator binding at ordinal {ordinal} for {Lean.toJson name}"
  | _ => IO.userError "could not materialize the next exact evaluator report page"

private theorem failedAtRegistration {ε : Type} {sqlite : System.FilePath} {registrations : RegistrationSource}
    {store : Hydra.Completion.ResourceReservation.Store} {resolve : String → Option (Endpoint ε)}
    {endpoint : Endpoint ε} {journal : SQLite.Journal} {config : Config}
    {pos : SQLite.Position} {page : Batch} {a b c d e : Token}
    (proceed : (page.reports.isEmpty && page.terminal.isNone) = false)
    (stop : (∃ reason, Rejected registry limits rules grant work prior page.reports s t reason ∧
        cause = diagnostic reason) ∨
      (∃ n, Interrupted registry limits rules grant work prior page.reports s t n cause) ∨
      ∃ v, Submitted sqlite registrations journal registry limits rules grant work prior pos page s v (.error cause t))
    (parsed : NamedCapacity.interpret grant.call.request.descriptor = .ok work)
    (matched : rules = config.selections.filter (fun rule =>
      rule.authority == work.authority && rule.profile == work.profile))
    (checked : Checked sqlite registrations grant rules a b)
    (active : rules.isEmpty = false)
    (route : resolve work.authority = some endpoint)
    (confirmed : NamedCapacity.confirm store endpoint grant.call b = .ok (.ok (work, grant.assignment)) c)
    (mode : IetsInventoryProfile.ofBinding work.profileBinding = .ok none)
    (frontier : journal.position grant c = .ok pos d)
    (polled : Remote.pollFresh (admittedReader journal grant work pos endpoint.reader) work.attempt work.source
      pos.next pos.terminal (config.reportPage.getD 32) d = .ok (.ok page) e)
    (read : journal.prior grant page.reports e = .ok prior s)
    (bounds : ∀ row ∈ prior, row.ordinal < pos.next) :
    Failed sqlite registrations store resolve journal registry limits config grant a t cause := by
  unfold Failed advance advanceUsing
  have ok : IO.ofExcept (NamedCapacity.interpret grant.call.request.descriptor) a = .ok work a := by
    rw [parsed, io_ofExcept_ok]
  unfold Checked at checked
  rw [EIO.bind_of_ok _ ok]
  simp only [rulesFor, ← matched]
  rw [EIO.bind_of_ok _ checked]
  simp only [active, Bool.false_eq_true, ↓reduceIte, route]
  rw [EIO.bind_of_ok _ confirmed]
  simp only [beq_self_eq_true, ↓reduceIte]
  have ordinary : IO.ofExcept (IetsInventoryProfile.ofBinding work.profileBinding) c = .ok none c := by
    rw [mode, io_ofExcept_ok]
  rw [EIO.bind_of_ok _ ordinary]
  simp only [Option.isNone_none, ↓reduceIte]
  rw [EIO.bind_of_ok _ frontier, EIO.bind_of_ok _ polled]
  dsimp only
  rw [EIO.bind_of_ok _ (pure_apply page e)]
  simp only [proceed, Bool.false_eq_true, ↓reduceIte]
  rw [EIO.bind_of_ok _ read]
  erw [EIO.bind_of_ok _ (restored_at (grant := grant) (work := work) (s := s)
    (step := fun row __s =>
      if row.ordinal < pos.next then pure (ForInStep.yield (__s.offer row.report.1.name row.report.1.result).2)
      else do
        throw (IO.userError "another consumer advanced the report cursor")
        pure (ForInStep.yield (__s.offer row.report.1.name row.report.1.result).2))
    (fun row table lt => by simp only [lt, ↓reduceIte]; exact pure_apply _ _) bounds)]
  rcases stop with ⟨reason, ⟨failed, _⟩, rfl⟩ | ⟨_, failed⟩ | ⟨v, _, after, pairs, completed, rfl, lost⟩
  · erw [EIO.bind_of_ok _ failed]
    cases reason <;> (dsimp only; exact throw_apply _ _)
  · unfold Interrupted at failed
    erw [EIO.bind_of_ok _ failed]
    exact throw_apply _ _
  · erw [EIO.bind_of_ok _ completed]
    dsimp only
    exact EIO.bind_of_error _ lost

/-- After the selected visit's guards pass, an interruption exits the visit
with the registration error and its final IO state. It does not authorize
an append. Another consumer may independently have advanced the frontier. -/
public theorem Interrupted.aborts {ε : Type} {sqlite : System.FilePath} {registrations : RegistrationSource}
    {store : Hydra.Completion.ResourceReservation.Store} {resolve : String → Option (Endpoint ε)}
    {endpoint : Endpoint ε} {journal : SQLite.Journal} {config : Config}
    {pos : SQLite.Position} {page : Batch} {a b c d e : Token}
    (failed : Interrupted registry limits rules grant work prior page.reports s t n cause)
    (parsed : NamedCapacity.interpret grant.call.request.descriptor = .ok work)
    (matched : rules = config.selections.filter (fun rule =>
      rule.authority == work.authority && rule.profile == work.profile))
    (checked : Checked sqlite registrations grant rules a b)
    (active : rules.isEmpty = false)
    (route : resolve work.authority = some endpoint)
    (confirmed : NamedCapacity.confirm store endpoint grant.call b = .ok (.ok (work, grant.assignment)) c)
    (mode : IetsInventoryProfile.ofBinding work.profileBinding = .ok none)
    (frontier : journal.position grant c = .ok pos d)
    (polled : Remote.pollFresh (admittedReader journal grant work pos endpoint.reader) work.attempt work.source
      pos.next pos.terminal (config.reportPage.getD 32) d = .ok (.ok page) e)
    (read : journal.prior grant page.reports e = .ok prior s)
    (bounds : ∀ row ∈ prior, row.ordinal < pos.next) :
    Failed sqlite registrations store resolve journal registry limits config grant a t cause := by
  obtain ⟨first, row, later, _, _, _, _, split, _⟩ := failed.requests
  have fresh : page.reports.isEmpty = false := by
    rw [← Array.isEmpty_toList, split]
    simp
  exact failedAtRegistration (by simp [fresh]) (.inr (.inl ⟨n, failed⟩)) parsed matched checked active
    route confirmed mode frontier polled read bounds

/-- The rejected visit exits before submitting any checkpoint write. -/
public theorem Rejected.aborts {ε : Type} {sqlite : System.FilePath} {registrations : RegistrationSource}
    {store : Hydra.Completion.ResourceReservation.Store} {resolve : String → Option (Endpoint ε)}
    {endpoint : Endpoint ε} {journal : SQLite.Journal} {config : Config}
    {pos : SQLite.Position} {page : Batch} {a b c d e : Token}
    (failed : Rejected registry limits rules grant work prior page.reports s t reason)
    (parsed : NamedCapacity.interpret grant.call.request.descriptor = .ok work)
    (matched : rules = config.selections.filter (fun rule =>
      rule.authority == work.authority && rule.profile == work.profile))
    (checked : Checked sqlite registrations grant rules a b)
    (active : rules.isEmpty = false)
    (route : resolve work.authority = some endpoint)
    (confirmed : NamedCapacity.confirm store endpoint grant.call b = .ok (.ok (work, grant.assignment)) c)
    (mode : IetsInventoryProfile.ofBinding work.profileBinding = .ok none)
    (frontier : journal.position grant c = .ok pos d)
    (polled : Remote.pollFresh (admittedReader journal grant work pos endpoint.reader) work.attempt work.source
      pos.next pos.terminal (config.reportPage.getD 32) d = .ok (.ok page) e)
    (read : journal.prior grant page.reports e = .ok prior s)
    (bounds : ∀ row ∈ prior, row.ordinal < pos.next) :
    Failed sqlite registrations store resolve journal registry limits config grant a t (diagnostic reason) := by
  have fresh : page.reports.isEmpty = false := by
    by_contra! empty
    have eq : page.reports = #[] := by simpa using empty
    obtain ⟨stop, _⟩ := failed
    rw [eq] at stop
    unfold Core.registerRows at stop
    simp only [← Array.forIn_toList, List.forIn_nil] at stop
    erw [EIO.bind_of_ok _ (pure_apply _ _)] at stop
    dsimp only at stop
    rw [pure_apply] at stop
    cases stop
  exact failedAtRegistration (by simp [fresh]) (.inl ⟨reason, failed, rfl⟩) parsed matched checked active
    route confirmed mode frontier polled read bounds

/-- After the registration loop has returned, an append exception escapes
the same selected grant visit at the append's final state. The checkpoint
transaction may nevertheless have committed. -/
public theorem Registered.aborts {ε : Type} {sqlite : System.FilePath} {registrations : RegistrationSource}
    {store : Hydra.Completion.ResourceReservation.Store} {resolve : String → Option (Endpoint ε)}
    {endpoint : Endpoint ε} {journal : SQLite.Journal} {config : Config}
    {pos : SQLite.Position} {page : Batch} {a b c d e v : Token}
    (lost : Submitted sqlite registrations journal registry limits rules grant work prior pos page s v (.error cause t))
    (proceed : (page.reports.isEmpty && page.terminal.isNone) = false)
    (parsed : NamedCapacity.interpret grant.call.request.descriptor = .ok work)
    (matched : rules = config.selections.filter (fun rule =>
      rule.authority == work.authority && rule.profile == work.profile))
    (checked : Checked sqlite registrations grant rules a b)
    (active : rules.isEmpty = false)
    (route : resolve work.authority = some endpoint)
    (confirmed : NamedCapacity.confirm store endpoint grant.call b = .ok (.ok (work, grant.assignment)) c)
    (mode : IetsInventoryProfile.ofBinding work.profileBinding = .ok none)
    (frontier : journal.position grant c = .ok pos d)
    (polled : Remote.pollFresh (admittedReader journal grant work pos endpoint.reader) work.attempt work.source
      pos.next pos.terminal (config.reportPage.getD 32) d = .ok (.ok page) e)
    (read : journal.prior grant page.reports e = .ok prior s)
    (bounds : ∀ row ∈ prior, row.ordinal < pos.next) :
    Failed sqlite registrations store resolve journal registry limits config grant a t cause := by
  exact failedAtRegistration proceed (.inr (.inr ⟨v, lost⟩)) parsed matched checked
    active route confirmed mode frontier polled read bounds

end Hydra.Controller.NamedEvaluationMaterialization.Visit
