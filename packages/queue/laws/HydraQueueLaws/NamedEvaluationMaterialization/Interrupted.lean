module

public import HydraQueueLaws.NamedEvaluationMaterialization.Visit
public import HydraQueueLaws.NamedEvaluationMaterialization.Prior
public import HydraRegistryLaws.ReportMaterialization.History
import all HydraRegistryLaws.ReportMaterialization.Interrupted
import all HydraEvaluationLaws.Protocol.ReportMaterialization
import HydraFoundation.EST
import all HydraQueueSQLite.NamedEvaluationMaterialization
import all HydraQueueLaws.NamedEvaluationMaterialization.Visit
import all HydraRegistryLaws.ReportMaterialization.Runtime
import all Init.System.IO
import all Init.System.ST

/-! An IO failure at the named registration boundary can precede the
underlying registry call. A later append through that row under the same
policy and prior names rules out local evidence failure. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Visit

open Hydra.Completion.ResourceReservation (Limit)
open Hydra.Completion.ResourceReservedSQLite (RecordedGrant)
open Hydra.Controller.RemoteEvaluationWork
open Hydra.Controller.ReportMaterialization
open Hydra.Evaluator

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Writer" => RealizationHandoff.Registry Journal.Attempt (List String) String ByteArray
local notation "Pending" => Item (Except String ByteArray)
local notation "Batch" => Journal.Page ByteArray (Iets.Report × String) IetsJournal.TerminalOutcome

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
  have order := fold.exact
  rw [List.toList_toArray] at order
  refine ⟨first, row, later, _, item, rest, u, split, atRow, atItem, order.symm, positive rounds, ?_⟩
  have eq : (work.attempt == work.attempt) = true := by
    change ((work.attempt.invocation == work.attempt.invocation) &&
      (work.attempt.number == work.attempt.number)) = true
    simp
  simp only [attributedRegistry, producer, eq, ↓reduceIte] at lost
  cases h : item.evidence with
  | error reason =>
    rw [h] at lost
    cases lost
    exact Or.inl ⟨reason, rfl, rfl, rfl⟩
  | ok bytes =>
    rw [h] at lost
    exact Or.inr ⟨bytes, rfl, lost⟩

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
    obtain ⟨after, done, kept, _⟩ := sound _ _ _ before _ _ here receipt rfl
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
    (lookup : Lookup sqlite ledger grant prefixRows pos.next rows a)
    (read : old.prior grant rows a = .ok prior s)
    (bounds : ∀ row ∈ prior, row.ordinal < pos.next)
    (failed : Interrupted registry limits rules grant work prior rows s t n cause)
    (reopened : Opened sqlite ledger journal)
    (again : Lookup sqlite ledger grant prefixRows pos.next page.reports x)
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
  obtain ⟨final, _, more, found⟩ := resumed w z z state _ _ present success rfl
  have same := more _ _ (kept _ _ saved)
  unfold Hydra.Protocol.ReportMaterialization.recorded at same found
  cases same.symm.trans found
  exact ⟨earlier, item, bytes, u, v, w, z, dueNow, number, built, previous, lost, repeated, success⟩

private theorem restored_at {pos : SQLite.Position}
    (bounds : ∀ row ∈ prior, row.ordinal < pos.next) :
    forIn prior (initial grant work) (fetch pos) s =
      .ok (prior.toList.foldl restore (initial grant work)) s := by
  rw [← Array.forIn_toList]
  simp only [← Array.mem_toList_iff] at bounds
  generalize prior.toList = xs at *
  generalize initial grant work = table
  induction xs generalizing table with
  | nil => rw [List.forIn_nil]; rfl
  | cons row xs ih =>
    obtain ⟨lt, rest⟩ := List.forall_mem_cons.mp bounds
    have ok : fetch pos row table s = .ok (.yield (restore table row)) s := by
      unfold fetch
      rw [ite_eq_left lt]
      rfl
    rw [List.forIn_cons]
    erw [EST.bind_of_ok _ ok]
    exact ih rest _

/-- Failure of the actual private action launched by the report sweep. -/
public def Failed {ε : Type} (sqlite registrations : System.FilePath)
    (store : Hydra.Completion.ResourceReservation.Store) (resolve : String → Option (Endpoint ε))
    (journal : SQLite.Journal) (registry : Writer) (limits : Array Limit) (config : Config)
    (grant : RecordedGrant) (s t : Token) (cause : IO.Error) : Prop :=
  advance sqlite registrations store resolve journal registry limits config grant s = .error cause t

/-- After the selected visit's guards pass, an interruption exits the visit
with the registration error and its final IO state. It does not authorize
an append. Another consumer may independently have advanced the frontier. -/
public theorem Interrupted.aborts {ε : Type} {sqlite registrations : System.FilePath}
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
    (polled : Remote.pollFresh (IetsJournal.reader endpoint.reader) work.attempt work.source
      pos.next pos.terminal (config.reportPage.getD 32) d = .ok (.ok page) e)
    (read : journal.prior grant page.reports e = .ok prior s)
    (bounds : ∀ row ∈ prior, row.ordinal < pos.next) :
    Failed sqlite registrations store resolve journal registry limits config grant a t cause := by
  obtain ⟨first, row, later, _, _, _, _, split, _⟩ := failed.requests
  have fresh : page.reports.isEmpty = false := by
    rw [← Array.isEmpty_toList, split]
    simp
  unfold Failed advance
  have ok : IO.ofExcept (NamedCapacity.interpret grant.call.request.descriptor) a = .ok work a := by
    rw [parsed]; rfl
  unfold Checked at checked
  unfold Interrupted at failed
  erw [EST.bind_of_ok _ ok]
  simp only [rulesFor, ← matched]
  erw [EST.bind_of_ok _ checked]
  simp only [active, Bool.false_eq_true, ↓reduceIte, route]
  erw [EST.bind_of_ok _ confirmed]
  simp only [beq_self_eq_true, ↓reduceIte]
  have ordinary : IO.ofExcept (IetsInventoryProfile.ofBinding work.profileBinding) c = .ok none c := by
    rw [mode]; rfl
  erw [EST.bind_of_ok _ ordinary]
  simp only [Option.isNone_none, ↓reduceIte]
  erw [EST.bind_of_ok _ frontier, EST.bind_of_ok _ polled]
  dsimp only
  erw [EST.bind_of_ok _ (show (pure page : IO _) e = .ok page e from rfl)]
  simp only [fresh, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  erw [EST.bind_of_ok _ read, EST.bind_of_ok _ (restored_at (grant := grant) (work := work) (s := s) bounds)]
  erw [EST.bind_of_ok _ failed]
  rfl

end Hydra.Controller.NamedEvaluationMaterialization.Visit
