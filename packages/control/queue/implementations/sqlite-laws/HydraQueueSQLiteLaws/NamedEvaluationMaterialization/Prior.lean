module

public import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Visit
public import HydraSqlSQLite.Client
public import HydraSqlApi.Batch
import HydraFoundationProof.WP
import all HydraQueueSQLite.NamedEvaluationMaterialization.Journal
public import HydraSqlSQLiteLaws.Client

/-! A named SQLite visit asks only for first answers to names on the fresh
page. Recover prior-name agreement from the actual response cells and the
visited rows. The SQL contract concerns one statement and allows a racing
append. Authentication of the prefix, acknowledged storage effects and
the order of separate visits remain external. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Visit

open Hydra.Completion
open Hydra.Completion.ResourceReservation (Limit)
open Hydra.Completion.ResourceReservedSQLite (RecordedGrant)
open Hydra.Controller.RemoteEvaluationWork
open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt ReportAt)
open Hydra.Controller.ReportMaterialization
open Hydra.WP Std.WP
local notation "Token" => ST.Internal.Void IO.RealWorld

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

private theorem lift_base_apply {ε α : Type} (x : BaseIO α) (s : Token) :
    (liftM x : EIO ε α) s = .ok (x s).val (x s).state := by
  cases hx : x s with
  | mk a u =>
    apply Triple.ok_of
    vcgen <;> grind

private theorem io_ofExcept_ok {ε α : Type} [ToString ε] (a : α) (s : Token) :
    IO.ofExcept (Except.ok (ε := ε) a) s = .ok a s := by
  apply Triple.ok_of
  vcgen <;> grind

private theorem io_ofExcept_error_ne_ok {ε α : Type} [ToString ε] {e : ε} {b : α} {s t : Token} :
    IO.ofExcept (Except.error e : Except ε α) s = .ok b t → False := by
  intro h
  apply Triple.of_ok h
  vcgen
  grind

end
local notation "Writer" => RealizationHandoff.Registry Attempt (List String) String ByteArray
local notation "Row" => ReportAt (Iets.Report × String)
local notation "Batch" => Journal.Page ByteArray (Iets.Report × String) IetsJournal.TerminalOutcome
local notation "Pending" => Item (Except String ByteArray)

variable {s t : Token} {journal : SQLite.Journal} {registry : Writer} {limits : Array Limit}
    {rules : Array Rule} {work : Descriptor} {grant : RecordedGrant}
    {sqlite ledger : System.FilePath} {page : Batch} {before : SQLite.Position}

/-- A handle returned by the SQLite journal opener. It exposes the
reservation identity and selection policy used by its operations. -/
@[expose] public def Opened (sqlite ledger : System.FilePath) (journal : SQLite.Journal) : Prop :=
  ∃ maximum scope s t, SQLite.openJournal sqlite ledger scope maximum s = .ok journal t

/-- Each operation uses the paths and policy of the successful opener. -/
private theorem Opened.handle (opened : Opened sqlite ledger journal) :
    ∃ maximum scope, journal = SQLite.handle sqlite ledger scope maximum := by
  obtain ⟨maximum, scope, a, b, handle⟩ := opened
  unfold SQLite.openJournal at handle
  split at handle
  case isFalse => exact False.elim (throw_bind_ne_ok handle)
  rw [bind_ok] at handle
  obtain ⟨status, u, _, loaded⟩ := handle
  split at loaded
  · dsimp only at loaded
    rw [pure_apply] at loaded
    cases loaded
    exact ⟨_, _, rfl⟩
  · exact False.elim (throw_bind_ne_ok loaded)

/-- The exact query sent to the SQLite adapter for a nonempty page. -/
public def priorQuery (grant : RecordedGrant) (rows : SQLite.Rows) : String :=
  let names := String.intercalate "," (rows.toList.map fun row => s!"({SQLite.nameLiteral row.report.1})")
  s!"
    WITH sought(target) AS (VALUES {names})
    SELECT (SELECT ordinal || ':' || lower(hex(report)) FROM hydra_queue_report_rows
      WHERE {SQLite.key grant} AND name = target ORDER BY length(ordinal), ordinal LIMIT 1)
    FROM sought;"

/-- One nonblank SQLite result line, decoded without any table lookup. -/
@[expose] public def Cell (line : String) (row : Row) : Prop :=
  line.isEmpty = false ∧ ∃ ordinal report bytes,
    line.splitOn ":" = [ordinal, report] ∧ ordinal.toNat? = some row.ordinal ∧
    Hydra.Sql.decodeBlob report = some bytes ∧ IetsJournal.decodeReport bytes = .ok row.report

private theorem lines_exact {step : String → SQLite.Rows → IO (ForInStep SQLite.Rows)}
    (hstep : ∀ line answers s res u, step line answers s = .ok res u →
      (line.isEmpty = true ∧ res = .yield answers ∧ s = u) ∨
      (line.isEmpty = false ∧ ∃ ordinal report ord bytes value,
        line.splitOn ":" = [ordinal, report] ∧ ordinal.toNat? = some ord ∧
        Hydra.Sql.decodeBlob report = some bytes ∧
        IetsJournal.decodeReport bytes = .ok value ∧
        res = .yield (answers.push ⟨ord, value⟩) ∧ s = u))
    {lines : List String} {start prior : SQLite.Rows}
    (parsed : forIn lines start step s = .ok prior t) (row : Row) :
    row ∈ prior ↔ row ∈ start ∨ ∃ line ∈ lines, Cell line row := by
  induction lines generalizing start s with
  | nil => rw [List.forIn_nil] at parsed; rw [pure_apply] at parsed; cases parsed; simp
  | cons line lines ih =>
    rw [List.forIn_cons] at parsed
    obtain ⟨step', u, one, tail⟩ := bind_ok.mp parsed
    rcases hstep line start s step' u one with
      ⟨blank, rfl, rfl⟩ |
      ⟨nonblank, ordinal, report, ord, bytes, value, splitLine, number, blob, dec, rfl, rfl⟩
    · rw [ih tail]
      have missing : ¬ Cell line row := by simp only [Cell, blank]; simp
      simp [missing]
    · rw [ih tail]
      have here : Cell line row ↔ row = ⟨ord, value⟩ := by
        obtain ⟨i, y⟩ := row
        simp only [Cell, nonblank, splitLine]
        simp [number, blob, dec, eq_comm]
      simp [here, or_assoc]

/-- The exact original grant and pinned policy are checked together with this query. -/
public def GrantRead (sqlite ledger : System.FilePath) (scope : SQLite.Scope) (grant : RecordedGrant)
    (sql : String) (s : Token) (result : String) (t : Token) : Prop :=
  SQLite.readGrant sqlite ledger scope grant sql s = .ok result t

/-- Relate the actual journal read to its batch and the cells parsed from
stdout. An empty page bypasses SQLite entirely. -/
public theorem Opened.prior {rows prior : SQLite.Rows}
    (opened : Opened sqlite ledger journal)
    (read : journal.prior grant rows s = .ok prior t)
    (nonempty : rows.isEmpty = false) :
    ∃ result u, GrantRead sqlite ledger journal.scope grant (priorQuery grant rows) s result u ∧
      ∀ row, row ∈ prior ↔ ∃ line ∈ result.splitOn "\n", Cell line row := by
  obtain ⟨maximum, scope, rfl⟩ := opened.handle
  change SQLite.prior sqlite ledger scope grant rows s = .ok prior t at read
  unfold SQLite.prior at read
  simp only [nonempty, Bool.false_eq_true, ↓reduceIte] at read
  obtain ⟨result, v, query, parse⟩ := bind_ok.mp read
  obtain ⟨answers, w, lines, returned⟩ := bind_ok.mp parse
  rw [pure_apply] at returned
  cases returned
  exact ⟨result, v, query, fun row => by
    have hstep : ∀ (line : String) (answers : SQLite.Rows) (s : Token)
        (res : ForInStep SQLite.Rows) (u : Token),
        (if line.isEmpty = true then pure (ForInStep.yield answers)
          else
            match line.splitOn ":" with
            | [ordinal, report] =>
              match ordinal.toNat? with
              | some ordinal =>
                match Hydra.Sql.decodeBlob report with
                | some bytes => do
                  let __do_lift ← IO.ofExcept (IetsJournal.decodeReport bytes)
                  pure (ForInStep.yield (answers.push ⟨ordinal, __do_lift⟩))
                | _ => do throw (IO.userError "invalid retained report row"); pure (ForInStep.yield answers)
              | _ => do throw (IO.userError "invalid retained report row"); pure (ForInStep.yield answers)
            | _ => do throw (IO.userError "invalid retained report row"); pure (ForInStep.yield answers)) s = .ok res u →
        (line.isEmpty = true ∧ res = .yield answers ∧ s = u) ∨
        (line.isEmpty = false ∧ ∃ ordinal report ord bytes value,
          line.splitOn ":" = [ordinal, report] ∧ ordinal.toNat? = some ord ∧
          Hydra.Sql.decodeBlob report = some bytes ∧
          IetsJournal.decodeReport bytes = .ok value ∧
          res = .yield (answers.push ⟨ord, value⟩) ∧ s = u) := by
      intro line answers s res u h
      split at h
      · rename_i blank
        rw [pure_apply] at h
        cases h
        exact .inl ⟨blank, rfl, rfl⟩
      · rename_i nonblank
        have nonempty := Bool.eq_false_iff.mpr nonblank
        rcases hsplit : line.splitOn ":" with _ | ⟨ordinal, _ | ⟨report, _ | ⟨_, _⟩⟩⟩ <;>
          rw [hsplit] at h <;> dsimp only at h
        · exact False.elim (throw_bind_ne_ok h)
        · exact False.elim (throw_bind_ne_ok h)
        · cases hord : ordinal.toNat? with
          | none => rw [hord] at h; dsimp only at h; exact False.elim (throw_bind_ne_ok h)
          | some ord =>
            rw [hord] at h; dsimp only at h
            cases hblob : Hydra.Sql.decodeBlob report with
            | none => rw [hblob] at h; dsimp only at h; exact False.elim (throw_bind_ne_ok h)
            | some bytes =>
              rw [hblob] at h; dsimp only at h
              obtain ⟨value, v', decoded, push⟩ := bind_ok.mp h
              cases hd : IetsJournal.decodeReport bytes with
              | error => rw [hd] at decoded; exact False.elim (io_ofExcept_error_ne_ok decoded)
              | ok event =>
                rw [hd, io_ofExcept_ok] at decoded
                cases decoded
                rw [pure_apply] at push
                cases push
                exact .inr ⟨nonempty, ordinal, report, ord, bytes, value, rfl, hord, hblob, hd, rfl, rfl⟩
        · exact False.elim (throw_bind_ne_ok h)
    simpa using lines_exact hstep lines row⟩

/-- External prior-query contract at this visit. The SQL answer is taken
from the given replayed prefix, possibly extended before the statement
runs. The decoded nonblank cells must cover exactly the first
matching rows of the requested names. Repetition, missing blank cells and order of rows
are immaterial. -/
@[expose] public def Lookup (sqlite ledger : System.FilePath) (scope : SQLite.Scope) (grant : RecordedGrant)
    (prefixRows : List Row) (next : Nat) (rows : SQLite.Rows) (s : Token) : Prop :=
  rows.isEmpty = false → ∀ result t, GrantRead sqlite ledger scope grant (priorQuery grant rows) s result t →
    ∃ suffix : List Row, (∀ row ∈ suffix, next ≤ row.ordinal) ∧
      ∀ row, (∃ line ∈ result.splitOn "\n", Cell line row) ↔
        ∃ request ∈ rows.toList,
          (prefixRows ++ suffix).find? (fun entry =>
            entry.report.1.name == request.report.1.name) = some row

variable {prefixRows : List Row} {next : Nat} {rows prior : SQLite.Rows}

/-- The page may restore only part of the past and may race a concurrent
append. In a successful visit, the actual ordinal check rules out an
answer contributed solely by a later suffix. -/
public theorem Lookup.agrees (lookup : Lookup sqlite ledger journal.scope grant prefixRows next rows s)
    (opened : Opened sqlite ledger journal)
    (read : journal.prior grant rows s = .ok prior t)
    (bound : ∀ row ∈ prior, row.ordinal < next)
    (request : Row) (asked : request ∈ rows.toList) :
    request.report.1.name ∈ prior.toList.map (·.report.1.name) ↔
    request.report.1.name ∈ prefixRows.map (·.report.1.name) := by
  have ne : rows.isEmpty = false := by
    exact Array.isEmpty_eq_false_iff.mpr (by have := List.ne_nil_of_mem asked; simpa using this)
  obtain ⟨result, u, query, parsed⟩ := opened.prior read ne
  obtain ⟨suffix, later, cells⟩ := lookup ne result u query
  constructor
  · intro present
    obtain ⟨row, mem, eq⟩ := List.mem_map.mp present
    have h := Array.mem_toList_iff.mp mem
    have lt := bound row h
    obtain ⟨target, _, found⟩ := (cells row).mp ((parsed row).mp h)
    rcases List.mem_append.mp (List.mem_of_find?_eq_some found) with old | new
    · exact List.mem_map.mpr ⟨row, old, eq⟩
    · exact False.elim ((Nat.not_le.mpr lt) (later row new))
  · intro present
    obtain ⟨row, mem, eq⟩ := List.mem_map.mp present
    cases found : (prefixRows ++ suffix).find? (fun entry =>
        entry.report.1.name == request.report.1.name) with
    | none =>
      have bad := List.find?_eq_none.mp found row (List.mem_append_left _ mem)
      simp [eq] at bad
    | some answer =>
      have h := (parsed answer).mpr ((cells answer).mpr ⟨request, asked, found⟩)
      exact List.mem_map.mpr ⟨answer, Array.mem_toList_iff.mpr h, by have h := List.find?_some found; exact eq_of_beq h⟩

/-- A successful SQLite visit made the same ordered registration calls as
a full replay restricted to this page. Durable effects and agreement of
keys across retries remain external. -/
public theorem Appended.replayed
    (done : Appended journal registry limits rules grant work before page s t)
    (opened : Opened sqlite ledger journal)
    (lookup : Lookup sqlite ledger journal.scope grant prefixRows before.next page.reports s) :
    ∃ prior u v, journal.prior grant page.reports s = .ok prior u ∧
      Confirmed registry grant work.attempt u
        (due limits rules grant work (prefixRows.map (·.report.1.name)) page.reports.toList) v ∧
      AppendResult journal grant before page.reports page.terminal v (.ok () t) :=
  done.confirmed _ fun _ _ read bound row asked _ =>
    lookup.agrees opened read bound row asked

/-- The visits chosen to explain the observed prefix of a single grant.
The frontier and marker of each returned append must feed the next visit.
Handles may be reopened between visits. Identify the retained history
and the producer separately. Hidden commits require additional evidence. -/
public inductive Replay (sqlite ledger : System.FilePath) (registry : Writer)
    (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant) (work : Descriptor) :
    List Row → SQLite.Position → Prop where
  /-- Begin at ordinal zero. -/
  | empty : Replay sqlite ledger registry limits rules grant work [] ⟨0, none⟩
  /-- One returned append, including the actual query at the prior-read state. -/
  | append {prefixRows : List Row} {before : SQLite.Position} {journal : SQLite.Journal}
      {page : Batch} {s t : Token}
      (history : Replay sqlite ledger registry limits rules grant work prefixRows before)
      (opened : Opened sqlite ledger journal)
      (lookup : Lookup sqlite ledger journal.scope grant prefixRows before.next page.reports s)
      (done : Appended journal registry limits rules grant work before page s t) :
      Replay sqlite ledger registry limits rules grant work (prefixRows ++ page.reports.toList)
        ⟨before.next + page.reports.size, page.terminal⟩

/-- Each demand from the one-pass replay has an actual positive receipt
among the contributing visits. -/
public theorem Replay.receipt {item : Pending}
    (history : Replay sqlite ledger registry limits rules grant work prefixRows before)
    (selected : item ∈ due limits rules grant work [] prefixRows) :
    item.origin.attempt = work.attempt ∧ ∃ bytes key u v, item.evidence = .ok bytes ∧
      registry.ensure (rekey grant item bytes) u = .ok (.registered key) v := by
  induction history with
  | empty => simp [due] at selected
  | append history opened lookup done ih =>
    rw [due_append, List.nil_append, List.mem_append] at selected
    rcases selected with prior | fresh
    · exact ih prior
    · obtain ⟨_, _, _, _, confirmed, _⟩ := done.replayed opened lookup
      exact confirmed.receipt fresh

private def index (next : Nat) (row : Row) (indices : Std.Legacy.Range) :
    IO (ForInStep Std.Legacy.Range) := do
  match Std.Stream.next? indices with
  | none => pure (.done indices)
  | some (i, rest) =>
    unless row.ordinal == next + i do throw (IO.userError "nonconsecutive evaluator report page")
    pure (.yield rest)

private theorem ordinals {xs : List Row} {i stop next : Nat} {last : Std.Legacy.Range}
    (size : i + xs.length = stop)
    (checked : forIn xs [i:stop] (index next) s = .ok last t) :
    xs.map (·.ordinal) = List.range' (next + i) xs.length ∧ s = t := by
  induction xs generalizing i s with
  | nil => rw [List.forIn_nil] at checked; rw [pure_apply] at checked; cases checked; simp
  | cons row xs ih =>
    rw [List.forIn_cons] at checked
    obtain ⟨step, u, first, more⟩ := bind_ok.mp checked
    have lt : i < stop := by simp at size; omega
    have pull : Std.Stream.next? [i:stop] = some (i, [i+1:stop]) := by
      simp [Std.Stream.next?, lt]
    unfold index at first
    rw [pull] at first
    simp only at first
    split at first
    · rename_i valid
      rw [pure_apply] at first
      cases first
      have rest := ih (i := i+1) (by simp at size; omega) more
      exact ⟨by simp [List.range'_succ, eq_of_beq valid, rest.1, Nat.add_assoc], rest.2⟩
    · exact False.elim (throw_bind_ne_ok first)

private theorem toBase_ok {α β : Type} {action : IO α} (f : Except IO.Error α → IO β)
    {s u : Token} {value : α} (h : action s = .ok value u) :
    ((liftM action.toBaseIO : IO (Except IO.Error α)) >>= f) s = f (.ok value) u := by
  erw [EIO.bind_of_ok _ (lift_base_apply action.toBaseIO s), EIO.toBaseIO_eq_ok.mpr h]

private theorem toBase_error {α β : Type} {action : IO α} (f : Except IO.Error α → IO β)
    {s u : Token} {cause : IO.Error} (h : action s = .error cause u) :
    ((liftM action.toBaseIO : IO (Except IO.Error α)) >>= f) s = f (.error cause) u := by
  erw [EIO.bind_of_ok _ (lift_base_apply action.toBaseIO s), EIO.toBaseIO_eq_error.mpr h]

private theorem interruption {observe : IO (Option SQLite.Position)} {cause : IO.Error} :
    SQLite.interrupted observe cause s ≠ .ok () t := by
  unfold SQLite.interrupted
  cases hobs : observe s with
  | error cause' u =>
    erw [toBase_error _ hobs]
    intro h; dsimp only at h; rw [throw_apply] at h; cases h
  | ok result u =>
    erw [toBase_ok _ hobs]
    cases result <;> intro h <;> dsimp only at h
    · rw [throw_apply] at h; cases h
    · rw [throw_apply] at h; cases h

/-- A returned SQLite append passed the actual per-row ordinal guard. -/
public theorem Opened.consecutive (opened : Opened sqlite ledger journal)
    (done : AppendResult journal grant before page.reports page.terminal s (.ok () t)) :
    page.reports.toList.map (·.ordinal) = List.range' before.next page.reports.size := by
  obtain ⟨maximum, scope, rfl⟩ := opened.handle
  obtain ⟨evidence, done⟩ := done
  change SQLite.append sqlite ledger scope grant before page.reports page.terminal evidence s =
    .ok () t at done
  unfold SQLite.append at done
  cases action : SQLite.writePage sqlite ledger scope grant before
      page.reports page.terminal evidence s with
  | error cause u =>
    erw [toBase_error _ action] at done
    exact absurd done interruption
  | ok val u =>
    unfold SQLite.writePage at action
    obtain ⟨last, v, test, _⟩ := bind_ok.mp action
    change forIn page.reports [:page.reports.size] (index before.next) s = .ok last v at test
    rw [← Array.forIn_toList] at test
    simpa using (ordinals (by simp) test).1

/-- The replayed prefix has exactly one row at each ordinal below the
frontier. This says nothing about future SQL snapshots. -/
public theorem Replay.ordinals
    (history : Replay sqlite ledger registry limits rules grant work prefixRows before) :
    prefixRows.map (·.ordinal) = List.range before.next := by
  induction history with
  | empty => rfl
  | @append xs pos handle batch u v _ opened _ done ih =>
    obtain ⟨_, _, _, _, _, _, _, _, write⟩ := done
    rw [List.map_append, ih, opened.consecutive (page := batch) write]
    simpa [List.range_eq_range'] using
      (List.range'_append (s := 0) (m := pos.next) (n := batch.reports.size) (step := 1))

/-- A first answer at ordinal zero suppresses this selected duplicate on
resumption. Without that row the empty request list is impossible. -/
public theorem omitted (event : Iets.Report × String)
    (selected : demand limits rules grant work [] ⟨1, event⟩ ≠ []) :
    Classified limits rules grant work #[⟨0, event⟩] #[⟨1, event⟩] [] ∧
    ¬ Classified limits rules grant work #[] #[⟨1, event⟩] [] := by
  obtain ⟨_, duplicate, renewed⟩ := false_prior event selected
  exact ⟨duplicate, fun fresh => renewed fresh.exact.symm⟩

end Hydra.Controller.NamedEvaluationMaterialization.Visit
