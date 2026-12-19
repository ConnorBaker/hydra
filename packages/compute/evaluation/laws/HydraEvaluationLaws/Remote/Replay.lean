module

public import HydraEvaluationLaws.Remote.Poll
import all HydraIngestion.Remote
import all HydraEvaluationApi.Journal
import all HydraEvaluationApi.Remote
import HydraFoundationProof.WP

/-! Which journal can explain the rows retained by a resumed poller? -/

namespace Hydra.Evaluator.Remote.Poll

open Journal
open Hydra.WP Std.WP
local notation "Token" => ST.Internal.Void IO.RealWorld

variable {S R O : Type} [DecidableEq S] [DecidableEq R] [DecidableEq O]

/-- Fresh rows observed across polls, starting at a possibly resumed cursor.
Readers and limits can change. A retry after an IO failure keeps the cursor. -/
public inductive Calls (first : Cursor S R O) (initial : Token) :
    List (ReportAt R) → Cursor S R O → Token → Prop where
  /-- Start from the supplied cursor without consuming any new rows. -/
  | start : Calls first initial [] first initial
  /-- Append exactly the reports returned by a successful poll of the active cursor. -/
  | step {rows cursor s t} {reader : Reader S R O} {limit} {p : Progress S R O}
      (prior : Calls first initial rows cursor s) (active : cursor.outcome = none)
      (ok : poll reader cursor limit s = .ok (.ok p) t) :
      Calls first initial (rows ++ p.reports.toList) p.cursor t
  /-- Application work or an idle wait that leaves the cursor in use. -/
  | between {rows cursor s t} {action : IO Unit}
      (prior : Calls first initial rows cursor s) (ran : action s = .ok () t) :
      Calls first initial rows cursor t
  /-- An I/O failure advances the external state but retains the cursor for retry. -/
  | retry {rows cursor s t} {reader : Reader S R O} {limit} {cause : IO.Error}
      (prior : Calls first initial rows cursor s)
      (cut : poll reader cursor limit s = .error cause t) :
      Calls first initial rows cursor t

omit [DecidableEq R] in
private theorem page_prefix (prior journal : List R) (rows : List (ReportAt R))
    (ordinal : ∀ i (h : i < rows.length), rows[i].ordinal = prior.length + i) :
    prior ++ rows.map (·.report) <+: journal ↔
      prior <+: journal ∧ ∀ row ∈ rows, journal[row.ordinal]? = some row.report := by
  constructor
  · intro all
    refine ⟨(List.prefix_append _ _).trans all, ?_⟩
    intro row mem
    obtain ⟨i, h, rfl⟩ := List.mem_iff_getElem.mp mem
    rw [ordinal i h]
    have same := List.prefix_iff_getElem?.mp all (prior.length + i) (by simpa using h)
    simpa [List.getElem_append_right] using same
  · rintro ⟨before, fresh⟩
    apply List.prefix_iff_getElem?.mpr
    intro i h
    by_cases old : i < prior.length
    · rw [List.getElem_append_left old]
      exact List.prefix_iff_getElem?.mp before i old
    · simp only [List.length_append, List.length_map] at h
      have inside : i - prior.length < rows.length := by omega
      have same := fresh rows[i - prior.length] (List.getElem_mem inside)
      rw [ordinal _ inside, Nat.add_sub_of_le (by omega)] at same
      rw [List.getElem_append_right (by omega), List.getElem_map]
      exact same

variable {first last : Cursor S R O} {initial final : Token} {rows : List (ReportAt R)}

/-- Starting at any retained cursor, successful polls append precisely the
fresh reports in ordinal order. Empty pages and I/O failures consume no positions.
This local check permits changes of reader and page limit. -/
public theorem Calls.positions (calls : Calls first initial rows last final) :
    last.received.toList = first.received.toList ++ rows.map (·.report) ∧
    last.next = first.next + rows.length ∧
    rows.map ReportAt.ordinal = List.range' first.next rows.length := by
  induction calls with
  | start => simp
  | between _ _ ih | retry _ _ ih => exact ih
  | @step rows cursor s t reader limit p _ active ok ih =>
    obtain ⟨_, raw, _, good, same, appended, _⟩ := observed active ok
    have page : raw.reports.toList.map ReportAt.ordinal = List.range' cursor.next raw.reports.size := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simpa [position] using good.contiguous ⟨i, by simpa using hi⟩
    simp only [same, List.map_append, List.length_append, Array.length_toList, page]
    refine ⟨by simp [appended, ih.1], ?_, ?_⟩
    · simp only [Cursor.next, appended, Array.size_append, Array.size_map]
      exact (congrArg (· + raw.reports.size) ih.2.1).trans (Nat.add_assoc _ _ _)
    · rw [ih.2.2, ih.2.1]
      simpa only [one_mul] using List.range'_append (s := first.next) (step := 1)
        (m := rows.length) (n := raw.reports.size)

/-- An independent journal explains the retained prefix exactly when it
agrees with the resumed rows and every newly observed report at its ordinal. -/
public theorem Calls.prefix_iff (calls : Calls first initial rows last final) (journal : List R) :
    last.received.toList <+: journal ↔
      first.received.toList <+: journal ∧ ∀ row ∈ rows, journal[row.ordinal]? = some row.report := by
  obtain ⟨appended, _, ordinals⟩ := calls.positions
  rw [appended]
  apply page_prefix
  intro i h
  have atRow := congrArg (fun xs => xs[i]?) ordinals
  simpa [List.getElem?_eq_getElem h, h, Cursor.next] using atRow

/-- At completion the retained seal must also declare the journal length.
The final reader need not have supplied the seal. -/
public theorem Calls.complete_iff (calls : Calls first initial rows last final)
    {outcome : O} (done : last.outcome = some outcome) (journal : List R) :
    last.received.toList = journal ↔
      last.terminal = some ⟨journal.length, outcome⟩ ∧
      first.received.toList <+: journal ∧ ∀ row ∈ rows, journal[row.ordinal]? = some row.report := by
  rw [← calls.prefix_iff]
  cases marker : last.terminal with
  | none => simp [Cursor.outcome, Cursor.completedMarker, marker] at done
  | some m =>
    obtain ⟨count, value⟩ := m
    simp [Cursor.outcome, Cursor.completedMarker, marker, Cursor.next] at done
    obtain ⟨rfl, rfl⟩ := done
    constructor
    · rintro rfl
      simp
    · rintro ⟨same, pre⟩
      exact pre.eq_of_length (by simpa using same)

section
set_option experimental.vcgen true

/-- Two readers offer the same attempt, source, count and outcome.
Each supplies a row from its own constant two-row journal. Polling
the first and resuming with the second completes a different list. -/
public theorem mixed_readers (s : Token) :
    let attempt : Attempt := ⟨1, 1⟩
    let start : Cursor Unit Bool Unit := Cursor.initial attempt ()
    let reader (value : Bool) : Reader Unit Bool Unit :=
      ⟨fun requested n limit => do
        if requested != attempt then return .unknown
        if n > 2 then return .offsetAhead 2
        let batch := if n < 2 && limit > 0 then #[⟨n, value⟩] else #[]
        return .page ⟨attempt, (), n, batch, some ⟨2, ()⟩⟩⟩
    ∃ p q : Progress Unit Bool Unit,
      poll (reader false) start 1 s = .ok (.ok p) s ∧ p.cursor.outcome = none ∧
      poll (reader true) p.cursor 1 s = .ok (.ok q) s ∧
      Calls start s [⟨0, false⟩, ⟨1, true⟩] q.cursor s ∧
      q.cursor.outcome = some () ∧ q.cursor.received = #[false, true] ∧
      ∀ value, q.cursor.received ≠ #[value, value] := by
  intro attempt start reader
  let p : Progress Unit Bool Unit :=
    ⟨⟨attempt, (), #[false], some ⟨2, ()⟩⟩, #[⟨0, false⟩]⟩
  let q : Progress Unit Bool Unit :=
    ⟨⟨attempt, (), #[false, true], some ⟨2, ()⟩⟩, #[⟨1, true⟩]⟩
  have hr1 : (reader false).readPage attempt 0 1 s =
      .ok (.page ⟨attempt, (), 0, #[⟨0, false⟩], some ⟨2, ()⟩⟩) s := by
    apply Triple.ok_of
    vcgen
    · simp at *
    · simp [batch]
  have hf1 : pollFresh (reader false) attempt () 0 none 1 s =
      .ok (.ok ⟨attempt, (), 0, #[⟨0, false⟩], some ⟨2, ()⟩⟩) s := by
    unfold pollFresh
    simp only [show ((1 == 0) = true) = False by decide, ↓reduceIte]
    rw [EIO.bind_of_ok _ hr1]
    apply Triple.ok_of
    vcgen
    cbv
  have first : poll (reader false) start 1 s = .ok (.ok p) s := by
    unfold poll
    simp only [show ((1 == 0) = true) = False by decide, ↓reduceIte,
      show start.outcome.isSome = false by rfl, Bool.false_eq_true]
    change (pollFresh (reader false) attempt () 0 none 1 >>= _) s = _
    rw [EIO.bind_of_ok _ hf1]
    apply Triple.ok_of
    vcgen
    cbv
  have hr2 : (reader true).readPage attempt 1 1 s =
      .ok (.page ⟨attempt, (), 1, #[⟨1, true⟩], some ⟨2, ()⟩⟩) s := by
    apply Triple.ok_of
    vcgen
    · simp at *
    · simp [batch]
  have hf2 : pollFresh (reader true) attempt () 1 (some ⟨2, ()⟩) 1 s =
      .ok (.ok ⟨attempt, (), 1, #[⟨1, true⟩], some ⟨2, ()⟩⟩) s := by
    unfold pollFresh
    simp only [show ((1 == 0) = true) = False by decide, ↓reduceIte]
    rw [EIO.bind_of_ok _ hr2]
    apply Triple.ok_of
    vcgen
    cbv
  have next : poll (reader true) p.cursor 1 s = .ok (.ok q) s := by
    unfold poll
    simp only [show ((1 == 0) = true) = False by decide, ↓reduceIte,
      show p.cursor.outcome.isSome = false by rfl, Bool.false_eq_true]
    change (pollFresh (reader true) attempt () 1 (some ⟨2, ()⟩) 1 >>= _) s = _
    rw [EIO.bind_of_ok _ hf2]
    apply Triple.ok_of
    vcgen
    cbv
  refine ⟨p, q, first, rfl, next, ?_, rfl, rfl, ?_⟩
  · exact Calls.step (Calls.step .start rfl first) rfl next
  · intro value
    cases value <;> decide

end

end Hydra.Evaluator.Remote.Poll
