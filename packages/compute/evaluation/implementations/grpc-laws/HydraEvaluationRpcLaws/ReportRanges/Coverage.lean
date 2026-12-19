module

public import HydraEvaluationRpcLaws.ReportRanges.Origin
import all HydraEvaluationRpcLaws.ReportRanges.Origin
import all HydraEvaluationRpcLaws.ReportRanges.Serving
import all HydraEvaluationRpc.Grpc.Client
import all HydraEvaluationLaws.ReportRanges.Refinement

/-! Byte attribution in native record pulls. The call list is chronological.
Offsets restart at zero for each field. Counting accepted occurrences does
not count transport retries or assert that the callback read durable data. -/

namespace Hydra.Evaluator.Grpc.RecordRange

open PageWire ReportRanges
open Journal (RecordField RecordChunk)

variable {r : Route} {kind : RecordField} {h k : RecordHeader} {a b : World}
    {cs : List RecordChunk} {prior : Session r.position} {before bytes : ByteArray}

/-- Select accepted occurrences without sorting offsets or removing duplicates. -/
public def componentCalls (kind : RecordField) (cs : List RecordChunk) : List RecordChunk :=
  cs.filter fun c => c.field == kind

/-- Keep every occurrence containing this component-local index. -/
public def covering (i : Nat) (cs : List RecordChunk) : List RecordChunk :=
  cs.filter fun c => c.offset ≤ i && i < c.offset + c.bytes.size

/-- Exact reconstruction in call order starting with the previously received bytes. -/
public inductive Sequence (kind : RecordField) : ByteArray → List RecordChunk → ByteArray → Prop where
  | nil {before : ByteArray} : Sequence kind before [] before
  | cons {before : ByteArray} {c : RecordChunk} {cs : List RecordChunk} {bytes : ByteArray} (field : c.field = kind) (offset : c.offset = before.size)
      (tail : Sequence kind (before ++ c.bytes) cs bytes) :
      Sequence kind before (c :: cs) bytes

private theorem Step.appends {next : Session r.position} {c : RecordChunk} {size : Nat}
    (read : Step r kind prior next h k a b c size) :
    c.field = kind ∧ c.offset = prior.bytes.size ∧ next.bytes = prior.bytes ++ c.bytes := by
  obtain ⟨_, _, _, decoded, _, _, accepted⟩ := read
  obtain ⟨field, offset, _⟩ := checked (decode_checked decoded).1
  refine ⟨field, offset, ?_⟩
  unfold Session.accept at accepted
  split at accepted
  · cases accepted
    change (if prior.header.isNone then ByteArray.empty ++ prior.bytes else prior.bytes)
      ++ c.bytes = _
    simp
  · contradiction

/-- Each successful component includes a final reply even for zero bytes. -/
public theorem Component.sequence (run : Component r kind prior h a cs k bytes b) :
    cs ≠ [] ∧ Sequence kind prior.bytes cs bytes := by
  induction run with
  | done read _ =>
    obtain ⟨field, offset, appended⟩ := read.appends
    rw [appended]
    exact ⟨List.cons_ne_nil _ _, .cons field offset .nil⟩
  | more read _ _ ih =>
    obtain ⟨field, offset, appended⟩ := read.appends
    exact ⟨List.cons_ne_nil _ _, .cons field offset (appended ▸ ih.2)⟩

private theorem Sequence.select (seq : Sequence kind before cs bytes) (field : RecordField) :
    componentCalls field cs = if kind == field then cs else [] := by
  induction seq with
  | nil => simp [componentCalls]
  | cons eq _ _ ih =>
    change List.filter _ _ = _ at ih ⊢
    rw [List.filter_cons, ih]
    simp only [eq]
    split <;> rfl

private theorem Sequence.lower (seq : Sequence kind before cs bytes) :
    ∀ c ∈ cs, before.size ≤ c.offset := by
  induction seq with
  | nil => simp
  | cons _ offset _ ih =>
    intro c member
    rcases List.mem_cons.mp member with rfl | later
    · exact offset.ge
    exact Nat.le_trans (by simp) (ih _ later)

private theorem Sequence.stable (seq : Sequence kind before cs bytes)
    (i : Nat) (inside : i < before.size) (hi : i < bytes.size) : before[i] = bytes[i] := by
  induction seq with
  | nil => rfl
  | cons _ _ _ ih =>
    rw [← ih (by simp; omega) hi, ByteArray.getElem_append_left inside]

/-- Each newly assembled byte has a unique supplying occurrence and the
same value at its local offset. The singleton counts occurrences in the list. -/
public theorem Sequence.byte (seq : Sequence kind before cs bytes) (i : Nat)
    (lo : before.size ≤ i) (hi : i < bytes.size) :
    ∃ c, covering i cs = [c] ∧ c.bytes[i - c.offset]? = some bytes[i] := by
  induction seq with
  | nil => omega
  | @cons start c rest final field offset tail ih =>
    by_cases inside : i < (start ++ c.bytes).size
    · have missed : covering i rest = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro d member
        have bound := tail.lower _ member
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        omega
      have kept : i < c.offset + c.bytes.size := by simpa [offset] using inside
      refine ⟨c, by simp [covering, offset, lo, show i < start.size + c.bytes.size by omega,
        show List.filter _ rest = [] from missed], ?_⟩
      rw [← tail.stable i inside hi, ByteArray.getElem_append_right lo, offset]
      exact getElem?_pos _ _ (by simp at inside; omega)
    · rw [ByteArray.size_append] at inside
      have skip : ¬ i < c.offset + c.bytes.size := by omega
      simpa [covering, skip] using ih (by simp; omega) hi

/-- Even an empty field needs one accepted reply. The outcome is absent
from the sequence if the first source reply was open. -/
public def Assembled (cs : List RecordChunk) (kind : RecordField) (value : ByteArray) : Prop :=
  componentCalls kind cs ≠ [] ∧ Sequence kind .empty (componentCalls kind cs) value

/-- Split the chronological trace using only decoded field tags. A late
seal cannot retroactively add outcome calls to an open read. -/
public theorem Calls.assembled {result : BytesResult} (run : Calls r a cs result b) :
    ∃ first rest source report outcome, cs = first :: rest ∧
      result = recordPage r.attempt r.ordinal first.terminal source report outcome ∧
      Assembled cs .source source ∧ Assembled cs .report report ∧
      ((first.terminal = none ∧ componentCalls .outcome cs = []) ∨
        (first.terminal.isSome ∧ Assembled cs .outcome outcome)) := by
  obtain ⟨xs, ys, first, second, source, report, u, v, readSource, readReport,
    zs, outcome, path, rfl, rfl⟩ := run
  obtain ⟨head, rest, start, initial⟩ := Component.initial readSource
  change first.initial = head.terminal at initial
  obtain ⟨_, sx⟩ := readSource.sequence
  obtain ⟨_, sy⟩ := readReport.sequence
  have sz : Sequence .outcome .empty zs outcome := by
    rcases path with ⟨_, rfl, rfl, _⟩ | ⟨_, _, run⟩
    · exact .nil
    exact run.sequence.2
  have select (field : RecordField) :
      componentCalls field (xs ++ ys ++ zs) =
        (if RecordField.source == field then xs else []) ++
        (if RecordField.report == field then ys else []) ++
        (if RecordField.outcome == field then zs else []) := by
    rw [← sx.select, ← sy.select, ← sz.select]
    simp only [componentCalls, List.filter_append]
  refine ⟨head, rest ++ ys ++ zs, source, report, outcome, by rw [start]; rfl,
    by rw [initial], ?_, ?_, ?_⟩
  · unfold Assembled
    rw [select]
    change xs ++ [] ++ [] ≠ [] ∧ Sequence _ _ (xs ++ [] ++ []) _
    simp only [List.append_nil]
    exact readSource.sequence
  · unfold Assembled
    rw [select]
    change [] ++ ys ++ [] ≠ [] ∧ Sequence _ _ ([] ++ ys ++ []) _
    simp only [List.append_nil, List.nil_append]
    exact readReport.sequence
  rw [← initial]
  rcases path with ⟨openRead, rfl, _⟩ | ⟨sealed, _, run⟩
  · exact .inl ⟨openRead, by rw [select]; rfl⟩
  refine .inr ⟨sealed, ?_⟩
  unfold Assembled
  rw [select]
  exact run.sequence

/-- Exactly one accepted occurrence and its paired handler observation
supply every visible byte. This is independent of storage identity labels. -/
public def Pull.Supplied (p : Pull) (cs : List RecordChunk) (kind : RecordField) (value : ByteArray) : Prop :=
  Assembled cs kind value ∧
  ∀ i (hi : i < value.size), ∃ c, covering i (componentCalls kind cs) = [c] ∧
    c.bytes[i - c.offset]? = some value[i] ∧ p.Callback c

variable {p : Pull}

private theorem Assembled.supplied (assembled : Assembled cs kind bytes)
    (callback : ∀ c ∈ cs, p.Callback c) : p.Supplied cs kind bytes := by
  refine ⟨assembled, fun i hi => ?_⟩
  obtain ⟨c, unique, byte⟩ := assembled.2.byte i (by simp) hi
  have hit : c ∈ covering i (componentCalls kind cs) := by simp [unique]
  exact ⟨c, unique, byte, callback c (List.mem_filter.mp (List.mem_filter.mp hit).1).1⟩

/-- Success of the native qualified record reader fixes the entire accepted
sequence. Pairing assigns each byte to a checked callback at its own offset.
Physical delivery and the truth of callback data are separate premises. -/
public theorem Pull.byte_coverage {refused : _root_.Grpc.Status} {tag : Option String} {result : BytesResult}
    (ok : Returns (readRecord p.endpoint p.deadline p.attempt p.ordinal (some p.id) p.clientBudget refused)
      a (.ok (tag, result)) b) (matched : p.matched) :
    tag = some p.id.val ∧ ∃ first rest source report outcome,
      let all := first :: rest
      Calls p.route a all result b ∧ (∀ c ∈ all, p.Callback c) ∧
      result = recordPage p.attempt p.ordinal first.terminal source report outcome ∧
      p.Supplied all .source source ∧ p.Supplied all .report report ∧
      ((first.terminal = none ∧ componentCalls .outcome all = []) ∨
        (first.terminal.isSome ∧ p.Supplied all .outcome outcome)) := by
  obtain ⟨echo, cs, run, _⟩ := calls (r := p.route) ok
  obtain ⟨first, rest, source, report, outcome, rfl, page, x, y, terminal⟩ := run.assembled
  have callback := run.callbacks matched
  refine ⟨echo, first, rest, source, report, outcome, run, callback, page,
    x.supplied callback, y.supplied callback, ?_⟩
  exact terminal.imp_right fun z => ⟨z.1, z.2.supplied callback⟩

end Hydra.Evaluator.Grpc.RecordRange
