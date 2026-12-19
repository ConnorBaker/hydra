module

public import HydraEvaluationLaws.ReportRanges.History
import all HydraEvaluationLaws.ReportRanges.History
import all HydraEvaluation.ReportRanges
import all HydraEvaluationApi.Journal
import all HydraAuthority.AuthorityPromotion

/-! The returned page retains its initial terminal observation. If it
carries a marker, the reducer checked every subsequent marker against
that same value. One independently justified sealed range then suffices
for terminal agreement, even when it was not the initial range. -/

namespace Hydra.Evaluator.ReportRanges

open Journal (Terminal Page)
open Hydra.AuthorityPromotion (State)

variable {r : Request} {fs : List Fragment} {s : Session r}
  {page : Page ByteArray ByteArray ByteArray} {marker : Terminal ByteArray}

private theorem same_marker {a b : Terminal ByteArray} (test : (a == b) = true) : a = b := by
  obtain ⟨count, outcome⟩ := a
  obtain ⟨n, y⟩ := b
  change ((count == n) && (outcome == y)) = true at test
  simp at test
  simp [test]

/-- All seals in one pull agree, including seals seen only after an
initially open range. An unmarked range cannot erase a prior marker. -/
public theorem Trace.observed_seal (trace : Trace r fs s) {f : Fragment}
    (mem : f ∈ fs) (seen : f.chunk.terminal = some marker) :
    s.observedSeal = some marker := by
  induction trace with
  | start => contradiction
  | @step prior next g fs _ accepted ih =>
    unfold Session.accept at accepted
    split at accepted
    · rename_i valid
      cases accepted
      rcases List.mem_cons.mp mem with rfl | prev
      · cases old : prior.observedSeal with
        | none => simp [seen]
        | some m =>
          have equal : (marker == m) = true := by
            simpa [Session.valid, old, seen] using (Bool.and_eq_true_iff.mp valid).2
          simp [same_marker equal]
      · simp [ih prev]
    · contradiction

private theorem consistent (trace : Trace r fs s) :
    match s.header with
    | none => fs = []
    | some header => ∀ m, header.terminal = some m →
        s.observedSeal = some m ∧ ∀ f ∈ fs, f.chunk.terminal = some m := by
  induction trace with
  | start => rfl
  | @step prior next f fs previous accepted ih =>
    unfold Session.accept at accepted
    split at accepted
    · rename_i valid
      cases accepted
      cases old : prior.header with
      | none =>
        rw [old] at ih
        change fs = [] at ih
        subst fs
        cases previous
        simp [Session.start]
      | some header =>
        rw [old] at ih
        simp only [Option.getD_some]
        intro m known
        obtain ⟨kept, all⟩ := ih m known
        refine ⟨by simp [kept], ?_⟩
        intro g mem
        rcases List.mem_cons.mp mem with rfl | prev
        · cases h : g.chunk.terminal with
          | none => simp [Session.valid, old, Header.agrees, known, h] at valid
          | some t =>
            simp [Session.valid, kept, h] at valid
            exact congrArg some valid.2
        · exact all g prev
    · contradiction

/-- If the page is sealed, every accepted fragment carried that same
count and outcome, independently of any assumptions about storage. -/
public theorem Trace.returned_seal (trace : Trace r fs s) (done : s.finish = some page)
    (returned : page.terminal = some marker) : ∀ f ∈ fs, f.chunk.terminal = some marker := by
  have h := consistent trace
  unfold Session.finish at done
  split at done
  · contradiction
  · rename_i header eq
    rw [eq] at h
    split at done
    · cases done
      exact (h marker returned).2
    · contradiction

namespace History

open Hydra.Protocol.EvaluationPages (Accepts)

/-- This range agrees with the supplied sealed snapshot at its advertised
offset. The snapshot's complete report list determines the count. The
provider must independently justify that this list and outcome are the
actual seal of the requested attempt. Compatibility alone is insufficient. -/
@[expose] public def SealedRange (start : State ByteArray) (r : Request)
    (source : ByteArray) (rows : List ByteArray) (outcome : ByteArray) (f : Fragment) : Prop :=
  ∃ finish epoch, Relation.ReflTransGen State.Step start finish ∧
    finish.CanServe epoch (source :: rows) ∧
    readChunk r source rows (some ⟨rows.length, outcome⟩) f.chunk.offset = some f.chunk

/-- A single sealed range anywhere in a completed pull suffices for
agreement with that snapshot if the page returns a marker. A page that
started open can still be unmarked. In either case it satisfies the page
contract for a cursor already carrying the independently known seal. -/
public theorem sealed_page {start : State ByteArray} {source report finalSource outcome : ByteArray}
    {rows finalRows : List ByteArray} {witness : Fragment}
    (covered : source :: rows <+: start.protectedLog)
    (stored : rows[r.ordinal]? = some report)
    (trace : Trace r fs s) (done : s.finish = some page)
    (seen : witness ∈ fs)
    (trusted : SealedRange start r finalSource finalRows outcome witness)
    (others : ∀ f ∈ fs, f ≠ witness → Served start r f) :
    let final : Terminal ByteArray := ⟨finalRows.length, outcome⟩
    finalSource = source ∧ rows <+: finalRows ∧ finalRows[r.ordinal]? = some report ∧
    page.reports = #[⟨r.ordinal, report⟩] ∧
    (∀ m, page.terminal = some m → m = final) ∧
    Accepts ⟨r.attempt, source, r.ordinal, some final⟩ 1 page := by
  obtain ⟨finish, epoch, steps, applied, read⟩ := trusted
  have served : ∀ f ∈ fs, Served start r f := by
    intro f mem
    by_cases same : f = witness
    · subst f
      exact ⟨finish, epoch, finalSource, finalRows, _, _, steps, applied, read⟩
    · exact others f mem same
  obtain ⟨extra, eq⟩ := covered.trans (State.served_prefix_of_steps steps applied)
  rw [List.cons_append] at eq
  obtain ⟨rfl, rfl⟩ := List.cons.inj eq
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp stored
  have retained : (rows ++ extra)[r.ordinal]? = some report := by
    rw [List.getElem?_append_left inside, stored]
  have fits := (List.getElem?_eq_some_iff.mp retained).choose
  have agree : ∀ m, page.terminal = some m →
      m = (⟨(rows ++ extra).length, outcome⟩ : Terminal ByteArray) := by
    intro m returned
    have h := trace.returned_seal done returned witness seen
    simp [readChunk, retained] at read
    rw [← read.2] at h
    simpa using (Option.some.inj h).symm
  have supplies := fun f mem => served_supplies covered stored (served f mem)
  refine ⟨rfl, List.prefix_append _ _, retained, ?_, agree,
    (trace.accepts supplies done (some ⟨(rows ++ extra).length, outcome⟩) ?_ ?_).1⟩
  · obtain ⟨_, eqPage, _⟩ := trace.exact_page supplies done
    rw [eqPage]
  · intro _ h
    rw [← Option.some.inj h]
    exact fits
  · rintro _ m h returned
    rw [← Option.some.inj h]
    exact agree m returned

/-- Without seal evidence a single protected two-report journal admits
a completed pull claiming any positive count and any outcome, even a
count of one that would hide the second retained report. -/
public theorem unjustified_seal :
    ∃ (start : State ByteArray) (request : Request),
      start.protectedLog = [.empty, .empty, .empty] ∧ request.ordinal = 0 ∧
      ∀ (n : Nat) (outcome : ByteArray), ∃ (f : Fragment) (session : Session request),
        Served start request f ∧ Trace request [f] session ∧
        session.finish = some ⟨request.attempt, .empty, 0, #[⟨0, .empty⟩], some ⟨n + 1, outcome⟩⟩ := by
  let log : List ByteArray := [.empty, .empty, .empty]
  let state : State ByteArray := ⟨⟨1, log⟩, log, List.prefix_rfl⟩
  let request : Request := ⟨some "journal", ⟨1, 1⟩, 0, 1⟩
  refine ⟨state, request, rfl, rfl, ?_⟩
  intro n outcome
  let marker : Option (Terminal ByteArray) := some ⟨n + 1, outcome⟩
  let f : Fragment := ⟨request.authority, ⟨request.attempt, 0, 0, ⟨0, .empty⟩, marker, .empty⟩⟩
  let session : Session request := ⟨some ⟨.empty, 0, marker⟩, .empty, marker⟩
  refine ⟨f, session, ⟨state, 1, .empty, [.empty, .empty], marker, 0, .refl,
    ⟨rfl, List.prefix_rfl, List.prefix_rfl⟩, rfl⟩, .step .start ?_, rfl⟩
  simp [Session.start, Session.accept, Session.valid, request, f, marker, session,
    ByteArray.emptyWithCapacity, Journal.ReportChunk.size, Journal.ReportChunk.source]
  rfl

end History
end Hydra.Evaluator.ReportRanges
