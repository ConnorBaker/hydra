module

public import HydraEvaluationRpc.Grpc.ReportRanges.Reader
public import HydraEvaluationLaws.Grpc.ReportRanges.Seal
import all HydraEvaluationRpc.Grpc.ReportRanges
import all HydraEvaluationLaws.Grpc.ReportRanges.History
import all HydraEvaluationApi.Journal

/-!
An applied attempt snapshot explains the source, retained bytes and first
seal observation together. Delivery and storage are separate premises.
The protected byte prefix cannot authenticate the outcome.
-/

namespace Hydra.Evaluator.Grpc.ReportRanges.History

open Hydra.AuthorityPromotion (State)
open Journal (ReadResult ReportChunks Terminal)

/-- One observation of an attempt. Its outcome, when present, seals all rows. -/
public structure Snapshot where
  /-- The retained input binding. -/
  source : ByteArray
  /-- Retained reports in ordinal order. -/
  rows : List ByteArray
  /-- The committed outcome in this observation, absent while open. -/
  outcome : Option ByteArray

/-- The seal count is the length of this snapshot, independent of page size. -/
@[expose] public def Snapshot.terminal (snap : Snapshot) : Option (Terminal ByteArray) :=
  snap.outcome.map fun outcome => ⟨snap.rows.length, outcome⟩

/-- The source and reports are applied at an eligible epoch above this cut. -/
@[expose] public def Applied (start : State ByteArray) (snap : Snapshot) : Prop :=
  ∃ finish epoch, Relation.ReflTransGen State.Step start finish ∧
    finish.CanServe epoch (snap.source :: snap.rows)

variable {ε : Type}

/-- Transport premise for this position. The client and journal have
separate IO states. Each decoded success has a matching handler return
at the same offset and bound. This does not prove physical call identity
or ordering on the server. -/
@[expose] public def Delivered (r : Request) (read : Nat → IO (Except ε Fragment))
    (handler : ReportChunks ByteArray ByteArray) (metadata : Nat) : Prop :=
  ∀ offset before f after, Returns (read offset) before (.ok f) after →
    ∃ u v, Returns (handler r.attempt r.ordinal offset r.limit metadata) u (.chunk f.chunk) v

/-- Each successful handler call reads a single applied snapshot. The
predicate `journal` specifies authentic snapshots of this attempt,
including outcomes. Distinct calls can observe distinct prefixes. -/
@[expose] public def Reads (r : Request) (handler : ReportChunks ByteArray ByteArray) (metadata : Nat)
    (start : State ByteArray) (journal : Snapshot → Prop) : Prop :=
  ∀ offset u chunk v, Returns (handler r.attempt r.ordinal offset r.limit metadata) u (.chunk chunk) v →
    ∃ snap, journal snap ∧ Applied start snap ∧
      readChunk r snap.source snap.rows snap.terminal offset = some chunk

variable {r : Request} {read : Nat → IO (Except ε Fragment)}
  {handler : ReportChunks ByteArray ByteArray} {metadata : Nat}
  {start : State ByteArray} {journal : Snapshot → Prop}
  {initial after : World} {fs : List Fragment} {s : Session r}

/-- Every accepted fragment has an explanation at its actual offset
using one common snapshot for that call's metadata and bytes. -/
public theorem observed_ranges (wire : Delivered r read handler metadata)
    (store : Reads r handler metadata start journal)
    (calls : Calls r read initial fs s after) :
    ∀ f ∈ fs, ∃ snap, journal snap ∧ Applied start snap ∧
      readChunk r snap.source snap.rows snap.terminal f.chunk.offset = some f.chunk := by
  induction calls with
  | start => simp
  | @step prior next f fs before after _ _ returned accepted ih =>
    intro g mem
    rcases List.mem_cons.mp mem with rfl | prev
    · obtain ⟨u, v, served⟩ := wire _ _ _ _ returned
      obtain ⟨snap, authentic, applied, chunk⟩ := store _ _ _ _ served
      have offset : g.chunk.offset = prior.bytes.size := by
        unfold Session.accept at accepted
        split at accepted
        · rename_i valid
          simp [Session.valid] at valid
          grind
        · contradiction
      exact ⟨snap, authentic, applied, by rw [offset]; exact chunk⟩
    · exact ih _ prev

/-- When a completed page carries a seal, every observed range has a
sealed snapshot witness with that count and outcome. The snapshots need
not share unprotected bytes beyond the ordinal of interest. -/
public theorem observed_seal (wire : Delivered r read handler metadata)
    (store : Reads r handler metadata start journal)
    (calls : Calls r read initial fs s after) {page : Journal.Page ByteArray ByteArray ByteArray}
    (done : s.finish = some page) {marker : Terminal ByteArray} (seen : page.terminal = some marker) :
    ∀ f ∈ fs, ∃ snap, journal snap ∧ Applied start snap ∧ snap.terminal = some marker ∧
      SealedRange start r snap.source snap.rows marker.outcome f := by
  intro f mem
  obtain ⟨snap, authentic, applied, chunk⟩ := observed_ranges wire store calls f mem
  have sealAt := calls.trace.returned_seal done seen f mem
  have eq : snap.terminal = some marker := by
    simp [readChunk] at chunk
    grind
  obtain ⟨finish, epoch, steps, serve⟩ := applied
  refine ⟨snap, authentic, ⟨finish, epoch, steps, serve⟩, eq, finish, epoch, steps, serve, ?_⟩
  unfold Snapshot.terminal at eq
  obtain ⟨outcome, present, rfl⟩ := Option.map_eq_some_iff.mp eq
  simpa [Snapshot.terminal, present] using chunk

private theorem first_header (trace : Trace r fs s) :
    (s.header = none ∧ s.bytes = .empty) ∨
      ∃ f ∈ fs, f.chunk.offset = 0 ∧
        s.header = some ⟨f.chunk.source, f.chunk.size, f.chunk.terminal⟩ := by
  induction trace with
  | start => exact .inl ⟨rfl, rfl⟩
  | @step prior next f fs _ accepted ih =>
    unfold Session.accept at accepted
    split at accepted
    · rename_i valid
      cases accepted
      right
      rcases ih with ⟨no, empty⟩ | ⟨g, mem, zero, old⟩
      · refine ⟨f, by simp, ?_, by simp [no]⟩
        simp [Session.valid, empty] at valid
        grind
      · exact ⟨g, by simp [mem], zero, by simp [old]⟩
    · contradiction

variable {source report : ByteArray} {rows : List ByteArray}
  {fuel : Nat} {invalid : String → ε} {echo : Option String}
  {result : ReadResult ByteArray ByteArray ByteArray}

/-- The decoded pull returns the protected report at the original position
and the terminal observation from the snapshot serving byte zero. An open
first read stays unmarked, even when a later range observes a seal. -/
public theorem protected_pull (covered : source :: rows <+: start.protectedLog)
    (stored : rows[r.ordinal]? = some report) (wire : Delivered r read handler metadata)
    (store : Reads r handler metadata start journal)
    (ok : Returns (pull r fuel read invalid) initial (.ok (echo, result)) after) :
    echo = r.authority ∧ ∃ snap, journal snap ∧ Applied start snap ∧
      snap.source = source ∧ rows <+: snap.rows ∧ snap.rows[r.ordinal]? = some report ∧
      result = .page ⟨r.attempt, source, r.ordinal, #[⟨r.ordinal, report⟩], snap.terminal⟩ := by
  obtain ⟨fs, s, page, calls, trace, done, value, bound, _⟩ := pull_trace ok
  have observed := observed_ranges wire store calls
  have served : ∀ f ∈ fs, Served start r f := by
    intro f mem
    obtain ⟨snap, _, ⟨finish, epoch, steps, applied⟩, chunk⟩ := observed f mem
    exact ⟨finish, epoch, _, _, _, _, steps, applied, chunk⟩
  obtain ⟨marker, eq, _⟩ := protected_page covered stored trace served done
  rcases first_header trace with ⟨empty, _⟩ | ⟨f, mem, zero, header⟩
  · simp [Session.finish, empty] at done
  obtain ⟨snap, authentic, applied, chunk⟩ := observed f mem
  obtain ⟨finish, epoch, steps, snapshot⟩ := applied
  obtain ⟨more, extendsRows⟩ := covered.trans (State.served_prefix_of_steps steps snapshot)
  rw [List.cons_append] at extendsRows
  obtain ⟨sourceEq, rowsEq⟩ := List.cons.inj extendsRows
  have retained : snap.rows[r.ordinal]? = some report := by
    rw [← rowsEq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp stored).choose, stored]
  have same : marker = snap.terminal := by
    simp [readChunk, retained, zero] at chunk
    rw [eq] at done
    simp [Session.finish, header, ← chunk] at done
    grind
  exact ⟨bound, snap, authentic, ⟨finish, epoch, steps, snapshot⟩, sourceEq.symm,
    ⟨more, rowsEq⟩, retained, by rw [value, eq, same]⟩

end Hydra.Evaluator.Grpc.ReportRanges.History
