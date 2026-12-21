module

public import HydraEvaluationLaws.ReportRanges.Reader
public import HydraEvaluationRpcLaws.ReportRanges.Serving
import all HydraEvaluationLaws.ReportRanges.Reader
import all HydraEvaluationRpcLaws.ReportRanges.Serving
import all HydraEvaluationRpc.Grpc.Client
import all HydraIngestion.Remote
import HydraFoundationProof.WP

/-! A common source and report, and independently a common outcome,
from truthful observations of a native record pull on either route. -/

namespace Hydra.Evaluator.Grpc.RecordRange

open PageWire ReportRanges
open Journal (RecordField RecordChunk)

variable {r : Route} {kind : RecordField} {h k : RecordHeader} {a b : World}
    {cs : List RecordChunk} {bytes snapshot value : ByteArray}
    {prior next : Session r.position} {size : Nat} {c : RecordChunk}

/-- The selected component supplies the advertised total and the requested slice of its own origin. Other components impose no condition. -/
public def FromValue (c : RecordChunk) (kind : RecordField) (value : ByteArray) : Prop :=
  c.header.field = kind → c.size? = some value.size ∧ c.bytes = value.extract c.offset (c.offset + maxChunkBytes)

private theorem Step.supplies (step : Step r kind prior next h k a b c size) (same : c.header.snapshot = snapshot) (taken : FromValue c kind value) :
    size = value.size ∧ ∃ f, prior.accept f = some next ∧ Supplies r.position snapshot value f := by
  obtain ⟨_, _, _, decoded, _, length, accepted⟩ := step; obtain ⟨field, offset, _⟩ := checked (Qualified.decodeBlobPayload_ok decoded).1
  obtain ⟨total, contents⟩ := taken field; have width := Option.some.inj (length.symm.trans total); rw [offset] at contents
  exact ⟨width, _, accepted, fun _ _ _ => ⟨same, width, contents⟩⟩

private theorem advance_initial {c : RecordChunk} (adv : h.advance c = .ok k) : k.initial = if h.identity.isNone then c.terminal else h.initial := by
  dsimp only [RecordHeader.advance] at adv
  split at adv
  · contradiction
  split at adv
  · contradiction
  cases adv; rfl

private theorem Component.initial (run : Component r kind prior h a cs k bytes b) :
    ∃ head rest, cs = head :: rest ∧ k.initial = if h.identity.isNone then head.terminal else h.initial := by
  induction run with
  | done step => obtain ⟨_, _, _, _, adv, _⟩ := step; exact ⟨_, _, rfl, advance_initial adv⟩
  | more step _ _ ih =>
    obtain ⟨_, _, _, _, adv, _⟩ := step; obtain ⟨_, _, _, kept⟩ := ih; dsimp only [RecordHeader.advance] at adv
    split at adv
    · contradiction
    split at adv
    · contradiction
    cases adv; exact ⟨_, _, rfl, kept⟩

variable {p : Pull}

/-- The matching callback returned this chunk for this request with the same server identity. The two allowances need not be equal. -/
public def Pull.Callback (p : Pull) (c : RecordChunk) : Prop :=
  p.server = p.id ∧ Fits p.clientBudget c ∧ Fits p.serverBudget c ∧ ∃ u v, Returns (p.reader p.attempt p.ordinal c.header.field c.offset maxChunkBytes p.serverBudget) u (.chunk c) v

private theorem Step.callback {prior next : Session p.route.position} (step : Step p.route kind prior next h k a b c size) (matched : p.matched) : p.Callback c := by
  obtain ⟨payload, echo, call, decoded, _⟩ := step
  obtain ⟨server, field, offset, client, provider, invoked⟩ := associated matched (field := kind) (offset := prior.bytes.size) (s := a) (t := b) (echo := echo) (c := c) ⟨payload, call, decoded⟩
  refine ⟨server, client, provider, ?_⟩; rw [field, offset]; exact invoked

local notation "Pair" => ByteArray × ByteArray
local notation "Seal" => Nat × ByteArray

/-- One callback observes one applied source, report and optional terminal. The marker count participates in the observation. -/
public def Captured (applied : Pair → Option Seal → Prop) (recordId : Pair → ByteArray) (outcomeId : ByteArray → ByteArray) (c : RecordChunk) : Prop :=
  ∃ pair outcome, applied pair (c.terminal.map (fun m => (m.reportCount, outcome))) ∧
    recordId pair = c.header.snapshot ∧ FromValue c .source pair.1 ∧ FromValue c .report pair.2 ∧ ∀ marker, c.terminal = some marker → outcomeId outcome = marker.snapshot ∧ FromValue c .outcome outcome

open Remote.PageHistory

/-- At one protection cut the selected ordinal and any visible seal belong to the same snapshot of the requested attempt. -/
public def Pull.Protected (p : Pull) (state : Hydra.AuthorityPromotion.State Entry) (pair : Pair) (visible : Option Seal) : Prop :=
  ∃ snap, Covered state p.attempt snap ∧ snap.source = pair.1 ∧ snap.rows[p.ordinal]? = some pair.2 ∧ snap.terminal = visible.map (fun m => ⟨m.1, m.2⟩)

variable {state : Hydra.AuthorityPromotion.State Entry}

private theorem at_cut {snap : Snapshot} {n : Nat} {entry : Entry} (covered : Covered state p.attempt snap) (atSnap : (log p.attempt snap)[n]? = some entry) : state.protectedLog[n]? = some entry := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp atSnap; exact List.prefix_iff_getElem?.mp covered n inside

private theorem Pull.Protected.record {pair : Pair} {visible : Option Seal} (seen : p.Protected state pair visible) : state.protectedLog[0]? = some (.bind p.attempt pair.1) ∧ state.protectedLog[p.ordinal + 1]? = some (.report pair.2) := by
  obtain ⟨snap, covered, binding, row, _⟩ := seen; refine ⟨at_cut covered (by simp [log, binding]), at_cut covered ?_⟩
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp row; simp only [log, List.getElem?_cons_succ, List.getElem?_append_left (show p.ordinal < (snap.rows.map Entry.report).length by simpa using inside), List.getElem?_map, row, Option.map_some]

private theorem Pull.Protected.marker {pair : Pair} {m : Seal} (seen : p.Protected state pair (some m)) : state.protectedLog[m.1 + 1]? = some (.seal ⟨m.1, m.2⟩) := by
  obtain ⟨snap, covered, _, _, terminal⟩ := seen; obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp terminal; have count := (Journal.Terminal.mk.inj same).1; refine at_cut covered ?_; simp [log, terminal, count]

/-- Select the replies belonging to one component field in call order. -/
public def componentCalls (kind : RecordField) (cs : List RecordChunk) : List RecordChunk := cs.filter fun c => c.header.field == kind

/-- Keep every slice covering byte `i`, preserving repeated occurrences. -/
public def covering (i : Nat) (cs : List RecordChunk) : List RecordChunk := BlobRange.covering (·.offset) (·.bytes) i cs

/-- A non-empty contiguous byte sequence for one record component field. -/
public structure Assembled (cs : List RecordChunk) (kind : RecordField) (value : ByteArray) : Prop where
  /-- At least one slice was served for this component field. -/ nonempty : componentCalls kind cs ≠ []
  /-- Concatenating the component slices yields `value`. -/ seq : BlobRange.RangeSequence (fun c : RecordChunk => c.offset) (·.bytes) .empty (componentCalls kind cs) value

/-- Any assembled byte has a unique covering chunk holding that exact byte. -/
public theorem Assembled.byte {cs : List RecordChunk} {kind : RecordField} {value : ByteArray} (assembled : Assembled cs kind value) (i : Nat) (hi : i < value.size) :
    ∃ c ∈ componentCalls kind cs, covering i (componentCalls kind cs) = [c] ∧ c.bytes[i - c.offset]? = some value[i] := by
  obtain ⟨c, mem, cov, _, _, eq⟩ := assembled.seq.byte (Nat.zero_le i) hi; exact ⟨c, mem, cov, by rw [← eq, getElem?_pos value i hi]⟩

private theorem Component.sequence (run : Component r kind prior h a cs k bytes b) :
    cs ≠ [] ∧ (∀ c ∈ cs, c.header.field = kind) ∧ BlobRange.RangeSequence (fun c : RecordChunk => c.offset) (·.bytes) prior.bytes cs bytes := by
  have stepBytes : ∀ {prior next h h1 a w1 c sz}, Step r kind prior next h h1 a w1 c sz → c.header.field = kind ∧ c.offset = prior.bytes.size ∧ next.bytes = prior.bytes ++ c.bytes := by
    intro prior next h h1 a w1 c sz step; obtain ⟨_, _, _, dec, _, _, accepted⟩ := step; obtain ⟨hf, hoff, _⟩ := checked (Qualified.decodeBlobPayload_ok dec).1
    refine ⟨hf, hoff, ?_⟩; unfold Session.accept at accepted; split at accepted
    · cases accepted; dsimp only; split
      · change ByteArray.empty ++ prior.bytes ++ c.bytes = _; simp
      · rfl
    · contradiction
  induction run with
  | done read => obtain ⟨hf, hoff, hb⟩ := stepBytes read; exact ⟨by simp, by simp [hf], hb ▸ .cons hoff .nil⟩
  | more read _ _ ih => obtain ⟨hf, hoff, hb⟩ := stepBytes read; obtain ⟨_, allK, seq⟩ := ih; exact ⟨by simp, by intro d mem; rcases List.mem_cons.mp mem with rfl | m; exacts [hf, allK d m], .cons hoff (hb ▸ seq)⟩

private theorem filter_component {xs ys zs : List RecordChunk} (hx : ∀ c ∈ xs, c.header.field = .source) (hy : ∀ c ∈ ys, c.header.field = .report) (hz : ∀ c ∈ zs, c.header.field = .outcome) :
    componentCalls .source (xs ++ ys ++ zs) = xs ∧ componentCalls .report (xs ++ ys ++ zs) = ys ∧ componentCalls .outcome (xs ++ ys ++ zs) = zs := by
  have fEq : ∀ {l : List RecordChunk} {k0 : RecordField}, (∀ c ∈ l, c.header.field = k0) → componentCalls k0 l = l := fun h => List.filter_eq_self.mpr fun c hc => by simp [h c hc]
  have fNe : ∀ {l : List RecordChunk} {k0 k1 : RecordField}, k0 ≠ k1 → (∀ c ∈ l, c.header.field = k1) → componentCalls k0 l = [] := fun hne h => List.filter_eq_nil_iff.mpr fun c hc => by simp [h c hc, hne.symm]
  simp only [componentCalls, List.filter_append] at *; rw [fEq hx, fEq hy, fEq hz, fNe (by decide) hy, fNe (by decide) hz, fNe (by decide) hx, fNe (by decide) hz, fNe (by decide) hx, fNe (by decide) hy]; simp

/-- A native `Calls` trace assembles non-empty byte sequences for source, report, and any sealed outcome. -/
public theorem Calls.assembled {result : BytesResult} (run : Calls r a cs result b) :
    ∃ first source report outcome, cs.head? = some first ∧ result = recordPage r.attempt r.ordinal first.terminal source report outcome ∧
      Assembled cs .source source ∧ Assembled cs .report report ∧ (first.terminal.isSome → Assembled cs .outcome outcome) := by
  obtain ⟨xs, ys, first, second, source, report, u, v, rx, ry, zs, outcome, path, rfl, rfl⟩ := run
  obtain ⟨nx, hx, sx⟩ := rx.sequence; obtain ⟨ny, hy, sy⟩ := ry.sequence; obtain ⟨head, rest, rfl, init⟩ := rx.initial
  change first.initial = head.terminal at init
  dsimp only [Session.start] at sx sy
  rcases path with ⟨hNone, rfl, rfl, _⟩ | ⟨hSome, last, rz⟩
  · have ⟨fs, fr, _⟩ := filter_component hx hy (by simp : ∀ c ∈ ([] : List RecordChunk), c.header.field = .outcome)
    exact ⟨head, source, report, .empty, rfl, by rw [init], ⟨by rw [fs]; exact nx, by rw [fs]; exact sx⟩, ⟨by rw [fr]; exact ny, by rw [fr]; exact sy⟩, fun hs => by simp [← init, hNone] at hs⟩
  · obtain ⟨nz, hz, sz⟩ := rz.sequence; dsimp only [Session.start] at sz; have ⟨fs, fr, fo⟩ := filter_component hx hy hz
    exact ⟨head, source, report, outcome, rfl, by rw [init], ⟨by rw [fs]; exact nx, by rw [fs]; exact sx⟩, ⟨by rw [fr]; exact ny, by rw [fr]; exact sy⟩, fun _ => ⟨by rw [fo]; exact nz, by rw [fo]; exact sz⟩⟩

end Hydra.Evaluator.Grpc.RecordRange
