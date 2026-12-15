import Batteries.Tactic.OpenPrivate
import HydraFoundation.EST
import HydraEvaluationLaws.ReportRanges.Refinement
import HydraEvaluationRpc.Grpc.Client
import HydraEvaluationRpcLaws.ReportRanges.Serving

/-! Follow the qualified open-page loop from byte zero. Successful client
calls need separate evidence of the serving callback and stored bytes. -/

namespace Hydra.Evaluator.Grpc.OpenSource

open ReportRanges (Session World Returns Trace Supplies)
open PageWire
open private readOpenSource callRead decodeOpenSourceChunk from HydraEvaluationRpc.Grpc.Client
open private OpenSource.body from HydraEvaluationRpcLaws.ReportRanges.Serving

/-- The range reducer treats the snapshot as its header and the source as payload. -/
def fragment (echo : Option String) (c : Journal.OpenSourceChunk) : ReportRanges.Fragment :=
  ⟨echo, ⟨c.attempt, c.nextOrdinal, c.offset, c.sourceSize, c.snapshot, none, c.bytes⟩⟩

local notation "Position" id:max attempt:max ordinal:max =>
  ReportRanges.Request.mk (some (Subtype.val id)) attempt ordinal maxChunkBytes

/-- A successful pull consumes at least one slice. Each continuation
uses the previous call's final IO state and the updated byte count. -/
inductive Pull (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id)
    (attempt : Journal.Attempt) (ordinal budget : Nat) :
    Session (Position id attempt ordinal) → World → Nat → Option String → BytesResult → World → Prop where
  /-- Stop immediately when the accepted bytes reach the advertised size. -/
  | done {prior next : Session (Position id attempt ordinal)} {s t fuel echo c}
      (read : Decoded endpoint deadline id attempt ordinal prior.bytes.size budget s t echo c)
      (accepted : prior.accept (fragment echo c) = some next)
      (complete : next.bytes.size = c.sourceSize) :
      Pull endpoint deadline id attempt ordinal budget prior s (fuel + 1) echo
        (.page ⟨attempt, next.bytes, ordinal, #[], none⟩) t
  /-- A partial prefix requires another successful read at its new offset. -/
  | more {prior next : Session (Position id attempt ordinal)} {s t u fuel echo c final result}
      (read : Decoded endpoint deadline id attempt ordinal prior.bytes.size budget s u echo c)
      (accepted : prior.accept (fragment echo c) = some next)
      (partialRead : next.bytes.size ≠ c.sourceSize)
      (tail : Pull endpoint deadline id attempt ordinal budget next u fuel final result t) :
      Pull endpoint deadline id attempt ordinal budget prior s (fuel + 1) final result t

variable {endpoint : Endpoint} {deadline ordinal budget : Nat} {id : JournalAuthority.Id}
  {attempt : Journal.Attempt} {s t : World} {echo : Option String} {result : BytesResult}
  {absent : _root_.Grpc.Status}

private abbrev Value := Except ReadError (Option String × BytesResult)
private abbrev Cursor (id : JournalAuthority.Id) (attempt : Journal.Attempt) (ordinal : Nat) :=
  Option Value × Session (Position id attempt ordinal)

-- Induct on the finite iteration list independently of the wire callback.
private theorem loopTrace
    {step : Nat → Cursor id attempt ordinal → IO (ForInStep (Cursor id attempt ordinal))}
    {xs : List Nat} {prior last : Session (Position id attempt ordinal)}
    (loop : forIn xs (none, prior) step s = .ok (some (.ok (echo, result)), last) t)
    (one : ∀ n next a b out, step n (none, next) a = .ok out b →
      ∀ ns : List Nat, (match out with
        | .done value => pure value
        | .yield value => forIn ns value step : IO _) b =
          .ok (some (.ok (echo, result)), last) t →
      (∀ cursor v, forIn ns (none, cursor) step v = .ok (some (.ok (echo, result)), last) t →
        Pull endpoint deadline id attempt ordinal budget cursor v ns.length echo result t) →
      Pull endpoint deadline id attempt ordinal budget next a (ns.length + 1) echo result t) :
    Pull endpoint deadline id attempt ordinal budget prior s xs.length echo result t := by
  induction xs generalizing prior s with
  | nil => rw [List.forIn_nil] at loop; cases loop
  | cons n ns ih =>
    rw [List.forIn_cons] at loop
    obtain ⟨out, _, read, rest⟩ := Hydra.EST.bind_ok.mp loop
    exact one _ _ _ _ _ read ns (by cases out <;> exact rest) (fun _ _ h => ih h)

private theorem finished {xs : List Nat}
    {step : Nat → Cursor id attempt ordinal → IO (ForInStep (Cursor id attempt ordinal))}
    {finish : Cursor id attempt ordinal → IO Value}
    (loop : (forIn xs (none, .start _) step >>= finish) s = .ok (.ok (echo, result)) t)
    (done : ∀ pair v, finish pair v = .ok (.ok (echo, result)) t →
      pair.1 = some (.ok (echo, result)) ∧ v = t) :
    ∃ last, forIn xs (none, .start _) step s = .ok (some (.ok (echo, result)), last) t := by
  obtain ⟨⟨x, y⟩, v, run, finish⟩ := Hydra.EST.bind_ok.mp loop
  obtain ⟨rfl, rfl⟩ := done _ _ finish
  exact ⟨y, run⟩

/-- Every successful native reply follows the bounded loop and stops
on its first complete prefix. No delivery premise is needed here. -/
theorem calls
    (ok : Returns (readOpenSource endpoint deadline attempt ordinal (some id) budget absent)
      s (.ok (echo, result)) t) :
    Pull endpoint deadline id attempt ordinal budget (.start _) s [:rangeFuel budget].size echo result t := by
  unfold Returns readOpenSource at ok
  dsimp only at ok
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at ok
  generalize hxs : List.range' _ _ _ = xs at ok
  have size := congrArg List.length hxs.symm
  rw [List.length_range'] at size
  rw [← size]
  have loop := finished ok (by
    rintro ⟨_ | status, prior⟩ v ret <;> cases ret
    exact ⟨rfl, rfl⟩)
  obtain ⟨last, read⟩ := loop
  refine loopTrace read ?_
  intro n prior a b out step ns tail ih
  obtain ⟨answer, u, call, decided⟩ := Hydra.EST.bind_ok.mp step
  rcases answer with failure | ⟨tag, bytes⟩
  · cases failure <;> cases decided <;> cases tail
  dsimp only at decided
  cases decoded : decodeOpenSourceChunk attempt ordinal prior.bytes.size budget bytes with
  | error => rw [decoded] at decided; cases decided; cases tail
  | ok c =>
    rw [decoded] at decided
    have success : Decoded endpoint deadline id attempt ordinal prior.bytes.size budget a u tag c :=
      ⟨bytes, call, decoded⟩
    dsimp only at decided
    rcases accepted : prior.accept (fragment tag c) with _ | next
    · unfold fragment at accepted
      rw [accepted] at decided
      cases decided
      cases tail
    unfold fragment at accepted
    rw [accepted] at decided
    dsimp only at decided
    split at decided
    · rename_i complete
      cases decided
      cases tail
      exact .done success accepted (beq_iff_eq.mp complete)
    · rename_i partialRead
      cases decided
      exact .more success accepted (by simpa using partialRead) (ih _ _ tail)

variable {base : _root_.Grpc.Server} {reader : Journal.OpenSourceChunks}
  {server : JournalAuthority.Id} {serverBudget : Nat} {snapshot source : ByteArray}

/-- Each served slice at this open frontier reflects the protected source.
The returned snapshot identifier alone does not certify any payload byte. -/
def Slices (reader : Journal.OpenSourceChunks) (attempt : Journal.Attempt)
    (ordinal serverBudget : Nat) (snapshot source : ByteArray) : Prop :=
  ∀ offset a c b, Returns (reader attempt ordinal offset maxChunkBytes serverBudget) a (.chunk c) b →
    c.snapshot = snapshot → c.sourceSize = source.size ∧
      c.bytes = source.extract offset (offset + maxChunkBytes)


/-- Any successful suffix has a decoded, full-sized next range (short
only at the advertised end). In particular a refusal or a short reply at
this very IO state cannot be skipped to resume from a later offset. -/
theorem Pull.head {prior : Session (Position id attempt ordinal)} {fuel}
    (pull : Pull endpoint deadline id attempt ordinal budget prior s fuel echo result t) :
    ∃ u tag c next, Decoded endpoint deadline id attempt ordinal prior.bytes.size budget s u tag c ∧
      prior.accept (fragment tag c) = some next ∧
      c.bytes.size = min maxChunkBytes (c.sourceSize - prior.bytes.size) := by
  cases pull with
  | done read accepted _ | more read accepted _ _ =>
    refine ⟨_, _, _, _, read, accepted, ?_⟩
    have valid := (received read).1
    unfold validateOpenSourceChunk at valid
    simp only at valid
    split at valid <;> try cases valid
    split at valid <;> cases valid
    rename_i checks
    simp only [Bool.and_eq_true, beq_iff_eq] at checks
    exact checks.2

/-- Any refusal at the current position precludes a successful suffix.
This includes later calls with an already assembled prefix. -/
theorem refused {prior : Session (Position id attempt ordinal)} {fuel failure u}
    (failed : Returns (callRead endpoint deadline .openSource (some id)
        (OpenSource.body attempt ordinal prior.bytes.size)) s (.error failure) u) :
    ¬ Pull endpoint deadline id attempt ordinal budget prior s fuel echo result t := by
  intro pull
  obtain ⟨_, _, _, _, ⟨_, success, _⟩, _⟩ := pull.head
  cases failed.symm.trans success

private def Pinned (endpoint : Endpoint) (deadline : Nat) (id : JournalAuthority.Id)
    (attempt : Journal.Attempt) (ordinal budget : Nat)
    (prior : Session (Position id attempt ordinal)) (s : World) (pin : ByteArray) : Prop :=
  match prior.header with
  | none => ∀ u tag c, Decoded endpoint deadline id attempt ordinal prior.bytes.size budget s u tag c →
      c.snapshot = pin
  | some h => h.source = pin

private theorem preserved {prior next : Session (Position id attempt ordinal)}
    {u : World} {c : Journal.OpenSourceChunk}
    (pin : Pinned endpoint deadline id attempt ordinal budget prior s snapshot)
    (read : Decoded endpoint deadline id attempt ordinal prior.bytes.size budget s u echo c)
    (accepted : prior.accept (fragment echo c) = some next) :
    c.snapshot = snapshot ∧ Pinned endpoint deadline id attempt ordinal budget next u snapshot := by
  unfold Session.accept at accepted
  split at accepted
  case isFalse => cases accepted
  rename_i valid
  cases accepted
  cases hdr : prior.header with
  | none =>
    simp only [Pinned, hdr] at pin
    have same := pin _ _ _ read
    simp [Pinned, fragment, same]
  | some h =>
    simp only [Pinned, hdr] at pin
    simp [Session.valid, ReportRanges.Header.agrees, hdr, fragment, pin] at valid
    simp [Pinned, pin]
    exact valid.2.2.1.1.symm

private theorem assembled {prior : Session (Position id attempt ordinal)} {fuel fs}
    (paired : Paired endpoint deadline id attempt ordinal budget base reader server serverBudget)
    (stored : Slices reader attempt ordinal serverBudget snapshot source)
    (pull : Pull endpoint deadline id attempt ordinal budget prior s fuel echo result t)
    (fixed : Pinned endpoint deadline id attempt ordinal budget prior s snapshot)
    (trace : Trace _ fs prior) (supplied : ∀ f ∈ fs, Supplies (Position id attempt ordinal) snapshot source f) :
    server = id ∧ echo = some id.val ∧ source.size ≤ budget ∧ source.size ≤ serverBudget ∧
      result = .page ⟨attempt, source, ordinal, #[], none⟩ := by
  induction pull generalizing fs with
  | @done prior next a b _ label c read accepted full =>
    obtain ⟨identity, echoed, _, _, offset, _, clientFit, serverFit, _, _, response⟩ :=
      associated paired read accepted
    obtain ⟨pin, stable⟩ := preserved fixed read accepted
    obtain ⟨length, slice⟩ := stored _ _ _ _ response pin
    have bytes := (trace.step accepted).prefix (source := snapshot) (report := source) (by
      intro f member
      rcases List.mem_cons.mp member with rfl | earlier
      · exact fun _ _ _ => ⟨pin, length, by simpa [fragment, offset] using slice⟩
      · exact supplied _ earlier)
    rw [length] at full clientFit serverFit
    rw [full, ByteArray.extract_zero_size] at bytes
    exact ⟨identity, echoed, clientFit, serverFit, by rw [bytes]⟩
  | more read accepted _ _ ih =>
    obtain ⟨_, _, _, _, offset, _, _, _, _, _, response⟩ := associated paired read accepted
    obtain ⟨pin, stable⟩ := preserved fixed read accepted
    obtain ⟨length, slice⟩ := stored _ _ _ _ response pin
    apply ih stable (trace.step accepted)
    intro f member
    rcases List.mem_cons.mp member with rfl | earlier
    · exact fun _ _ _ => ⟨pin, length, by simpa [fragment, offset] using slice⟩
    · exact supplied _ earlier

/-- The initial callback fixes the snapshot. If slices under that identifier
reflect a single protected source, the native fallback returns exactly that
source with the requested next ordinal, no report rows and no terminal. -/
theorem reconstructed
    (paired : Paired endpoint deadline id attempt ordinal budget base reader server serverBudget)
    (ok : Returns (readOpenSource endpoint deadline attempt ordinal (some id) budget absent)
      s (.ok (echo, result)) t) :
    server = id ∧ ∃ first a b,
      Returns (reader attempt ordinal 0 maxChunkBytes serverBudget) a (.chunk first) b ∧
      first.attempt = attempt ∧ first.nextOrdinal = ordinal ∧ first.offset = 0 ∧
      first.sourceSize ≤ budget ∧ first.sourceSize ≤ serverBudget ∧
      ∀ source, Slices reader attempt ordinal serverBudget first.snapshot source →
        echo = some id.val ∧ source.size ≤ budget ∧ source.size ≤ serverBudget ∧
        result = .page ⟨attempt, source, ordinal, #[], none⟩ := by
  have pull := calls ok
  obtain ⟨_, _, c, _, read, accepted, _⟩ := pull.head
  obtain ⟨identity, _, same, pos, first, _, cf, sf, a, b, response⟩ := associated paired read accepted
  refine ⟨identity, c, a, b, response, same, pos, first, cf, sf, ?_⟩
  intro source stored
  have fixed : Pinned endpoint deadline id attempt ordinal budget (.start _) s c.snapshot := by
    intro u tag other observed
    obtain ⟨_, call, decoded⟩ := read
    obtain ⟨_, again, decoded'⟩ := observed
    cases call.symm.trans again
    cases decoded.symm.trans decoded'
    rfl
  exact (assembled paired stored pull fixed .start (by simp)).2

end Hydra.Evaluator.Grpc.OpenSource
