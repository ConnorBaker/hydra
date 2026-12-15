import HydraWeb.Jobsets.Sharded
import HydraEvaluationLaws.Remote.Poll
import HydraEvaluationLaws.Remote.PageHistory
import HydraFoundation.EST

/-! A relocated listener can confirm one journal page without answering Start.
The deployment must establish physical routing and continuity of the history. -/

namespace Hydra.Web.Jobsets.Sharded

open Hydra.Controller Hydra.Controller.ShardAuthority Hydra.Evaluator
open Hydra.Protocol.EvaluationPages
open Journal (Attempt)

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Reader" => Journal.Reader ByteArray ByteArray ByteArray
local notation "Answer" => Journal.ReadResult ByteArray ByteArray ByteArray
local notation "Result" => Except Grpc.Start.Error Profiles.Opening

variable {reader : Reader} {attempt : Attempt} {source : ByteArray} {s t : Token}

/-- The route must serve the original authority, profile and artifact origin.
The retained assignment must name the exact attempt and attributed bytes. -/
theorem resolved {live : Option ShardConfig.Plan} {worker current : ShardConfig.Worker}
    {identity : JournalBinding.Identity} {input : ParallelEvaluation.Input} {expected : ByteArray}
    (found : resolve live worker identity attempt source = some current)
    (bound : input.profileBindingFrom source = some expected) :
    identity = JournalBinding.Identity.ofAttempt worker.authority attempt worker.originStore
      (Profiles.journalBinding expected input.operation) ∧
    current.authority = worker.authority ∧ current.profile = worker.profile ∧
      current.originStore = worker.originStore := by
  unfold resolve at found
  split at found
  case isFalse => contradiction
  rename_i exact
  cases live with
  | none => contradiction
  | some plan =>
    rw [← input.profileBindingFrom_sound bound]
    exact ⟨beq_iff_eq.mp exact, ShardConfig.Plan.resolve_preserves_producer (live := plan) found⟩

/-- Neither the direct nor the reserved original action runs after a move.
An unsuccessful grant check prevents even the probe. -/
theorem moved (request : Profiles.Request) (binding source : ByteArray)
    (reader : Reader) (guard : IO Unit) (original : IO Result) :
    openJournal true request binding source reader guard original request binding = (do
      guard
      return (← reattach reader request.attempt source).mapError fun cause =>
        .invalidReply s!"Relocated evaluator did not serve the original journal ({repr cause})") := by
  simp [openJournal]

/-- A different request or expected binding aborts before any action. -/
theorem crossed {request supplied : Profiles.Request} {expected binding : ByteArray}
    (different : supplied ≠ request ∨ binding ≠ expected)
    (moved : Bool) (reader : Reader) (guard : IO Unit) (original : IO Result) (s : Token) :
    ∃ message, openJournal moved request expected source reader guard original supplied binding s =
      .ok (.error (.invalidRequest message)) s := by
  have reject : (supplied == request && binding == expected) = false := by
    rcases different with h | h <;> simp [h]
  simp [openJournal, reject]
  exact ⟨_, rfl⟩

/-- A successful moved opening first passes the supplied guard. It has
the same opening evidence as the reader-only probe. -/
theorem moved_success {request supplied : Profiles.Request} {expected binding : ByteArray}
    {guard : IO Unit} {original : IO Result} {opening : Profiles.Opening}
    (run : openJournal true request expected source reader guard original supplied binding s =
      .ok (.ok opening) t) :
    supplied = request ∧ binding = expected ∧
      ∃ u, guard s = .ok () u ∧
        reattach reader request.attempt source u = .ok (.ok opening) t := by
  have exact : supplied = request ∧ binding = expected := by
    by_contra bad
    obtain ⟨_, stop⟩ := crossed (source := source) (not_and_or.mp bad) true reader guard original s
    rw [stop] at run
    cases run
  obtain ⟨rfl, rfl⟩ := exact
  rw [moved] at run
  obtain ⟨_, _, permit, rest⟩ := EST.bind_ok.mp run
  obtain ⟨result, _, read, done⟩ := EST.bind_ok.mp rest
  cases result <;> cases done
  exact ⟨rfl, rfl, _, permit, read⟩

/-- The raw synchronous request and response. Receiving a message does not
by itself establish a valid page. -/
def Exchange (attempt : Attempt) (source : ByteArray) (answer : Answer) : Prop :=
  let request : Payload ByteArray ByteArray ByteArray := .pull attempt 0 1
  ∃ final, (endpointLts ByteArray ByteArray ByteArray).MTr
      ⟨endpoints (.initial attempt source) 1 answer, fun _ _ => request⟩
      [.com .consumer .journal request, .com .journal .consumer (.reply answer)] final ∧
    final.store .consumer () = .reply answer ∧ ∀ role, final.net role = .nil

/-- The actual successful read projects to one accepted session response.
There is no admission receipt, even for a sealed page. -/
theorem observed {opening : Profiles.Opening}
    (run : reattach reader attempt source s = .ok (.ok opening) t) :
    opening = .observed ∧ ∃ page, reader.readPage attempt 0 1 s = .ok (.page page) t ∧
      page.attempt = attempt ∧ page.source = source ∧
      let cursor := Cursor.initial attempt source
      Accepts cursor 1 page ∧ Exchange attempt source (.page page) ∧
      ∃ next, ∃ reply : Message ByteArray (.awaiting cursor 1) next,
        reply.response = some (.page page) := by
  obtain ⟨answer, _, read, done⟩ := EST.bind_ok.mp run
  cases answer with
  | error => cases done
  | ok page =>
    cases done
    let cursor : Cursor ByteArray ByteArray := .initial attempt source
    obtain ⟨_, raw, call, accepts, _⟩ := Remote.Poll.fresh (before := cursor) read
    refine ⟨rfl, raw, call, accepts.sameAttempt, accepts.sameSource, accepts,
      exchange_trace cursor 1 (.page raw), ?_⟩
    by_cases drained : (cursor.advance raw).Drained
    · exact ⟨_, .finish _ _ _ accepts drained, rfl⟩
    · exact ⟨_, .more _ _ _ accepts drained, rfl⟩

/-- A checked rejection retains the actual reply and the exact validator
error. Malformed messages project only to the raw exchange. -/
theorem rejected {cause : Remote.Error}
    (run : reattach reader attempt source s = .ok (.error cause) t) :
    Remote.pollFresh reader attempt source 0 none 1 s = .ok (.error cause) t ∧
      ∃ answer, reader.readPage attempt 0 1 s = .ok answer t ∧ Exchange attempt source answer := by
  obtain ⟨answer, _, read, done⟩ := EST.bind_ok.mp run
  cases answer with
  | ok => cases done
  | error =>
    cases done
    refine ⟨read, ?_⟩
    unfold Remote.pollFresh at read
    simp only [show (1 == (0 : Nat)) = false from rfl, Bool.false_eq_true, ↓reduceIte] at read
    obtain ⟨reply, _, call, result⟩ := EST.bind_ok.mp read
    have same : _ := exchange_trace (Cursor.initial (Outcome := ByteArray) attempt source) 1 reply
    cases reply <;> dsimp only at result
    case page =>
      split at result <;> injection result with _ clock <;> subst clock <;> exact ⟨_, call, same⟩
    all_goals cases result; exact ⟨_, call, same⟩

/-- A known open attempt can answer with no rows and no seal. -/
theorem empty_running
    (read : reader.readPage attempt 0 1 s = .ok (.page ⟨attempt, source, 0, #[], none⟩) t) :
    reattach reader attempt source s = .ok (.ok .observed) t := by
  unfold reattach
  apply EST.bind_ok.mpr
  refine ⟨.ok ⟨attempt, source, 0, #[], none⟩, t, ?_, rfl⟩
  unfold Remote.pollFresh
  simp only [show (1 == (0 : Nat)) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  apply EST.bind_ok.mpr
  refine ⟨_, _, read, ?_⟩
  simp [Remote.validatePage]
  rfl

/-- An unknown attempt yields the unavailable branch of the page session. -/
theorem unknown (read : reader.readPage attempt 0 1 s = .ok .unknown t) :
    reattach reader attempt source s = .ok (.error .unknownAttempt) t ∧
      let cursor : Cursor ByteArray ByteArray := .initial attempt source
      Path ByteArray (.ready cursor) (.unavailable cursor .unknown) := by
  refine ⟨?_, .tail (.single ⟨.pull _ 1 (by decide)⟩) ⟨.unknownAttempt _ _⟩⟩
  unfold reattach
  apply EST.bind_ok.mpr
  refine ⟨.error .unknownAttempt, t, ?_, rfl⟩
  unfold Remote.pollFresh
  simp only [show (1 == (0 : Nat)) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  exact EST.bind_ok.mpr ⟨_, _, read, rfl⟩

/-- A reader exception leaves the original cursor eligible for retry. -/
theorem interrupted {cause : IO.Error}
    (run : reattach reader attempt source s = .error cause t) :
    reader.readPage attempt 0 1 s = .error cause t ∧
      let cursor : Cursor ByteArray ByteArray := .initial attempt source
      Path ByteArray (.ready cursor) (.retry cursor) := by
  refine ⟨?_, .tail (.single ⟨.pull _ 1 (by decide)⟩) ⟨.transportFailure _ _⟩⟩
  rcases EST.bind_error.mp run with pull | ⟨_, _, _, done⟩
  · unfold Remote.pollFresh at pull
    simp only [show (1 == (0 : Nat)) = false from rfl, Bool.false_eq_true, ↓reduceIte] at pull
    rcases EST.bind_error.mp pull with read | ⟨answer, _, _, result⟩
    · exact read
    cases answer <;> try cases result
    dsimp only at result
    split at result <;> cases result
  · cases done

private theorem transfer {u v : Token}
    {replacement : Reader}
    {reply : Answer}
    {result : Except Remote.Error Profiles.Opening}
    (old : reader.readPage attempt 0 1 s = .ok reply t)
    (new : replacement.readPage attempt 0 1 u = .ok reply v)
    (before : ∃ final, reattach reader attempt source s = .ok result final) :
    reattach replacement attempt source u = .ok result v := by
  obtain ⟨_, before⟩ := before
  unfold reattach Remote.pollFresh at before ⊢
  simp only [show (1 == (0 : Nat)) = false from rfl, Bool.false_eq_true, ↓reduceIte] at before ⊢
  obtain ⟨q, z, r, last⟩ := EST.bind_ok.mp before
  obtain ⟨a, y, r', rest⟩ := EST.bind_ok.mp r
  rw [old] at r'
  cases r'
  cases last
  apply EST.bind_ok.mpr
  refine ⟨q, v, ?_, rfl⟩
  apply EST.bind_ok.mpr
  refine ⟨_, v, new, ?_⟩
  cases reply <;> dsimp only at rest ⊢ <;> try split at rest
  all_goals cases rest; first | rfl | (split <;> first | contradiction | rfl)

/-- A replacement supplying the same decoded reply gives the same checked
observation, whether accepted or rejected. Only the initial pull is compared.
The readers can use unrelated worlds and their final states are hidden. -/
theorem same_opening {replacement : Reader} {u v : Token} {reply : Answer}
    (old : reader.readPage attempt 0 1 s = .ok reply t)
    (new : replacement.readPage attempt 0 1 u = .ok reply v)
    (result : Except Remote.Error Profiles.Opening) :
    (∃ final, reattach reader attempt source s = .ok result final) ↔
      ∃ final, reattach replacement attempt source u = .ok result final :=
  ⟨fun before => ⟨v, transfer old new before⟩, fun after => ⟨t, transfer new old after⟩⟩

/-- For the same attempt, source, position and terminal, two journals can
both answer the probe successfully with different first report bytes. -/
theorem distinct_histories (s : Token) :
    let journal := fun bytes => (⟨fun _ _ _ =>
      pure (.page ⟨⟨1, 0⟩, "source".toUTF8, 0, #[⟨0, bytes⟩], some ⟨1, "done".toUTF8⟩⟩)⟩ : Reader)
    ∃ first second, first ≠ second ∧
      reattach (journal first) ⟨1, 0⟩ "source".toUTF8 s = .ok (.ok .observed) s ∧
      reattach (journal second) ⟨1, 0⟩ "source".toUTF8 s = .ok (.ok .observed) s := by
  exact ⟨"a".toUTF8, "b".toUTF8, by decide, rfl, rfl⟩


section History

open Remote.PageHistory
variable {state : Hydra.AuthorityPromotion.State Entry} {opening : Profiles.Opening}

/-- A successful relocated probe returns a page from an extension of the
original protected snapshot, provided the deployed reader serves that lineage.
It reports the marker at this read. Its one-row limit hides any longer suffix. -/
theorem protected_opening {prior : Snapshot}
    (covered : Covered state attempt prior)
    (provider : Probe state reader attempt s)
    (run : reattach reader attempt source s = .ok (.ok opening) t) :
    opening = .observed ∧ source = prior.source ∧
      ∃ page snap, reader.readPage attempt 0 1 s = .ok (.page page) t ∧
        Accepts (.initial attempt source) 1 page ∧ Served state attempt snap ∧
        Extends prior snap ∧ page.terminal = snap.terminal ∧
        page.reports.toList.map (·.report) = snap.rows.take 1 ∧
        (page.reports.isEmpty ↔ snap.rows = []) := by
  obtain ⟨kind, page, call, _, same, accepted, _⟩ := observed run
  obtain ⟨snap, served, bind, rows, marker⟩ := provider _ _ call
  have ext := monotone covered served
  refine ⟨kind, same.symm.trans (bind.trans ext.source), page, snap, call, accepted, served,
    ext, marker, rows, ?_⟩
  have empty := congrArg (fun xs => xs = []) rows
  simpa [List.take_eq_nil_iff] using Iff.of_eq empty

/-- A previously polled byte prefix still occurs in order in the snapshot
behind the moved probe. The calls use independent IO states. The watermark
must cover each cited row. A completed replay with a separately protected
seal determines the entire journal. -/
theorem opening_after_replay
    {first last : Remote.Cursor ByteArray ByteArray ByteArray}
    {initial final : Token} {rows : List (Journal.ReportAt ByteArray)}
    (calls : Remote.Poll.Calls first initial rows last final)
    (protectedRows : ProtectedReplay state first rows)
    (provider : Probe state reader first.attempt s)
    (run : reattach reader first.attempt first.source s = .ok (.ok opening) t) :
    ∃ page snap, reader.readPage first.attempt 0 1 s = .ok (.page page) t ∧
      Served state first.attempt snap ∧ page.terminal = snap.terminal ∧
      page.reports.toList.map (·.report) = snap.rows.take 1 ∧
      last.received.toList <+: snap.rows ∧
      ∀ outcome, last.outcome = some outcome →
        (∃ original, Covered state first.attempt original ∧ original.terminal = last.terminal) →
        last.received.toList = snap.rows ∧ snap.outcome = some outcome := by
  obtain ⟨_, prior, _⟩ := protectedRows.resumed
  obtain ⟨_, _, page, snap, read, _, served, _, terminal, firstRow, _⟩ := protected_opening prior provider run
  exact ⟨page, snap, read, served, terminal, firstRow, (replay_prefix calls protectedRows served).2,
    fun _ done sealAt => replay_complete calls protectedRows done sealAt served⟩

end History


/-- Agreement on an opening probe is directional. A previously unknown row
or seal can appear, but a known seal must match exactly on every page.
At zero, a retained first row also fixes the bytes before decoding. -/
theorem preservesOpening_iff (probe page : Journal.Page ByteArray ByteArray ByteArray) :
    preservesOpening probe page = true ↔
      page.attempt = probe.attempt ∧ page.source = probe.source ∧
      (∀ marker, probe.terminal = some marker → page.terminal = some marker) ∧
      (page.start = 0 → ∀ first, probe.reports[0]? = some first →
        ∃ row, page.reports[0]? = some row ∧ row.ordinal = first.ordinal ∧ row.report = first.report) := by
  simp only [preservesOpening, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, and_assoc]
  cases probe.terminal <;> cases probe.reports[0]? <;> cases page.reports[0]? <;>
    simp [Option.all, Option.any, or_iff_not_imp_left]

/-- A page delivered through the protected settlement guard is the same page
returned by that authority's original reader. The guard has run successfully
on that exact page before the caller can use it. -/
theorem checked_page {id : JournalAuthority.Id} {handle : JournalAuthority.Reader id}
    {check : Journal.Page ByteArray ByteArray ByteArray → IO Unit}
    {start limit : Nat} {page : Journal.Page ByteArray ByteArray ByteArray}
    (run : (handle.checkPages check).reader.readPage attempt start limit s = .ok (.page page) t) :
    ∃ u, handle.reader.readPage attempt start limit s = .ok (.page page) u ∧
      check page u = .ok () t := by
  rw [JournalAuthority.Reader.reader_checkPages] at run
  obtain ⟨answer, u, read, rest⟩ := EST.bind_ok.mp run
  cases answer with
  | unknown | offsetAhead | expired => cases rest
  | page _ =>
    obtain ⟨_, _, accepted, done⟩ := EST.bind_ok.mp rest
    cases done
    exact ⟨u, read, accepted⟩
end Hydra.Web.Jobsets.Sharded
