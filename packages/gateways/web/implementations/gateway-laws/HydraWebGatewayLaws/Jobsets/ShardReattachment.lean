module

public import HydraWeb.Jobsets.Sharded
public import HydraWebGatewayLaws.Jobsets.ShardConfig
public import HydraEvaluationLaws.Remote.Poll
public import HydraEvaluationLaws.Remote.PageHistory
import HydraFoundationProof.WP
import all HydraEvaluationApi.Journal
import all HydraEvaluationApi.Remote
import all HydraWeb.Jobsets.Sharded
import all HydraEvaluationLaws.Remote.Poll
import all Init.Data.ByteArray.Basic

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

private theorem step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u v : Token}
    (hx : (x >>= f) u = .ok b v) : ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
  open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩

private theorem pure_ok_iff {α : Type} (a b : α) (u v : Token) :
    (pure a : IO α) u = .ok b v ↔ a = b ∧ u = v := by
  constructor
  · intro h
    open Hydra.WP Std.WP in set_option experimental.vcgen true in
    apply Triple.of_ok h; vcgen <;> (subst_vars; rfl)
  · rintro ⟨rfl, rfl⟩
    open Hydra.WP Std.WP in set_option experimental.vcgen true in
    exact Triple.ok_of (by vcgen)

private theorem pure_error_false {α : Type} (a : α) (err : IO.Error) (u v : Token) :
    (pure a : IO α) u = .error err v → False := by
  intro h
  open Hydra.WP Std.WP in set_option experimental.vcgen true in
  apply Triple.of_error h; vcgen

/-- The route must serve the original authority, profile and artifact origin.
The retained assignment must name the exact attempt and attributed bytes. -/
public theorem resolved {live : Option ShardConfig.Plan} {worker current : ShardConfig.Worker}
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
public theorem moved (request : Profiles.Request) (binding source : ByteArray)
    (reader : Reader) (guard : IO Unit) (original : IO Result) :
    openJournal true request binding source reader guard original request binding = (do
      guard
      return (← reattach reader request.attempt source).mapError fun cause =>
        .invalidReply s!"Relocated evaluator did not serve the original journal ({repr cause})") := by
  simp only [openJournal, beq_self_eq_true, Bool.and_self, ↓reduceIte, Bool.not_true,
    Bool.false_eq_true, ExceptT.run_bind, ExceptT.run_mk]
  change (ExceptT.lift guard).run >>= _ = _
  rw [ExceptT.run_lift, map_eq_pure_bind, bind_assoc]
  simp only [pure_bind]

/-- A different request or expected binding aborts before any action. -/
public theorem crossed {request supplied : Profiles.Request} {expected binding : ByteArray}
    (different : supplied ≠ request ∨ binding ≠ expected)
    (moved : Bool) (reader : Reader) (guard : IO Unit) (original : IO Result) (s : Token) :
    ∃ message, openJournal moved request expected source reader guard original supplied binding s =
      .ok (.error (.invalidRequest message)) s := by
  have reject : (supplied == request && binding == expected) = false := by
    rcases different with h | h <;> simp [h]
  simp only [openJournal, reject, Bool.false_eq_true, ↓reduceIte, ExceptT.run_bind]
  rw [show (throw (Grpc.Start.Error.invalidRequest "the shard opening differs from its retained attempt") :
    ExceptT Grpc.Start.Error IO Unit).run = pure (.error _) from rfl, pure_bind]
  exact ⟨_, ((pure_ok_iff ..).mpr ⟨rfl, rfl⟩)⟩

/-- A successful moved opening first passes the supplied guard. It has
the same opening evidence as the reader-only probe. -/
public theorem moved_success {request supplied : Profiles.Request} {expected binding : ByteArray}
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
  obtain ⟨_, _, permit, rest⟩ := step run
  obtain ⟨result, _, read, done⟩ := step rest
  cases result <;> obtain ⟨h, rfl⟩ := (pure_ok_iff ..).mp done <;> cases h
  exact ⟨rfl, rfl, _, permit, read⟩

/-- The raw synchronous request and response. Receiving a message does not
by itself establish a valid page. -/
public def Exchange (attempt : Attempt) (source : ByteArray) (answer : Answer) : Prop :=
  let request : Payload ByteArray ByteArray ByteArray := .pull attempt 0 1
  ∃ final, (endpointLts ByteArray ByteArray ByteArray).MTr
      ⟨endpoints (.initial attempt source) 1 answer, fun _ _ => request⟩
      [.com .consumer .journal request,
       .com .journal .consumer (.reply answer : Payload ByteArray ByteArray ByteArray)] final ∧
    final.store .consumer () = .reply answer ∧ ∀ role, final.net role = .nil

/-- The actual successful read projects to one accepted session response.
There is no admission receipt, even for a sealed page. -/
public theorem observed {opening : Profiles.Opening}
    (run : reattach reader attempt source s = .ok (.ok opening) t) :
    opening = .observed ∧ ∃ page, reader.readPage attempt 0 1 s = .ok (.page page) t ∧
      page.attempt = attempt ∧ page.source = source ∧
      let cursor := Cursor.initial attempt source
      Accepts cursor 1 page ∧ Exchange attempt source (.page page) ∧
      ∃ next, ∃ reply : Message ByteArray (.awaiting cursor 1) next,
        reply.response = some (.page page) := by
  obtain ⟨answer, _, read, done⟩ := step run
  cases answer with
  | error => cases ((pure_ok_iff ..).mp done).1
  | ok page =>
    obtain ⟨h, rfl⟩ := (pure_ok_iff ..).mp done
    cases h
    let cursor : Cursor ByteArray ByteArray := .initial attempt source
    obtain ⟨_, raw, call, accepts, _⟩ := Remote.Poll.fresh (before := cursor) read
    refine ⟨rfl, raw, call, accepts.sameAttempt, accepts.sameSource, accepts,
      exchange_trace cursor 1 (.page raw), ?_⟩
    by_cases drained : (cursor.advance raw).Drained
    · exact ⟨_, .finish _ _ _ accepts drained, rfl⟩
    · exact ⟨_, .more _ _ _ accepts drained, rfl⟩

/-- A checked rejection retains the actual reply and the exact validator
error. Malformed messages project only to the raw exchange. -/
public theorem rejected {cause : Remote.Error}
    (run : reattach reader attempt source s = .ok (.error cause) t) :
    Remote.pollFresh reader attempt source 0 none 1 s = .ok (.error cause) t ∧
      ∃ answer, reader.readPage attempt 0 1 s = .ok answer t ∧ Exchange attempt source answer := by
  obtain ⟨answer, _, read, done⟩ := step run
  cases answer with
  | ok => cases ((pure_ok_iff ..).mp done).1
  | error =>
    obtain ⟨h, rfl⟩ := (pure_ok_iff ..).mp done
    cases h
    refine ⟨read, ?_⟩
    unfold Remote.pollFresh at read
    simp only [show (1 == (0 : Nat)) = false from rfl, Bool.false_eq_true, ↓reduceIte] at read
    obtain ⟨reply, _, call, result⟩ := step read
    have same : _ := exchange_trace (Cursor.initial (Outcome := ByteArray) attempt source) 1 reply
    cases reply <;> dsimp only at result
    case page =>
      split at result <;> (obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp result; exact ⟨_, call, same⟩)
    all_goals
      obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp result
      exact ⟨_, call, same⟩

/-- A known open attempt can answer with no rows and no seal. -/
public theorem empty_running
    (read : reader.readPage attempt 0 1 s = .ok (.page ⟨attempt, source, 0, #[], none⟩) t) :
    reattach reader attempt source s = .ok (.ok .observed) t := by
  unfold reattach
  rw [Hydra.WP.EIO.bind_of_ok _ (by
    unfold Remote.pollFresh
    simp only [show (1 == (0 : Nat)) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [Hydra.WP.EIO.bind_of_ok _ read]
    simp only [Remote.validatePage]
    exact (pure_ok_iff ..).mpr ⟨rfl, rfl⟩)]
  exact (pure_ok_iff ..).mpr ⟨rfl, rfl⟩

/-- An unknown attempt yields the unavailable branch of the page session. -/
public theorem unknown (read : reader.readPage attempt 0 1 s = .ok .unknown t) :
    reattach reader attempt source s = .ok (.error .unknownAttempt) t ∧
      let cursor : Cursor ByteArray ByteArray := .initial attempt source
      Path ByteArray (.ready cursor) (.unavailable cursor .unknown) := by
  refine ⟨?_, .tail (.single ⟨.pull _ 1 (by decide)⟩) ⟨.unknownAttempt _ _⟩⟩
  unfold reattach
  rw [Hydra.WP.EIO.bind_of_ok _ (by
    unfold Remote.pollFresh
    simp only [show (1 == (0 : Nat)) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [Hydra.WP.EIO.bind_of_ok _ read]
    exact (pure_ok_iff ..).mpr ⟨rfl, rfl⟩)]
  exact (pure_ok_iff ..).mpr ⟨rfl, rfl⟩

/-- A reader exception leaves the original cursor eligible for retry. -/
public theorem interrupted {cause : IO.Error}
    (run : reattach reader attempt source s = .error cause t) :
    reader.readPage attempt 0 1 s = .error cause t ∧
      let cursor : Cursor ByteArray ByteArray := .initial attempt source
      Path ByteArray (.ready cursor) (.retry cursor) := by
  refine ⟨?_, .tail (.single ⟨.pull _ 1 (by decide)⟩) ⟨.transportFailure _ _⟩⟩
  have step_err {α β : Type} {x : IO α} {f : α → IO β} {err : IO.Error} {u v : Token}
      (hx : (x >>= f) u = .error err v) :
      x u = .error err v ∨ ∃ a w, x u = .ok a w ∧ f a w = .error err v := by
    open Hydra.WP Std.WP in set_option experimental.vcgen true in
    apply Triple.of_error hx; vcgen
    · right; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
    · left; subst_vars; exact ‹x u = _›
  rcases step_err run with pull | ⟨_, _, _, done⟩
  · unfold Remote.pollFresh at pull
    simp only [show (1 == (0 : Nat)) = false from rfl, Bool.false_eq_true, ↓reduceIte] at pull
    rcases step_err pull with read | ⟨answer, _, _, result⟩
    · exact read
    cases answer <;> try exact (pure_error_false _ _ _ _ result).elim
    dsimp only at result
    split at result <;> exact (pure_error_false _ _ _ _ result).elim
  · exact (pure_error_false _ _ _ _ done).elim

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
  obtain ⟨q, z, r, last⟩ := step before
  obtain ⟨a, y, r', rest⟩ := step r
  rw [old] at r'
  obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj r'
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp last
  simp only [bind_assoc]
  rw [Hydra.WP.EIO.bind_of_ok _ new]
  cases reply <;> dsimp only at rest ⊢
  case page =>
    split at rest <;> simp only [*, Bool.false_eq_true, ↓reduceIte] <;>
      (obtain ⟨hq, _⟩ := (pure_ok_iff ..).mp rest
       simp only [pure_bind]
       rw [hq]
       exact (pure_ok_iff ..).mpr ⟨rfl, rfl⟩)
  all_goals
    obtain ⟨hq, _⟩ := (pure_ok_iff ..).mp rest
    rw [Hydra.WP.EIO.bind_of_ok _ ((pure_ok_iff ..).mpr ⟨hq, rfl⟩)]
    exact (pure_ok_iff ..).mpr ⟨rfl, rfl⟩

/-- A replacement supplying the same decoded reply gives the same checked
observation, whether accepted or rejected. Only the initial pull is compared.
The readers can use unrelated worlds and their final states are hidden. -/
public theorem same_opening {replacement : Reader} {u v : Token} {reply : Answer}
    (old : reader.readPage attempt 0 1 s = .ok reply t)
    (new : replacement.readPage attempt 0 1 u = .ok reply v)
    (result : Except Remote.Error Profiles.Opening) :
    (∃ final, reattach reader attempt source s = .ok result final) ↔
      ∃ final, reattach replacement attempt source u = .ok result final :=
  ⟨fun before => ⟨v, transfer old new before⟩, fun after => ⟨t, transfer new old after⟩⟩

/-- For the same attempt, source, position and terminal, two journals can
both answer the probe successfully with different first report bytes. -/
public theorem distinct_histories (s : Token) :
    let journal := fun bytes => (⟨fun _ _ _ =>
      pure (.page ⟨⟨1, 0⟩, "source".toUTF8, 0, #[⟨0, bytes⟩], some ⟨1, "done".toUTF8⟩⟩)⟩ : Reader)
    ∃ first second, first ≠ second ∧
      reattach (journal first) ⟨1, 0⟩ "source".toUTF8 s = .ok (.ok .observed) s ∧
      reattach (journal second) ⟨1, 0⟩ "source".toUTF8 s = .ok (.ok .observed) s := by
  refine ⟨"a".toUTF8, "b".toUTF8, by decide, ?_, ?_⟩ <;>
    (unfold reattach Remote.pollFresh
     simp only [show (1 == (0 : Nat)) = false from rfl, Bool.false_eq_true, ↓reduceIte, Remote.validatePage, bind_assoc]
     erw [Hydra.WP.EIO.bind_of_ok _ ((pure_ok_iff ..).mpr ⟨rfl, rfl⟩)]
     erw [Hydra.WP.EIO.bind_of_ok _ ((pure_ok_iff ..).mpr ⟨rfl, rfl⟩)]
     exact (pure_ok_iff ..).mpr ⟨rfl, rfl⟩)


section History

open Remote.PageHistory
variable {state : Hydra.AuthorityPromotion.State Entry} {opening : Profiles.Opening}

/-- A successful relocated probe returns a page from an extension of the
original protected snapshot, provided the deployed reader serves that lineage.
It reports the marker at this read. Its one-row limit hides any longer suffix. -/
public theorem protected_opening {prior : Snapshot}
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
public theorem opening_after_replay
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
public theorem preservesOpening_iff (probe page : Journal.Page ByteArray ByteArray ByteArray) :
    preservesOpening probe page = true ↔
      page.attempt = probe.attempt ∧ page.source = probe.source ∧
      (∀ marker, probe.terminal = some marker → page.terminal = some marker) ∧
      (page.start = 0 → ∀ first, probe.reports[0]? = some first →
        ∃ row, page.reports[0]? = some row ∧ row.ordinal = first.ordinal ∧ row.report = first.report) := by
  simp only [preservesOpening, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, and_assoc,
    Option.all_eq_true, Option.any_eq_true, decide_eq_true_eq, beq_iff_eq, or_iff_not_imp_left, not_not]

/-- A page delivered through the protected settlement guard is the same page
returned by that authority's original reader. The guard has run successfully
on that exact page before the caller can use it. -/
public theorem checked_page {id : JournalAuthority.Id} {handle : JournalAuthority.Reader id}
    {check : Journal.Page ByteArray ByteArray ByteArray → IO Unit}
    {start limit : Nat} {page : Journal.Page ByteArray ByteArray ByteArray}
    (run : (handle.checkPages check).reader.readPage attempt start limit s = .ok (.page page) t) :
    ∃ u, handle.reader.readPage attempt start limit s = .ok (.page page) u ∧
      check page u = .ok () t := by
  rw [JournalAuthority.Reader.reader_checkPages] at run
  obtain ⟨answer, u, read, rest⟩ := step run
  cases answer with
  | unknown | offsetAhead | expired => cases ((pure_ok_iff ..).mp rest).1
  | page _ =>
    obtain ⟨_, _, accepted, done⟩ := step rest
    obtain ⟨h, rfl⟩ := (pure_ok_iff ..).mp done
    cases h
    exact ⟨u, read, accepted⟩
end Hydra.Web.Jobsets.Sharded
