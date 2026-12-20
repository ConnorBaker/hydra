module

public import HydraRegistryShardSQLite.IetsRun
public import HydraEvaluationLaws.Remote.PageHistory
import all HydraEvaluation.IetsJournal.Reader
import Batteries.Lean.LawfulMonad
import Init.Internal.Order.While
import all HydraEvaluationApi.Journal
import all HydraEvaluationApi.Remote
import all HydraRegistryShardSQLite.IetsRun
import all HydraRegistryShards.ShardAuthority.Materialize
import all HydraEvaluationShards.ParallelEvaluation
public import HydraFoundationProof.WP
import all HydraRegistryShardSQLite.Registry
import all HydraRegistryShardSQLite.Sealing
import all HydraRegistryShardSQLite.ReplayCheckpoint
import all HydraRegistryShardSQLite.IetsCoverage
public import HydraEvaluationLaws.Execution.DistributedEvaluation
public import HydraEvaluationLaws.ShardAuthority.Positive
public import HydraRegistryShardSQLiteLaws.ShardAuthority.IetsCoverage
public import HydraRegistryShardSQLiteLaws.ShardAuthority.Sealing
import all HydraRegistryShardSQLiteLaws.ShardAuthority.Sealing

/-!
# Common interpretation of finite Iets report families

A settled replay can justify a first citation from a different assignment.
The shared interpretation comes from a law on the permitted results.
Local validity alone does not impose that law.
-/

namespace Hydra.Controller.ShardAuthority.Refinement

open Hydra.Evaluator Hydra.Evaluation
open Hydra.WP (World)
open scoped Hydra.WP

private theorem throw_seq_absurd {ρ ε α β : Type} {r : ρ} {e : ε} {k : ReaderT ρ (ExceptT ε IO) β}
    {s y : World} {b : β} (h : (((throw e : ReaderT ρ (ExceptT ε IO) α) *> k).run r).run s = .ok (.ok b) y) :
    False := by
  obtain ⟨_, he⟩ := Hydra.WP.ReaderT.exceptT_throw_bind_error h; cases he
private theorem optionT_readerT_guard_bind_some {ρ β : Type} {r : ρ} {p : Prop} [Decidable p]
    {k : Unit → OptionT (ReaderT ρ IO) β} {b : β} {s t : World}
    (h : ((guard p : OptionT (ReaderT ρ IO) Unit) >>= k).run.run r s = .ok (some b) t) :
    p ∧ (k ()).run.run r s = .ok (some b) t := by
  rw [Hydra.WP.OptionT.run_bind, Hydra.WP.ReaderT.run_bind] at h; dsimp only [guard] at h
  split at h
  · rw [Hydra.WP.OptionT.run_pure, Hydra.WP.ReaderT.run_pure, pure_bind] at h; dsimp only at h; exact ⟨‹_›, h⟩
  · rw [Hydra.WP.OptionT.run_failure, Hydra.WP.ReaderT.run_pure, pure_bind] at h; dsimp only at h; cases (Hydra.WP.EIO.pure_ok h).1
private theorem optionT_readerT_io_bind_some {ρ α β : Type} {r : ρ} {x : IO α}
    {k : α → OptionT (ReaderT ρ IO) β} {b : β} {s t : World}
    (h : ((liftM x : OptionT (ReaderT ρ IO) α) >>= k).run.run r s = .ok (some b) t) :
    ∃ a u, x s = .ok a u ∧ (k a).run.run r u = .ok (some b) t := by
  rw [Hydra.WP.OptionT.run_bind, Hydra.WP.ReaderT.run_bind, Hydra.WP.OptionT.readerT_monadLift_io_run] at h
  obtain ⟨_ | a, u, hx, hk⟩ := Hydra.WP.EIO.bind_ok h <;> try cases (Hydra.WP.EIO.pure_ok hk).1
  obtain ⟨a', v, ha, hp⟩ := Hydra.WP.EIO.bind_ok hx; obtain ⟨h1, rfl⟩ := Hydra.WP.EIO.pure_ok hp; cases h1; exact ⟨a, v, ha, hk⟩
private theorem optionT_readerT_lift_bind_some {ρ α β : Type} {r : ρ} {x : IO α}
    {k : α → OptionT (ReaderT ρ IO) β} {b : β} {s t : World}
    (h : (OptionT.lift (liftM x : ReaderT ρ IO α) >>= k).run.run r s = .ok (some b) t) :
    ∃ a u, x s = .ok a u ∧ (k a).run.run r u = .ok (some b) t := by
  change ((liftM x : OptionT (ReaderT ρ IO) α) >>= k).run.run r s = .ok (some b) t at h; exact optionT_readerT_io_bind_some h
open Hydra.Evaluator Hydra.Evaluation
open IetsCoverage (Manifest)
open IetsRun (Config)
open Sealing (Observation ChildReplay)
variable {E : Type} {c : Config E}

/-- Retain normalized job facts, without their physical origin. -/
public abbrev Answer := List String → Outcome String Iets.Diagnostic

/-- Permitted answers for one accepted input, snapshot and context. -/
public abbrev Semantics := ParallelEvaluation.Input → Set Answer

/-- Compare positives without requiring diagnostic equality. -/
public def Preserves (left right : Answer) : Prop :=
  ∀ name fact, left name = .present fact → right name = .present fact

/-- A validated prefix or replay, independently read from an assigned journal. -/
public structure JournalView (config : Config E) where
  scope : SQLite.Obligation
  chunk : Fin config.geometry.count
  worker : IetsRun.Worker
  assignment : SQLite.Assignment
  cursor : ParallelEvaluation.Cursor

/-- Match the configured producer and exact cursor binding. The caller must
authenticate the route and establish authority at admission. -/
public def JournalView.Bound (view : JournalView c) : Prop :=
  let producer := ParallelEvaluation.attributionFor c.input view.chunk view.worker.attempt
    view.worker.profile view.worker.authority view.worker.originStore
  c.input.invocation = c.parent.id ∧ c.chunkFor view.scope = some view.chunk ∧
    view.assignment.worker = Materialize.workerIdentity producer ∧
    view.cursor.attempt = producer.attempt ∧ view.cursor.source = producer.binding

/-- The actual replay projection at a physical ordinal. -/
public def JournalView.Emits (view : JournalView c) (ordinal : Nat)
    (name : List String) (fact : String) : Prop :=
  ∃ row ∈ view.cursor.received[ordinal]?,
    row.report?.bind (Materialize.positiveProjection ∘ Prod.fst) = some (name, fact)

/-- Owner check and local evaluator premise. Each prefix can independently
choose a permitted answer explaining all of its positives. -/
public def JournalView.Sound (view : JournalView c) (allowed : Semantics) : Prop :=
  view.Bound ∧ ∃ reference ∈ allowed c.input,
    ∀ i name fact, view.Emits i name fact →
      c.geometry.owner name = view.chunk ∧ reference name = .present fact

/-- Exact citation including the historical assignment. -/
public def JournalView.Cites (view : JournalView c) (report : SQLite.Report) : Prop :=
  report.parent = c.parent ∧ report.shard = view.scope.id ∧
    report.assignment = view.assignment ∧ view.Emits report.ordinal report.name report.fact

public def ReportChecked (config : Config E) (scope : SQLite.Obligation) (report : SQLite.Report)
    (s t : World) : Prop :=
  Materialize.checkReport config.reader scope report s = .ok true t

variable {scope : SQLite.Obligation} {r : SQLite.Report} {s t : World}

private theorem route_fields {assignment : SQLite.Assignment} {route : IetsRun.Route c.geometry}
    (found : c.route scope assignment = .ok route) :
    c.chunkFor scope = some route.chunk ∧ JournalBinding.Identity.parse assignment.worker = .ok route.identity ∧
    Materialize.workerIdentity route.origin = assignment.worker ∧ route.worker.authority = route.identity.authority ∧
    route.worker.attempt = route.identity.producerAttempt ∧ route.worker.originStore = route.identity.originStore ∧
    route.origin = ParallelEvaluation.attributionFor c.input route.chunk route.worker.attempt
      route.worker.profile route.worker.authority route.worker.originStore := by
  simp only [IetsRun.Config.route, bind, Except.bind] at found; repeat split at found <;> try contradiction
  cases found; exact ⟨by assumption, by assumption, beq_iff_eq.mp (by assumption), rfl, rfl, rfl, rfl⟩
section
open ReplayCheckpoint

/-- The actual checkpoint lookup for the marker and ordinal-zero projection
of this page returned an in-range cursor. This may be the default zero
when the checkpoint row is absent. -/
public def CheckpointLoad (store : Store) (request : Request)
    (positives : Array SQLite.Report) (count : Nat) (outcome : String) (u : World) : Prop :=
  ∃ start v,
    load store ⟨request, count, outcome⟩ positives u = .ok (some start) v ∧ start ≤ count

private theorem bound_page {Event Outcome : Type} {reader : Journal.Reader ByteArray Event Outcome}
    {attempt : Journal.Attempt} {source : ByteArray} {start limit : Nat}
    {page : Journal.Page ByteArray Event Outcome} {terminal : Journal.Terminal Outcome}
    (checked : readBound reader attempt source start limit s = .ok (some page) t) (closed : page.terminal = some terminal) :
    reader.readPage attempt start limit s = .ok (.page page) t ∧ page.attempt = attempt ∧
    page.source = source ∧ page.start = start ∧ page.reports.size ≤ limit ∧
    (decide (start + page.reports.size ≤ terminal.reportCount) && (start == terminal.reportCount || !page.reports.isEmpty)) = true ∧
    (page.reports.zipIdx.all fun (row, i) => row.ordinal == start + i) = true := by
  unfold readBound at checked; obtain ⟨answer, u, read, valid⟩ := Hydra.WP.EIO.bind_ok checked; cases answer <;> try cases (Hydra.WP.EIO.pure_ok valid).1
  rename_i observed; dsimp only at valid; split at valid <;> try cases (Hydra.WP.EIO.pure_ok valid).1
  rename_i header; cases term : observed.terminal <;> rw [term] at valid <;> try cases (Hydra.WP.EIO.pure_ok valid).1
  dsimp only at valid; split at valid <;> try cases (Hydra.WP.EIO.pure_ok valid).1
  rename_i bound; split at valid <;> try (cases (Hydra.WP.EIO.pure_ok valid).1; done)
  rename_i seq; obtain ⟨hv, rfl⟩ := Hydra.WP.EIO.pure_ok valid; cases hv; cases term.symm.trans closed
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at header; exact ⟨read, header.1.1.1, header.1.1.2, header.1.2, header.2, bound, seq⟩
private theorem probe {Event Outcome : Type} {reader : Journal.Reader ByteArray Event Outcome}
    {attempt : Journal.Attempt} {source : ByteArray} {page : Journal.Page ByteArray Event Outcome}
    {terminal : Journal.Terminal Outcome} (closed : page.terminal = some terminal)
    (ok : readBound reader attempt source 0 1 s = .ok (some page) t) :
    reader.readPage attempt 0 1 s = .ok (.page page) t ∧ page.attempt = attempt ∧ page.source = source ∧ page.start = 0 ∧
      ((terminal.reportCount = 0 ∧ page.reports = #[]) ∨ (0 < terminal.reportCount ∧ ∃ row, page.reports = #[⟨0, row⟩])) := by
  obtain ⟨read, child, input, zero, size, bound, seq⟩ := bound_page ok closed; refine ⟨read, child, input, zero, ?_⟩; generalize eq : page.reports = arr at seq bound size
  rcases arr with ⟨_ | ⟨⟨ordinal, row⟩, _ | rest⟩⟩
  · simp at bound; exact .inl ⟨bound.symm, rfl⟩
  · simp at bound seq; exact .inr ⟨bound, row, by rw [seq]⟩
  · simp at size

/-- A resumed page passed the installed row inspector, and the store's
compare-and-advance call returned true for its projected positives. -/
public def PageAdvance {Event Outcome : Type} (store : Store) (request : Request)
    (count : Nat) (outcome : String) (inspect : Event → Option (Option (List String × String)))
    (page : Journal.Page ByteArray Event Outcome) (u v : World) : Prop :=
  ∃ positives, checkedPositives request inspect page = some positives ∧
    advance store ⟨request, count, outcome⟩ page.start (page.start + page.reports.size)
      positives u = .ok true v

/-- A finite suffix of actual page reads and acknowledged checkpoint
advances, stopping at the terminal count. -/
public inductive ReplayPages {Event Outcome : Type}
    (store : Store) (request : Request) (reader : Journal.Reader ByteArray Event Outcome)
    (attempt : Journal.Attempt) (source : ByteArray) (count : Nat) (outcome : String)
    (marker : Outcome → Option String) (inspect : Event → Option (Option (List String × String)))
    (limit : Nat) : Nat → World → World → Prop where
  /-- At the terminal count there is no further page read or advance. -/
  | done {s : World} : ReplayPages store request reader attempt source count outcome marker inspect
      limit count s s
  /-- Read a nonempty contiguous page, reconcile its positives and continue at the next ordinal. -/
  | page {start : Nat} {s u v t : World} {page : Journal.Page ByteArray Event Outcome}
      {terminal : Journal.Terminal Outcome}
      (read : reader.readPage attempt start (min limit (count - start)) s = .ok (.page page) u)
      (producer : page.attempt = attempt) (input : page.source = source) (offset : page.start = start)
      (progress : 0 < page.reports.size) (bounded : page.reports.size ≤ min limit (count - start))
      (ordinals : (page.reports.zipIdx.all fun (row, i) => row.ordinal == start + i) = true)
      (closed : page.terminal = some terminal) (size : terminal.reportCount = count)
      (same : marker terminal.outcome = some outcome)
      (advanced : PageAdvance store request count outcome inspect page u v)
      (tail : ReplayPages store request reader attempt source count outcome marker inspect
        limit (start + page.reports.size) v t) :
      ReplayPages store request reader attempt source count outcome marker inspect limit start s t

/-- A resumed page with a misplaced report cannot contribute to a verified
suffix, even when its payload and marker would pass inspection. -/
public theorem ReplayPages.reject_misnumbered {Event Outcome : Type}
    {store : Store} {request : Request} {reader : Journal.Reader ByteArray Event Outcome}
    {attempt : Journal.Attempt} {source : ByteArray} {count limit start : Nat} {outcome : String}
    {marker : Outcome → Option String} {inspect : Event → Option (Option (List String × String))}
    {page : Journal.Page ByteArray Event Outcome} {u : World}
    (pending : start < count)
    (read : reader.readPage attempt start (min limit (count - start)) s = .ok (.page page) u)
    (wrong : (page.reports.zipIdx.all fun (row, i) => row.ordinal == start + i) = false) :
    ¬ ReplayPages store request reader attempt source count outcome marker inspect limit start s t := by
  intro pages; cases pages with
  | done => exact Nat.lt_irrefl _ pending
  | page actual _ _ _ _ _ ordinals => cases read.symm.trans actual; exact Bool.false_ne_true (wrong.symm.trans ordinals)

/-- The probe lookup returned this particular cursor and state. -/
public def CursorLoaded (store : Store) (request : Request) (count : Nat) (outcome : String)
    (probe : Array SQLite.Report) (start : Nat) (s u : World) : Prop :=
  load store ⟨request, count, outcome⟩ probe s = .ok (some start) u

/-- The final checkpoint query returned this witness. -/
public def WitnessReturned (store : Store) (request : Request) (count : Nat) (outcome : String)
    (witness : Verified) (v t : World) : Prop :=
  ReplayCheckpoint.completed store ⟨request, count, outcome⟩ v = .ok (.verified witness) t

/-- Exact bounds and state transitions of one verified pass on a nonempty journal. -/
@[expose] public def VerifiedSuffix {Event Outcome : Type} (store : Store) (request : Request)
    (reader : Journal.Reader ByteArray Event Outcome) (attempt : Journal.Attempt) (source : ByteArray)
    (count : Nat) (outcome : String) (marker : Outcome → Option String)
    (inspect : Event → Option (Option (List String × String))) (limit budget : Nat)
    (probe : Array SQLite.Report) (witness : Verified) (s t : World) : Prop :=
  ∃ start u v,
    CursorLoaded store request count outcome probe start s u ∧
    start ≤ count ∧ count ≤ start + budget ∧
    ReplayPages store request reader attempt source count outcome marker inspect limit start u v ∧
    WitnessReturned store request count outcome witness v t ∧
    witness.request = request ∧ witness.count = count

/-- An empty journal still requires an acknowledged compare-and-advance
at zero between the cursor lookup and the final witness query. -/
public def EmptyPass (store : Store) (request : Request) (outcome : String)
    (witness : Verified) (s t : World) : Prop :=
  ∃ u v, CursorLoaded store request 0 outcome #[] 0 s u ∧
    advance store ⟨request, 0, outcome⟩ 0 0 #[] u = .ok true v ∧
    WitnessReturned store request 0 outcome witness v t ∧
    witness.request = request ∧ witness.count = 0

private theorem returned_fields {store : Store} {request : Request} {count : Nat} {outcome : String}
    {witness : Verified} (complete : WitnessReturned store request count outcome witness s t) :
    witness.request = request ∧ witness.count = count := by
  unfold WitnessReturned ReplayCheckpoint.completed at complete
  obtain ⟨_, _, _, done⟩ := Hydra.WP.EIO.bind_ok complete; split at done <;> try cases (Hydra.WP.EIO.pure_ok done).1
  obtain ⟨_, _, _, returned⟩ := Hydra.WP.EIO.bind_ok done
  obtain ⟨hr, _⟩ := Hydra.WP.EIO.pure_ok returned; cases hr; exact ⟨rfl, rfl⟩

/-- Pausing and verification both require a fresh first-page check,
including when a retained cursor has already reached the terminal count. -/
public theorem checkpoint_probe {Event Outcome : Type}
    {store : Store} {request : Request} {pageLimit budget : Nat} {result : ReplayCheckpoint.Result}
    {resolve : JournalBinding.Identity → IO (Option (Journal.Reader ByteArray Event Outcome))}
    {marker : Outcome → Option String} {inspect : Event → Option (Option (List String × String))}
    (run : store.verify request resolve marker inspect pageLimit budget s = .ok result t)
    (available : result ≠ .unavailable) :
    (∃ covered evidence children, request.settlement =
      .settle request.obligation.id request.assignment covered evidence children) ∧
    0 < pageLimit ∧ ∃ identity source reader page terminal outcome positives u v,
      JournalBinding.Identity.parse request.assignment.worker = .ok identity ∧
      identity.source = some source ∧ resolve identity s = .ok (some reader) u ∧
      reader.readPage identity.producerAttempt 0 1 u = .ok (.page page) v ∧
      page.attempt = identity.producerAttempt ∧ page.source = source ∧ page.start = 0 ∧
      page.terminal = some terminal ∧ marker terminal.outcome = some outcome ∧
      ((terminal.reportCount = 0 ∧ page.reports = #[] ∧ positives = #[]) ∨
       (0 < terminal.reportCount ∧ ∃ row job, page.reports = #[⟨0, row⟩] ∧
         inspect row = some job ∧ positives = (job.map fun (name, fact) =>
           ⟨request.parent, request.obligation.id, request.assignment, 0, name, fact⟩).toArray)) ∧
      CheckpointLoad store request positives terminal.reportCount outcome v ∧
      (∀ witness, result = .verified witness → terminal.reportCount = 0 →
        EmptyPass store request outcome witness v t) ∧
      ∀ witness, result = .verified witness → 0 < terminal.reportCount →
        VerifiedSuffix store request reader identity.producerAttempt source terminal.reportCount
          outcome marker inspect pageLimit budget positives witness v t := by
  have reject {v : World} (eq : (pure .unavailable : IO ReplayCheckpoint.Result) v = .ok result t) : False := available (Hydra.WP.EIO.pure_ok eq).1.symm
  unfold Store.verify at run; cases settlement : request.settlement <;> rw [settlement] at run <;> try exact (reject run).elim
  rename_i shard assignment covered evidence children; dsimp only at run; split at run <;> try exact (reject run).elim
  rename_i checks; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at checks; obtain ⟨⟨hs, ha⟩, positive⟩ := checks; refine ⟨⟨covered, evidence, children, by rw [← hs, ← ha]⟩, positive, ?_⟩
  cases parsed : JournalBinding.Identity.parse request.assignment.worker <;> rw [parsed] at run <;> try exact (reject run).elim
  rename_i identity; dsimp only at run; cases src : identity.source <;> rw [src] at run <;> try exact (reject run).elim
  rename_i source; dsimp only at run; obtain ⟨reader?, u, lookup, read⟩ := Hydra.WP.EIO.bind_ok run; rcases reader? with _ | reader <;> try exact (reject read).elim
  dsimp only at read; obtain ⟨page?, v, checked, resume⟩ := Hydra.WP.EIO.bind_ok read; rcases page? with _ | page <;> try exact (reject resume).elim
  dsimp only at resume; cases closed : page.terminal <;> rw [closed] at resume <;> try exact (reject resume).elim
  rename_i terminal; dsimp only at resume; cases marked : marker terminal.outcome <;> rw [marked] at resume <;> try exact (reject resume).elim
  rename_i outcome; dsimp only at resume; cases projected : checkedPositives request inspect page <;> rw [projected] at resume <;> try exact (reject resume).elim
  dsimp only at resume; obtain ⟨start?, w, loaded, rest⟩ := Hydra.WP.EIO.bind_ok resume; rcases start? with _ | start <;> try exact (reject rest).elim
  dsimp only at rest; split at rest <;> try exact (reject rest).elim
  rename_i le; obtain ⟨observed, child, input, zero, shape⟩ := probe closed checked
  refine ⟨identity, source, reader, page, terminal, outcome, _, u, v, rfl, src, lookup, observed, child, input, zero, closed, marked, ?_, ⟨_, _, loaded, le⟩, ?_⟩
  · unfold checkedPositives at projected; rcases shape with ⟨empty, rows⟩ | ⟨positive, row, rows⟩
    · simp [rows] at projected; exact .inl ⟨empty, rows, projected⟩
    · rw [rows] at projected; cases job : inspect row with
      | none => simp [job] at projected
      | some res => refine .inr ⟨positive, row, res, rows, job, ?_⟩; cases res <;> simp [job] at projected <;> subst_vars <;> rfl
  constructor
  · rintro witness rfl empty; have : start = 0 := by omega
    subst start; rcases shape with ⟨_, rows⟩ | ⟨_, _⟩
    · unfold checkedPositives at projected; simp [rows] at projected; rw [empty, projected] at loaded; simp only [empty, BEq.rfl, ↓reduceIte] at rest
      obtain ⟨ok, finish, advanced, done⟩ := Hydra.WP.EIO.bind_ok rest; cases ok <;> try cases (Hydra.WP.EIO.pure_ok done).1
      exact ⟨_, _, loaded, advanced, done, returned_fields done⟩
    · omega
  rintro witness rfl nonempty; simp only [beq_iff_eq, Nat.ne_of_gt nonempty, ↓reduceIte] at rest
  obtain ⟨acc, finish, loop, final⟩ := Hydra.WP.EIO.bind_ok rest; change Lean.Loop.forIn (m := IO) _ _ _ _ = _ at loop
  generalize hstop : min terminal.reportCount (start + budget) = stop at loop; have hi : stop ≤ terminal.reportCount := hstop ▸ min_le_left _ _; have lo : start ≤ stop := (by omega)
  refine ⟨start, w, finish, loaded, le, ?_⟩
  suffices stop = terminal.reportCount ∧ ReplayPages store request reader identity.producerAttempt source terminal.reportCount outcome marker inspect pageLimit start w finish ∧ ReplayCheckpoint.completed store ⟨request, terminal.reportCount, outcome⟩ finish = .ok (.verified witness) t by
    obtain ⟨eq, pages, complete⟩ := this; exact ⟨by omega, pages, complete, returned_fields complete⟩
  clear hstop loaded le resume rest; induction fuel : stop - start using Nat.strong_induction_on generalizing start w with
  | ind n ih =>
    erw [Lean.Loop.forIn_eq_of_monadTail] at loop; obtain ⟨step, x, body, tail⟩ := Hydra.WP.EIO.bind_ok loop; dsimp only at body
    split at body
    case isFalse =>
      obtain ⟨hb, rfl⟩ := Hydra.WP.EIO.pure_ok body; cases hb; dsimp only at tail; obtain ⟨ht, rfl⟩ := Hydra.WP.EIO.pure_ok tail; cases ht; dsimp only at final
      split at final <;> try cases (Hydra.WP.EIO.pure_ok final).1
      subst start; exact ⟨by omega, .done, final⟩
    rename_i more; obtain ⟨next?, z, observedPage, after⟩ := Hydra.WP.EIO.bind_ok body
    rcases next? with _ | next <;> try (obtain ⟨ha, rfl⟩ := Hydra.WP.EIO.pure_ok after; cases ha; dsimp only at tail; obtain ⟨ht, rfl⟩ := Hydra.WP.EIO.pure_ok tail; cases ht; dsimp only at final; cases (Hydra.WP.EIO.pure_ok final).1)
    dsimp only at after; cases term : next.terminal <;> rw [term] at after <;> try (obtain ⟨ha, rfl⟩ := Hydra.WP.EIO.pure_ok after; cases ha; dsimp only at tail; obtain ⟨ht, rfl⟩ := Hydra.WP.EIO.pure_ok tail; cases ht; dsimp only at final; cases (Hydra.WP.EIO.pure_ok final).1)
    rename_i last; dsimp only at after; split at after <;> try (obtain ⟨ha, rfl⟩ := Hydra.WP.EIO.pure_ok after; cases ha; dsimp only at tail; obtain ⟨ht, rfl⟩ := Hydra.WP.EIO.pure_ok tail; cases ht; dsimp only at final; cases (Hydra.WP.EIO.pure_ok final).1)
    rename_i matchesTerminal; simp only [Bool.and_eq_true, beq_iff_eq] at matchesTerminal
    cases jobs : checkedPositives request inspect next <;> rw [jobs] at after <;> try (obtain ⟨ha, rfl⟩ := Hydra.WP.EIO.pure_ok after; cases ha; dsimp only at tail; obtain ⟨ht, rfl⟩ := Hydra.WP.EIO.pure_ok tail; cases ht; dsimp only at final; cases (Hydra.WP.EIO.pure_ok final).1)
    dsimp only at after; obtain ⟨ok, y, advanced, moved⟩ := Hydra.WP.EIO.bind_ok after
    cases ok <;> try (obtain ⟨hm, rfl⟩ := Hydra.WP.EIO.pure_ok moved; cases hm; dsimp only at tail; obtain ⟨ht, rfl⟩ := Hydra.WP.EIO.pure_ok tail; cases ht; dsimp only at final; cases (Hydra.WP.EIO.pure_ok final).1)
    obtain ⟨hm, rfl⟩ := Hydra.WP.EIO.pure_ok moved; cases hm; obtain ⟨readNext, producer, sourceEq, offset, size, bound, seq⟩ := bound_page observedPage term
    have unfinished : start ≠ last.reportCount := by omega
    simp [unfinished] at bound; have progress : 0 < next.reports.size := by simpa [Nat.pos_iff_ne_zero] using bound.2
    obtain ⟨eq, pages, complete⟩ := ih (stop - (start + next.reports.size)) (by omega) _ _ tail (by omega) rfl
    subst stop; exact ⟨rfl, .page readNext producer sourceEq offset progress size seq term matchesTerminal.1 matchesTerminal.2 ⟨_, jobs, by rw [offset]; exact advanced⟩ pages, complete⟩

open Remote.PageHistory IetsJournal

/-- Read an ordinary report at its stored ordinal, retaining the original line. -/
@[expose] public def DecodedRow (raw : Journal.ReportAt ByteArray)
    (typed : Journal.ReportAt ParallelEvaluation.Row) : Prop :=
  ∃ report line, decodeReport raw.report = .ok (report, line) ∧
    typed = ⟨raw.ordinal, .report report line⟩

/-- A successful ordinary read with a terminal preserves the raw page's
coordinates, order and count and decodes each row and the marker. -/
public theorem ordinary_page
    {raw : Journal.Reader ByteArray ByteArray ByteArray}
    {chunk : Fin c.geometry.count} {origin : ParallelEvaluation.Attribution}
    {attempt : Journal.Attempt} {start limit : Nat}
    {page : Journal.Page ByteArray ParallelEvaluation.Row TerminalOutcome}
    {terminal : Journal.Terminal TerminalOutcome}
    (ordinary : c.input.inventoryRowLimit = none)
    (read : (ParallelEvaluation.readerFor c.input chunk origin raw).readPage attempt start limit s =
      .ok (.page page) t) (closed : page.terminal = some terminal) :
    ∃ rows bytes observed,
      raw.readPage attempt start limit s = .ok (.page ⟨page.attempt, page.source, page.start, rows,
        some ⟨terminal.reportCount, bytes⟩⟩) t ∧
      rows.toList.Forall₂ DecodedRow page.reports.toList ∧
      decodeObservedTerminal page.attempt page.source bytes = .ok observed ∧
      terminal.outcome = observed.outcome := by
  simp only [ParallelEvaluation.readerFor, ordinary, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, readWith, payloadDecoder, Remote.PayloadDecoder.reader] at read
  obtain ⟨answer, u, first, result⟩ := Hydra.WP.EIO.bind_ok read; cases answer <;> try cases (Hydra.WP.EIO.pure_ok result).1
  rename_i p; obtain ⟨rs, v, decoded, after⟩ := Hydra.WP.EIO.bind_ok result; obtain ⟨m, w, observed, done⟩ := Hydra.WP.EIO.bind_ok after
  obtain ⟨hd, rfl⟩ := Hydra.WP.EIO.pure_ok done; cases hd; dsimp only at decoded observed closed; cases closed
  obtain ⟨hsz, hi, rfl⟩ := Hydra.WP.Array.mapM_EIO_ok DecodedRow (by
    intro x y u v d; cases hd : decodeReport x.report with
    | error =>
      rw [hd] at d
      simp only [bind, Except.bind, pure, Except.mapError, Hydra.WP.IO.ofExcept_eq] at d
      exact (Hydra.WP.EIO.throw_bind_ok_absurd d).elim
    | ok pair =>
      rw [hd] at d
      obtain ⟨report, line⟩ := pair
      simp only [bind, Except.bind, pure, Except.pure, Except.mapError, Hydra.WP.IO.ofExcept_ok_eq] at d
      obtain ⟨rep, _, d1, d2⟩ := Hydra.WP.EIO.bind_ok d
      obtain ⟨rfl, rfl⟩ := Hydra.WP.EIO.pure_ok d1
      obtain ⟨rfl, rfl⟩ := Hydra.WP.EIO.pure_ok d2
      exact ⟨⟨report, line, hd, rfl⟩, rfl⟩) decoded
  have rows : p.reports.toList.Forall₂ DecodedRow rs.toList := List.forall₂_iff_get.mpr ⟨hsz, fun i hx hy => by simpa only [List.get_eq_getElem, Array.getElem_toList] using hi i hx hy⟩
  cases term : p.terminal <;> rw [term] at observed <;> try cases (Hydra.WP.EIO.pure_ok observed).1
  rename_i marker; dsimp only [Option.mapM] at observed; rw [map_eq_pure_bind] at observed
  obtain ⟨obsTerm, w', ha, hsome⟩ := Hydra.WP.EIO.bind_ok observed; obtain ⟨hsomeEq, rfl⟩ := Hydra.WP.EIO.pure_ok hsome
  rw [map_eq_pure_bind] at ha; obtain ⟨obsOutcome, w'', ha', hmk⟩ := Hydra.WP.EIO.bind_ok ha; obtain ⟨hmkeq, rfl⟩ := Hydra.WP.EIO.pure_ok hmk
  cases he : decodeObservedTerminal p.attempt p.source marker.outcome <;> rw [he] at ha'
  · obtain ⟨hOk, _⟩ := Hydra.WP.IO.ofExcept_ok ha'; simp [Except.mapError, bind, Except.bind] at hOk
  · rename_i obs; obtain ⟨hOk, rfl⟩ := Hydra.WP.IO.ofExcept_ok ha'; simp only [Except.mapError, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hOk
    split at hOk <;> cases hOk; cases Option.some.inj hsomeEq; cases hmkeq; refine ⟨p.reports, marker.outcome, obs, ?_, rows, he, rfl⟩; rw [first]; cases p; cases term; rfl

/-- For one assigned attempt, every successful raw page comes from a
served snapshot at the cut. Pages may be shorter than requested. -/
@[expose] public def ServedPages (state : Hydra.AuthorityPromotion.State Entry)
    (raw : Journal.Reader ByteArray ByteArray ByteArray) (attempt : Journal.Attempt) : Prop :=
  ∀ start limit (s t : World) page,
    raw.readPage attempt start limit s = .ok (.page page) t →
    ∃ snap, Served state attempt snap ∧ page.source = snap.source ∧
      page.reports.toList.map (·.report) <+: snap.rows.drop start ∧ page.terminal = snap.terminal

/-- Bytes actually read by an ordinary resumed pass, in order. The same
store acknowledgments link the raw calls to the decoded pages. -/
public inductive ByteSuffix (store : Store) (request : Request)
    (raw : Journal.Reader ByteArray ByteArray ByteArray)
    (attempt : Journal.Attempt) (source : ByteArray) (count : Nat) (closed : ByteArray)
    (outcome : String) (marker : TerminalOutcome → Option String)
    (inspect : ParallelEvaluation.Row → Option (Option (List String × String)))
    (limit : Nat) : Nat → World → World → List ByteArray → Prop where
  /-- At a completed cursor this pass reads no further bytes. -/
  | done {s : World} : ByteSuffix store request raw attempt source count closed outcome marker inspect
      limit count s s []
  /-- Decode one raw page in order and resume after its last row. -/
  | page {start : Nat} {s u v t : World} {remaining : List ByteArray}
      {rows : Array (Journal.ReportAt ByteArray)} {typed : Array (Journal.ReportAt ParallelEvaluation.Row)}
      {observed : ObservedTerminal}
      (read : raw.readPage attempt start (min limit (count - start)) s = .ok (.page
        ⟨attempt, source, start, rows, some ⟨count, closed⟩⟩) u)
      (decoded : rows.toList.Forall₂ DecodedRow typed.toList)
      (progress : 0 < typed.size) (bounded : typed.size ≤ min limit (count - start))
      (ordinals : (typed.zipIdx.all fun (row, i) => row.ordinal == start + i) = true)
      (sealRead : decodeObservedTerminal attempt source closed = .ok observed)
      (accepted : marker observed.outcome = some outcome)
      (advanced : PageAdvance store request count outcome inspect
        ⟨attempt, source, start, typed, some ⟨count, observed.outcome⟩⟩ u v)
      (tail : ByteSuffix store request raw attempt source count closed outcome marker inspect
        limit (start + typed.size) v t remaining) :
      ByteSuffix store request raw attempt source count closed outcome marker inspect limit start s t
        (rows.toList.map (·.report) ++ remaining)

/-- A protected sealed history fixes every resumed byte and terminal when
the ordinary reader's raw calls are served above the same cut. -/
public theorem ReplayPages.protected_suffix
    {store : Store} {request : Request} {raw : Journal.Reader ByteArray ByteArray ByteArray}
    {chunk : Fin c.geometry.count} {origin : ParallelEvaluation.Attribution}
    {attempt : Journal.Attempt} {state : Hydra.AuthorityPromotion.State Entry}
    {source closed : ByteArray} {rows : List ByteArray} {outcome : String}
    {marker : TerminalOutcome → Option String}
    {inspect : ParallelEvaluation.Row → Option (Option (List String × String))}
    {start limit : Nat}
    (ordinary : c.input.inventoryRowLimit = none)
    (protectedAt : Covered state attempt ⟨source, rows, some closed⟩)
    (provider : ServedPages state raw attempt)
    (pages : ReplayPages store request (ParallelEvaluation.readerFor c.input chunk origin raw)
      attempt source rows.length outcome marker inspect limit start s t) :
    ByteSuffix store request raw attempt source rows.length closed outcome marker inspect
      limit start s t (rows.drop start) := by
  induction pages with
  | done => rw [List.drop_length]; exact .done
  | @page start s u v t page terminal read producer input offset progress bounded ordinals term size accepted advanced tail ih =>
    obtain ⟨payload, bytes, obs, first, decoded, he, value⟩ := ordinary_page (c := c) ordinary read term
    obtain ⟨snap, served, _, prefixRows, sealEq⟩ := provider _ _ _ _ _ first; have fixed := (monotone protectedAt served).sealed rfl; subst snap
    simp only [Snapshot.terminal, Option.map, Option.some.injEq, Journal.Terminal.mk.injEq] at sealEq; obtain ⟨_, rfl⟩ := sealEq
    have sameLength := decoded.length_eq; simp only [Array.length_toList] at sameLength
    have window := List.prefix_iff_eq_take.mp prefixRows; simp only [List.length_map, Array.length_toList, sameLength] at window
    rw [← (by rw [window, ← List.drop_drop, List.take_append_drop] : payload.toList.map (·.report) ++ rows.drop (start + page.reports.size) = rows.drop start)]
    rw [producer, input, offset, size] at first; rw [producer, input] at he; rw [value] at accepted; refine .page first decoded progress bounded ordinals he accepted ?_ ih
    have sealValue : terminal = ⟨rows.length, obs.outcome⟩ := by rw [← size, ← value]
    exact (by rw [← producer, ← input, ← offset, ← sealValue, ← term] : page = ⟨attempt, source, start, page.reports, some ⟨rows.length, obs.outcome⟩⟩) ▸ advanced

/-- At the ordinary checkpoint call inside replayChecked, a sealed nonempty
history protects the exact first JSONL record and the marker used to load
the cursor. The deployment supplies protection and the raw probe association. -/
public theorem checkpoint_report
    {store : Store} {request : Request} {pageLimit budget : Nat} {result : ReplayCheckpoint.Result}
    {raw : Journal.Reader ByteArray ByteArray ByteArray}
    {chunk : Fin c.geometry.count} {origin : ParallelEvaluation.Attribution}
    {identity : JournalBinding.Identity} {state : Hydra.AuthorityPromotion.State Entry}
    {source bytes closed : ByteArray} {rest : List ByteArray}
    {marker : TerminalOutcome → Option String}
    {inspect : ParallelEvaluation.Row → Option (Option (List String × String))}
    (ordinary : c.input.inventoryRowLimit = none)
    (protectedAt : Covered state identity.producerAttempt ⟨source, bytes :: rest, some closed⟩)
    (provider : Probe state raw identity.producerAttempt s)
    (run : store.verify request (fun key => pure (if key == identity then
      some (ParallelEvaluation.readerFor c.input chunk origin raw) else none))
      marker inspect pageLimit budget s = .ok result t)
    (available : result ≠ .unavailable) :
    JournalBinding.Identity.parse request.assignment.worker = .ok identity ∧
    identity.source = some source ∧ ∃ report line observed job outcome v,
      raw.readPage identity.producerAttempt 0 1 s = .ok (.page
        ⟨identity.producerAttempt, source, 0, #[⟨0, bytes⟩], some ⟨rest.length + 1, closed⟩⟩) v ∧
      decodeReport bytes = .ok (report, line) ∧
      decodeObservedTerminal identity.producerAttempt source closed = .ok observed ∧
      inspect (.report report line) = some job ∧ marker observed.outcome = some outcome ∧
      CheckpointLoad store request (job.map fun (name, fact) =>
        ⟨request.parent, request.obligation.id, request.assignment, 0, name, fact⟩).toArray
        (rest.length + 1) outcome v ∧
      ∀ witness, result = .verified witness →
        VerifiedSuffix store request (ParallelEvaluation.readerFor c.input chunk origin raw)
          identity.producerAttempt source (rest.length + 1) outcome marker inspect pageLimit budget
          (job.map fun (name, fact) =>
            ⟨request.parent, request.obligation.id, request.assignment, 0, name, fact⟩).toArray
          witness v t := by
  obtain ⟨_, _, id0, source', reader, page, terminal, outcome, positives, u, v, parsed, src, lookup, read, same, binding, zero, term, mark, shape, loaded, _, suffix⟩ := checkpoint_probe run available
  split at lookup <;> try (cases (Hydra.WP.EIO.pure_ok lookup).1; done)
  rename_i found; obtain ⟨hl, hu⟩ := Hydra.WP.EIO.pure_ok lookup; cases beq_iff_eq.mp found; cases Option.some.inj hl; subst u
  obtain ⟨payload, _, obs, first, decoded, he, value⟩ := ordinary_page (c := c) ordinary read term
  obtain ⟨snap, served, src', rows, marker'⟩ := provider _ _ first; have fixed := (monotone protectedAt served).sealed rfl; subst snap
  rcases payload with ⟨_ | ⟨⟨i, row'⟩, _ | rest'⟩⟩ <;> simp at rows; dsimp only [Snapshot.terminal, Option.map, List.length_cons] at src' marker'; cases rows
  obtain ⟨count, close⟩ := Journal.Terminal.mk.inj (Option.some.inj marker'); rw [same, src', zero, count, close] at first; rw [same, src', close] at he
  simp only [List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at decoded; obtain ⟨typed, _, ⟨report, line, hd, rfl⟩, rfl, records⟩ := decoded
  have hterm : terminal = ⟨rest.length + 1, obs.outcome⟩ := Option.some.inj (term.symm.trans (by rw [term, ← count, ← value] : page.terminal = some ⟨rest.length + 1, obs.outcome⟩))
  rw [hterm] at mark loaded suffix; rw [hterm, Array.toList_inj.mp records] at shape
  rcases shape with ⟨empty, _⟩ | ⟨_, row, job, one, inspected, hpos⟩
  · cases empty
  cases one; rw [hpos] at loaded suffix
  refine ⟨parsed, src.trans (congrArg some (binding.symm.trans src')), report, line, obs, job, outcome, v, first, hd, he, inspected, mark, loaded, ?_⟩
  rw [← src', binding]; exact fun witness verified => suffix witness verified (Nat.succ_pos _)

/-- A covered result from the decision callback used by openSQLite with
ordinary checkpointing enabled. This starts at the callback, before any
subsequent attempt to commit its decision. -/
public def CoveredDecision (config : Config E) (store : Store) (manifest : Manifest)
    (obs : Observation) (coverage : Sealing.Coverage) (s t : World) : Prop :=
  config.input.inventoryRowLimit = none ∧ config.incrementalManifest = some manifest ∧
  config.checkDecision (some (store, manifest)) obs s = .ok (.covered coverage) t

/-- One iteration of the configured ordinary verifier. A connection must
be obtained for the retained identity at this occurrence of the entry. -/
@[expose] public def CheckpointCall (config : Config E) (store : Store) (manifest : Manifest)
    (obs : Observation) (entry : SQLite.Entry) (child : ChildReplay) (s t : World) : Prop :=
  ∃ assignment a b next chunk identity origin calls u witness,
    let settlement := SQLite.Command.settle entry.obligation.id assignment a b next
    let request : Request := ⟨obs.frontier.parent, entry.obligation, assignment,
      settlement, "hydra.iets.ordinary-manifest-replay.v2"⟩
    let marker := fun outcome => if manifest.complete obs.frontier.parent entry.obligation #[] outcome then
      some "completed" else none
    let inspect := fun (row : ParallelEvaluation.Row) => do
      let (r, _) ← row.report?
      guard (ParallelEvaluation.reportInScope config.geometry chunk r && manifest.allowsReport r)
      return Materialize.positiveProjection r
    entry.terminal = some settlement ∧
    config.chunkFor entry.obligation = some chunk ∧
    JournalBinding.Identity.parse assignment.worker = .ok identity ∧
    Materialize.workerIdentity origin = assignment.worker ∧
    (∃ profile, origin = ParallelEvaluation.attributionFor config.input chunk identity.producerAttempt
      profile identity.authority identity.originStore) ∧
    config.connect identity s = .ok (some calls) u ∧
    store.verify request (fun key => pure (if key == identity then
      some (ParallelEvaluation.readerFor config.input chunk origin calls.reader) else none))
      marker inspect (min config.pageReports (calls.maxPageReports.getD config.pageReports))
      config.replayReports u = .ok (.verified witness) t ∧
    obs.checkpointReplay witness = some child

/-- Ordered replay of the observed frontier. Each occurrence consumes the
output state of its predecessor and contributes exactly one child. -/
public inductive FrontierCalls (config : Config E) (store : Store) (manifest : Manifest)
    (obs : Observation) : List SQLite.Entry → List ChildReplay → World → World → Prop where
  /-- No entries require no calls. -/
  | nil {s : World} : FrontierCalls config store manifest obs [] [] s s
  /-- A verified occurrence is followed by the remaining calls. -/
  | cons {entry entries child children s u t}
      (call : CheckpointCall config store manifest obs entry child s u)
      (tail : FrontierCalls config store manifest obs entries children u t) :
      FrontierCalls config store manifest obs (entry :: entries) (child :: children) s t

/-- The covered ordinary callback verifies the entire supplied frontier
in order, before asking the configured certificate policy. -/
public theorem covered_frontier {store : Store} {manifest : Manifest}
    {obs : Observation} {coverage : Sealing.Coverage}
    (decision : CoveredDecision c store manifest obs coverage s t) :
    obs.frontier.parent = c.parent ∧ ∃ w,
      FrontierCalls c store manifest obs obs.frontier.entries.toList coverage.children.toList s w ∧
      c.certify obs w = .ok (some coverage.evidence) t := by
  obtain ⟨_, _, callback⟩ := decision; unfold IetsRun.Config.checkDecision at callback; obtain ⟨result, w, run, reply⟩ := Hydra.WP.EIO.bind_ok callback
  rcases result with (_ | _ | _) | ⟨children, selected⟩ <;> try cases (Hydra.WP.EIO.pure_ok reply).1
  dsimp only at reply; cases selected <;> try (cases failed : c.failedSelection obs <;> simp [failed] at reply <;> cases (Hydra.WP.EIO.pure_ok reply).1)
  simp only [ite_true] at reply; obtain ⟨evidence?, final, certify, returned⟩ := Hydra.WP.EIO.bind_ok reply
  rcases evidence? with _ | evidence <;> try (dsimp only at returned; cases failed : c.failedSelection obs <;> rw [failed] at returned <;> cases (Hydra.WP.EIO.pure_ok returned).1)
  obtain ⟨hr, rfl⟩ := Hydra.WP.EIO.pure_ok returned; cases hr; unfold IetsRun.Config.replayChecked IetsRun.Config.replayCheckedM at run
  rw [Hydra.WP.ReaderT.run_read_bind] at run; dsimp only at run; split at run <;> try (obtain ⟨_, he⟩ := Hydra.WP.ReaderT.exceptT_throw_bind_error run; cases he)
  rename_i parent; simp at parent; refine ⟨parent.1, w, ?_, certify⟩; clear callback reply; rw [← Array.forIn_toList] at run
  generalize obs.frontier.entries.toList = entries at run ⊢; generalize hp : (#[] : Array ChildReplay) = prefixChildren at run
  suffices ∃ suffixChildren, children.toList = prefixChildren.toList ++ suffixChildren ∧ FrontierCalls c store manifest obs entries suffixChildren s w by
    obtain ⟨suffixChildren, eq, calls⟩ := this; simp [← hp] at eq; exact eq.symm ▸ calls
  clear hp; induction entries generalizing prefixChildren s with
  | nil =>
    rw [Hydra.WP.ReaderT.run_bind] at run; obtain ⟨acc, z, hNil, finish⟩ := Hydra.WP.ExceptT.bind_ok run
    rw [List.forIn_nil, Hydra.WP.ReaderT.run_pure, Hydra.WP.ExceptT.run_pure] at hNil; obtain ⟨hacc, rfl⟩ := Hydra.WP.EIO.pure_ok hNil; cases hacc
    dsimp only at finish; simp only [Std.HashMap.isEmpty_empty, ↓reduceIte] at finish; rw [Hydra.WP.ReaderT.run_pure, Hydra.WP.ExceptT.run_pure] at finish
    obtain ⟨hp, rfl⟩ := Hydra.WP.EIO.pure_ok finish; obtain ⟨same, _⟩ := Prod.mk.inj (Except.ok.inj hp); subst children; exact ⟨[], by simp, .nil⟩
  | cons entry entries ih =>
    rw [Hydra.WP.ReaderT.run_bind] at run; obtain ⟨acc, z, loop, finish⟩ := Hydra.WP.ExceptT.bind_ok run
    rw [List.forIn_cons, Hydra.WP.ReaderT.run_bind] at loop; obtain ⟨step, y, action, yielded⟩ := Hydra.WP.ExceptT.bind_ok loop
    cases settled : entry.terminal <;> rw [settled] at action <;> dsimp only at action <;> try exact (throw_seq_absurd action).elim
    rename_i terminal; cases terminal <;> dsimp only at action <;> try exact (throw_seq_absurd action).elim
    rename_i shard assignment a b next; split at action <;> try exact (throw_seq_absurd action).elim
    rename_i shardEq; have : shard = entry.obligation.id := beq_iff_eq.mp shardEq; subst shard
    cases routeEq : c.route entry.obligation assignment <;> rw [routeEq] at action <;> dsimp only at action <;> try exact (throw_seq_absurd action).elim
    rename_i route; rw [Hydra.WP.ReaderT.run_bind] at action; obtain ⟨cs, u, connect0, rest⟩ := Hydra.WP.ExceptT.bind_ok action
    have connect := Hydra.WP.ExceptT.lift_ok_iff.mp connect0; cases cs <;> dsimp only at rest <;> try exact (throw_seq_absurd rest).elim
    rename_i calls; rw [Hydra.WP.ReaderT.run_bind] at rest; obtain ⟨ver, v, verify0, after⟩ := Hydra.WP.ExceptT.bind_ok rest
    have verify := Hydra.WP.ExceptT.lift_ok_iff.mp verify0; cases ver <;> dsimp only at after <;> try exact (throw_seq_absurd after).elim
    rename_i witness; cases check : obs.checkpointReplay witness <;> rw [check] at after <;> dsimp only at after <;> try exact (throw_seq_absurd after).elim
    rename_i child; rw [Hydra.WP.ReaderT.run_pure, Hydra.WP.ExceptT.run_pure] at after; obtain ⟨ha, rfl⟩ := Hydra.WP.EIO.pure_ok after; cases ha; dsimp only at yielded
    obtain ⟨chunk, parsed, worker, authority, attempt, originStore, origin⟩ := route_fields routeEq
    obtain ⟨suffixChildren, eq, tail⟩ := ih (s := v) (prefixChildren.push child) (by rw [Hydra.WP.ReaderT.run_bind]; exact Hydra.WP.ExceptT.bind_ok_iff.mpr ⟨acc, z, yielded, finish⟩)
    exact ⟨child :: suffixChildren, by simpa using eq, .cons ⟨assignment, a, b, next, route.chunk, route.identity, route.origin, calls, u, witness, settled, chunk, parsed, worker, ⟨route.worker.profile, by rw [origin, authority, attempt, originStore]⟩, connect, verify, check⟩ tail⟩

/-- Repeated entries are counted once per occurrence. -/
public theorem FrontierCalls.length {store : Store} {manifest : Manifest} {obs : Observation}
    {entries : List SQLite.Entry} {children : List ChildReplay}
    (calls : FrontierCalls c store manifest obs entries children s t) :
    children.length = entries.length := by induction calls <;> simp_all

/-- Every supplied entry has a child verified by a call at some intermediate state. -/
public theorem FrontierCalls.listed {store : Store} {manifest : Manifest} {obs : Observation}
    {entries : List SQLite.Entry} {children : List ChildReplay} {entry : SQLite.Entry}
    (calls : FrontierCalls c store manifest obs entries children s t)
    (member : entry ∈ entries) :
    ∃ child ∈ children, ∃ u v, CheckpointCall c store manifest obs entry child u v := by
  induction calls with
  | nil => cases member
  | cons call _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨_, List.mem_cons_self, _, _, call⟩
    · obtain ⟨child, found, u, v, verified⟩ := ih later; exact ⟨child, List.mem_cons_of_mem _ found, u, v, verified⟩

/-- A covered decision requires a compatible producer at every listed
settlement, including entries after a completed checkpoint. -/
public theorem covered_requires_producer {store : Store} {manifest : Manifest} {obs : Observation}
    {coverage : Sealing.Coverage} {entry : SQLite.Entry} {assignment : SQLite.Assignment}
    {a b : String} {next : Array SQLite.Obligation}
    (decision : CoveredDecision c store manifest obs coverage s t)
    (listed : entry ∈ obs.frontier.entries)
    (settled : entry.terminal = some (.settle entry.obligation.id assignment a b next)) :
    ∃ chunk identity profile calls u v,
      c.chunkFor entry.obligation = some chunk ∧
      JournalBinding.Identity.parse assignment.worker = .ok identity ∧
      Materialize.workerIdentity (ParallelEvaluation.attributionFor c.input chunk identity.producerAttempt
        profile identity.authority identity.originStore) = assignment.worker ∧
      c.connect identity u = .ok (some calls) v := by
  obtain ⟨_, _, replay, _⟩ := covered_frontier decision
  obtain ⟨_, _, _, _, _, _, _, _, chunk, identity, origin, calls, _, _, terminal, scope, parsed, worker, ⟨profile, rfl⟩, connect, _, _⟩ := replay.listed (by simpa using listed)
  cases settled.symm.trans terminal; exact ⟨chunk, identity, profile, calls, _, _, scope, parsed, worker, connect⟩

/-- Every settled occurrence has a child whose citation uses the exact
configured parent, settled assignment, parsed producer and freshly probed
terminal count. Even a zero count needs a successful empty advance. -/
public theorem covered_citation {store : Store} {manifest : Manifest} {obs : Observation}
    {coverage : Sealing.Coverage} {entry : SQLite.Entry} {assignment : SQLite.Assignment}
    {a b : String} {next : Array SQLite.Obligation}
    (decision : CoveredDecision c store manifest obs coverage s t)
    (listed : entry ∈ obs.frontier.entries)
    (settled : entry.terminal = some (.settle entry.obligation.id assignment a b next)) :
    let request : Request := ⟨c.parent, entry.obligation, assignment,
      .settle entry.obligation.id assignment a b next, "hydra.iets.ordinary-manifest-replay.v2"⟩
    ∃ child ∈ coverage.children, ∃ chunk, ∃ identity : JournalBinding.Identity,
      ∃ profile calls start u v finish page terminal witness source,
      let origin := ParallelEvaluation.attributionFor c.input chunk identity.producerAttempt
        profile identity.authority identity.originStore
      CheckpointCall c store manifest obs entry child start finish ∧
      c.chunkFor entry.obligation = some chunk ∧
      JournalBinding.Identity.parse assignment.worker = .ok identity ∧
      identity.source = some source ∧ Materialize.workerIdentity origin = assignment.worker ∧
      c.connect identity start = .ok (some calls) u ∧
      (ParallelEvaluation.readerFor c.input chunk origin calls.reader).readPage
        identity.producerAttempt 0 1 u = .ok (.page page) v ∧
      page.attempt = identity.producerAttempt ∧ page.source = source ∧ page.start = 0 ∧
      page.terminal = some terminal ∧
      manifest.complete c.parent entry.obligation #[] terminal.outcome ∧
      (terminal.reportCount = 0 → EmptyPass store request "completed" witness v finish) ∧
      witness.request = request ∧ witness.count = terminal.reportCount ∧
      obs.checkpointReplay witness = some child ∧
      child.parent = c.parent ∧ child.obligation = entry.obligation ∧
      child.citation = ⟨entry.obligation.id, assignment, identity.invocation, identity.attempt,
        terminal.reportCount⟩ ∧ child.positives = witness.positives := by
  obtain ⟨parent, _, replay, _⟩ := covered_frontier decision; obtain ⟨child, member, start, finish, call⟩ := replay.listed (by simpa using listed)
  obtain ⟨_, _, _, _, chunk, identity, origin, calls, u, witness, terminal, scope, parsed, worker, ⟨profile, rfl⟩, connect, verify, check⟩ := id call
  cases settled.symm.trans terminal; rw [parent] at verify
  obtain ⟨_, _, id0, source, reader, page, terminal', outcome, _, u', v, _, src, lookup, read, attempt, binding, zero, term, mark, _, _, empty, suffix⟩ := checkpoint_probe verify (by intro h; cases h)
  split at lookup <;> try (cases (Hydra.WP.EIO.pure_ok lookup).1; done)
  rename_i found; obtain ⟨hl, hu⟩ := Hydra.WP.EIO.pure_ok lookup; cases beq_iff_eq.mp found; cases Option.some.inj hl; subst u'
  simp at mark; obtain ⟨completed, hcomp⟩ := mark; rw [← hcomp] at empty
  let request : Request := ⟨c.parent, entry.obligation, assignment, .settle entry.obligation.id assignment a b next, "hydra.iets.ordinary-manifest-replay.v2"⟩
  have exactFields : witness.request = request ∧ witness.count = terminal'.reportCount := by
    by_cases h : terminal'.reportCount = 0
    · obtain ⟨_, _, _, _, _, req, count⟩ := empty witness rfl h; exact ⟨req, count.trans h.symm⟩
    · obtain ⟨_, _, _, _, _, _, _, _, fields⟩ := suffix witness rfl (Nat.pos_of_ne_zero h); exact fields
  refine ⟨child, by simpa using member, chunk, identity, profile, calls, start, u, v, finish, page, terminal', witness, source, call, scope, parsed, src, worker, connect, read, attempt, binding, zero, term, completed, empty witness rfl, exactFields.1, exactFields.2, check, ?_⟩
  simp only [Observation.checkpointReplay, exactFields.1, request, parsed, Except.toOption, Option.bind, bind, guard] at check
  split at check <;> try (cases check; done)
  have hchild := (Option.some.inj check).symm; exact ⟨congrArg (·.parent) hchild, congrArg (·.obligation) hchild, (congrArg (·.citation) hchild).trans (by rw [exactFields.2]), congrArg (·.positives) hchild⟩

/-- At any listed occurrence with a nonempty protected journal, recover
the raw opening probe and exact typed suffix at the connection's own state. -/
public theorem CheckpointCall.observed
    {store : Store} {manifest : Manifest} {obs : Observation} {entry : SQLite.Entry}
    {child : ChildReplay} {assignment : SQLite.Assignment}
    {a b : String} {next : Array SQLite.Obligation}
    {state : Hydra.AuthorityPromotion.State Entry}
    {source bytes closed : ByteArray} {rest : List ByteArray}
    (ordinary : c.input.inventoryRowLimit = none)
    (settled : entry.terminal = some (.settle entry.obligation.id assignment a b next))
    (authority : ∀ identity calls u,
      JournalBinding.Identity.parse assignment.worker = .ok identity →
      c.connect identity s = .ok (some calls) u →
      Covered state identity.producerAttempt ⟨source, bytes :: rest, some closed⟩ ∧
      Probe state calls.reader identity.producerAttempt u)
    (call : CheckpointCall c store manifest obs entry child s t) :
    let request : Request := ⟨obs.frontier.parent, entry.obligation, assignment,
      .settle entry.obligation.id assignment a b next, "hydra.iets.ordinary-manifest-replay.v2"⟩
    let marker := fun outcome => if manifest.complete obs.frontier.parent entry.obligation #[] outcome then
      some "completed" else none
    ∃ chunk identity origin calls u v report line observed witness,
      let inspect := fun (row : ParallelEvaluation.Row) => do
        let (r, _) ← row.report?
        guard (ParallelEvaluation.reportInScope c.geometry chunk r && manifest.allowsReport r)
        return Materialize.positiveProjection r
      c.chunkFor entry.obligation = some chunk ∧
      JournalBinding.Identity.parse assignment.worker = .ok identity ∧
      identity.source = some source ∧ c.connect identity s = .ok (some calls) u ∧
      Materialize.workerIdentity origin = assignment.worker ∧
      store.verify request (fun key => pure (if key == identity then
        some (ParallelEvaluation.readerFor c.input chunk origin calls.reader) else none))
        marker inspect
        (min c.pageReports (calls.maxPageReports.getD c.pageReports)) c.replayReports u =
          .ok (.verified witness) t ∧
      calls.reader.readPage identity.producerAttempt 0 1 u = .ok (.page
        ⟨identity.producerAttempt, source, 0, #[⟨0, bytes⟩], some ⟨rest.length + 1, closed⟩⟩) v ∧
      decodeReport bytes = .ok (report, line) ∧
      decodeObservedTerminal identity.producerAttempt source closed = .ok observed ∧
      ParallelEvaluation.reportInScope c.geometry chunk report ∧ manifest.allowsReport report ∧
      manifest.complete obs.frontier.parent entry.obligation #[] observed.outcome ∧
      CheckpointLoad store request ((Materialize.positiveProjection report).map fun (name, fact) =>
        ⟨obs.frontier.parent, entry.obligation.id, assignment, 0, name, fact⟩).toArray
        (rest.length + 1) "completed" v ∧
      VerifiedSuffix store request (ParallelEvaluation.readerFor c.input chunk origin calls.reader)
        identity.producerAttempt source (rest.length + 1) "completed" marker inspect
        (min c.pageReports (calls.maxPageReports.getD c.pageReports)) c.replayReports
        ((Materialize.positiveProjection report).map fun (name, fact) =>
          ⟨obs.frontier.parent, entry.obligation.id, assignment, 0, name, fact⟩).toArray witness v t ∧
      obs.checkpointReplay witness = some child := by
  obtain ⟨_, _, _, _, chunk, identity, origin, calls, u, witness, terminal, scope, parsed, worker, ⟨profile, originEq⟩, connect, verify, check⟩ := call
  cases settled.symm.trans terminal; obtain ⟨protectedAt, provider⟩ := authority _ _ _ parsed connect
  obtain ⟨_, src, report, line, observed, job, outcome, v, first, decoded, termDecoded, inspected, marked, loaded, suffix⟩ :=
    checkpoint_report ordinary protectedAt provider verify (by intro h; cases h)
  simp [ParallelEvaluation.Row.report?, guard] at inspected; simp at marked; obtain ⟨completed, hcomp⟩ := marked
  split at inspected <;> try (cases inspected; done)
  rename_i allowed; have hjob := Option.some.inj inspected; have suffix' := suffix witness rfl; rw [← hcomp, ← hjob] at loaded suffix'
  exact ⟨chunk, identity, origin, calls, u, v, report, line, observed, witness, scope, parsed, src, connect, worker, verify, first, decoded, termDecoded, allowed.1, allowed.2, completed, loaded, suffix', check⟩

/-- With one settled shard and a protected nonempty sealed journal, the
covered callback result requires the configured connection, a verified replay
and a successful certificate. The deployment
associates that connection with the protected producer history. -/
public theorem covered_checkpoint
    {store : Store} {manifest : Manifest} {obs : Observation} {entry : SQLite.Entry}
    {coverage : Sealing.Coverage} {assignment : SQLite.Assignment}
    {a b : String} {next : Array SQLite.Obligation}
    {state : Hydra.AuthorityPromotion.State Entry}
    {source bytes closed : ByteArray} {rest : List ByteArray}
    (one : obs.frontier.entries = #[entry])
    (settled : entry.terminal = some (.settle entry.obligation.id assignment a b next))
    (authority : ∀ identity calls u,
      JournalBinding.Identity.parse assignment.worker = .ok identity →
      c.connect identity s = .ok (some calls) u →
      Covered state identity.producerAttempt ⟨source, bytes :: rest, some closed⟩ ∧
      Probe state calls.reader identity.producerAttempt u)
    (decision : CoveredDecision c store manifest obs coverage s t) :
    let request : Request := ⟨obs.frontier.parent, entry.obligation, assignment,
      .settle entry.obligation.id assignment a b next, "hydra.iets.ordinary-manifest-replay.v2"⟩
    let marker := fun outcome => if manifest.complete obs.frontier.parent entry.obligation #[] outcome then
      some "completed" else none
    obs.frontier.parent = c.parent ∧
    ∃ chunk identity origin calls u v report line observed witness child w,
      let inspect := fun (row : ParallelEvaluation.Row) => do
        let (r, _) ← row.report?
        guard (ParallelEvaluation.reportInScope c.geometry chunk r && manifest.allowsReport r)
        return Materialize.positiveProjection r
      c.chunkFor entry.obligation = some chunk ∧
      JournalBinding.Identity.parse assignment.worker = .ok identity ∧
      identity.source = some source ∧ c.connect identity s = .ok (some calls) u ∧
      Materialize.workerIdentity origin = assignment.worker ∧
      store.verify request (fun key => pure (if key == identity then
        some (ParallelEvaluation.readerFor c.input chunk origin calls.reader) else none))
        marker inspect
        (min c.pageReports (calls.maxPageReports.getD c.pageReports)) c.replayReports u =
          .ok (.verified witness) w ∧
      calls.reader.readPage identity.producerAttempt 0 1 u = .ok (.page
        ⟨identity.producerAttempt, source, 0, #[⟨0, bytes⟩], some ⟨rest.length + 1, closed⟩⟩) v ∧
      decodeReport bytes = .ok (report, line) ∧
      decodeObservedTerminal identity.producerAttempt source closed = .ok observed ∧
      ParallelEvaluation.reportInScope c.geometry chunk report ∧ manifest.allowsReport report ∧
      manifest.complete obs.frontier.parent entry.obligation #[] observed.outcome ∧
      CheckpointLoad store request ((Materialize.positiveProjection report).map fun (name, fact) =>
        ⟨obs.frontier.parent, entry.obligation.id, assignment, 0, name, fact⟩).toArray
        (rest.length + 1) "completed" v ∧
      VerifiedSuffix store request (ParallelEvaluation.readerFor c.input chunk origin calls.reader)
        identity.producerAttempt source (rest.length + 1) "completed" marker inspect
        (min c.pageReports (calls.maxPageReports.getD c.pageReports)) c.replayReports
        ((Materialize.positiveProjection report).map fun (name, fact) =>
          ⟨obs.frontier.parent, entry.obligation.id, assignment, 0, name, fact⟩).toArray witness v w ∧
      obs.checkpointReplay witness = some child ∧ coverage.children = #[child] ∧
      c.certify obs w = .ok (some coverage.evidence) t := by
  obtain ⟨parent, w, calls, certify⟩ := covered_frontier decision; rw [one] at calls; generalize children : coverage.children.toList = cs at calls
  cases calls with
  | cons call tail =>
    cases tail
    obtain ⟨chunk, identity, origin, calls', u, v, report, line, observed, witness, scope, parsed, src, connect, worker, verify, first, decoded, termDecoded, allowed, accepted, completed, loaded, suffix, check⟩ :=
      call.observed decision.1 settled authority
    exact ⟨parent, chunk, identity, origin, calls', u, v, report, line, observed, witness, _, w, scope, parsed, src, connect, worker, verify, first, decoded, termDecoded, allowed, accepted, completed, loaded, suffix, check, Array.toList_inj.mp children, certify⟩
end

/-- A successful fresh check reads the assigned producer at the cited ordinal.
The observed row, including its original JSONL text, justifies a citation in
any historical prefix retaining that row under the checked binding. Authentic
storage and the existence of such a prefix remain provider obligations.
The submitted event needs to agree on the projected fact only. -/
public theorem checked_citation (ok : ReportChecked c scope r s t) :
    ∃ (chunk : Fin c.geometry.count) (worker : IetsRun.Worker) (row : ParallelEvaluation.Row),
      let origin := ParallelEvaluation.attributionFor c.input chunk worker.attempt
        worker.profile worker.authority worker.originStore
      r.parent = c.parent ∧ scope.id = r.shard ∧ c.chunkFor scope = some chunk ∧
      row.report?.bind (Materialize.positiveProjection ∘ Prod.fst) = some (r.name, r.fact) ∧
      c.geometry.owner r.name = chunk ∧ Materialize.workerIdentity origin = r.assignment.worker ∧
      (∃ identity calls u page,
        JournalBinding.Identity.parse r.assignment.worker = .ok identity ∧
        worker.authority = identity.authority ∧ worker.attempt = identity.producerAttempt ∧
        worker.originStore = identity.originStore ∧
        c.connect identity s = .ok (some calls) u ∧
        (ParallelEvaluation.readerFor c.input chunk origin calls.reader).readPage worker.attempt r.ordinal 1 u =
          .ok (.page page) t ∧
        page.attempt = worker.attempt ∧ page.source = origin.binding ∧ page.start = r.ordinal ∧
        page.reports = #[⟨r.ordinal, row⟩] ∧
        ∀ terminal ∈ page.terminal, r.ordinal < terminal.reportCount) ∧
      ∀ cursor : ParallelEvaluation.Cursor,
        cursor.attempt = worker.attempt →
        cursor.source = origin.binding →
        cursor.received[r.ordinal]? = some row →
        let view : JournalView c := ⟨scope, chunk, worker, r.assignment, cursor⟩
        view.Bound ∧ view.Cites r := by
  unfold ReportChecked Materialize.checkReport at ok; obtain ⟨j, u, resolved, read⟩ := Hydra.WP.EIO.bind_ok ok
  rcases j with _ | journal <;> try cases (Hydra.WP.EIO.pure_ok read).1
  clear ok; dsimp only at read; unfold IetsRun.Config.reader IetsRun.Config.readerM at resolved
  rw [Hydra.WP.OptionT.readerT_read_bind] at resolved; obtain ⟨parent, resolved⟩ := optionT_readerT_guard_bind_some resolved
  generalize routeEq : c.route scope r.assignment = result at resolved
  rcases result with _ | route <;> try (dsimp only at resolved; rw [Hydra.WP.OptionT.run_failure, Hydra.WP.ReaderT.run_pure] at resolved; cases (Hydra.WP.EIO.pure_ok resolved).1)
  dsimp only at resolved; obtain ⟨calls, v0, connect1, found⟩ := optionT_readerT_io_bind_some resolved
  obtain ⟨cs, v'', connect, hThrow⟩ := Hydra.WP.EIO.bind_ok connect1; rcases cs with _ | calls' <;> try exact False.elim (Hydra.WP.EIO.throw_ok_absurd hThrow)
  obtain ⟨ht, rfl⟩ := Hydra.WP.EIO.pure_ok hThrow; cases ht; rw [Hydra.WP.OptionT.run_pure, Hydra.WP.ReaderT.run_pure] at found
  obtain ⟨hf, rfl⟩ := Hydra.WP.EIO.pure_ok found; cases hf; split at read <;> try cases (Hydra.WP.EIO.pure_ok read).1
  obtain ⟨reply, v, received, checked⟩ := Hydra.WP.EIO.bind_ok read
  rcases reply with _ | _ | _ | page <;> dsimp only at checked <;> try exact False.elim (Hydra.WP.EIO.throw_ok_absurd checked)
  split at checked <;> try cases (Hydra.WP.EIO.pure_ok checked).1
  split at checked <;> try cases (Hydra.WP.EIO.pure_ok checked).1
  generalize rows : page.reports = arr at checked
  rcases arr with ⟨_ | ⟨row, _ | ⟨y, ys⟩⟩⟩ <;> try (change (throw (IO.userError "expected one committed evaluator journal row") : EIO IO.Error Bool) v = .ok true t at checked; exact False.elim (Hydra.WP.EIO.throw_ok_absurd checked))
  rename_i checks header limit; obtain ⟨observed, rfl⟩ := Hydra.WP.EIO.pure_ok checked
  simp only [Bool.and_eq_true_iff, beq_iff_eq, Materialize.ReportReader.matches] at checks observed header; change row.ordinal = r.ordinal ∧ _ at observed
  obtain ⟨partition, parsed, _, authority, number, store, origin⟩ := route_fields routeEq; simp only [and_assoc] at checks
  obtain ⟨shard, invocation, _, _, _, _, assigned, _, owner⟩ := checks; rw [origin] at assigned; dsimp only at received; rw [origin] at received
  refine ⟨route.chunk, route.worker, row.report, parent, shard, partition, observed.2, owner, assigned,
    ⟨_, _, _, _, parsed, authority, number, store, connect, received, by rw [header.1.1, origin]; rfl, by rw [header.1.2, origin], header.2,
      by rw [rows, ← observed.1], fun terminal member => by rw [Option.mem_def.mp member] at limit; simpa using limit⟩,
    fun cursor attempt source rowAt => ⟨⟨parent ▸ invocation, partition, assigned.symm, attempt, source⟩, parent, shard.symm, rfl, row.report, rowAt, observed.2⟩⟩

/-- One attempt to admit the submitted physical report through the SQLite
port configured by the controller. The returned report can be an earlier
producer's canonical citation. -/
public def ReportCall (config : Config E) (exe db : System.FilePath) (report : SQLite.Report)
    (reply : SQLite.ReportResult) (s t : World) : Prop :=
  SQLite.acceptReport exe db (some (Materialize.checkReport config.reader)) report none s = .ok reply t

namespace ReportCall
variable {exe db : System.FilePath} {canonical : SQLite.Report}

/-- The installed controller uses this exact report call on the store path
returned by initialization. The service may reopen an existing database. -/
public theorem installed {path : System.FilePath} {realizations : Materialize.RegistrationRegistry}
    {service : IetsRun.Service E} {a b : World}
    (opened : IetsRun.openSQLite exe path c realizations a = .ok service b) :
    ∃ db, ∀ report reply s t, service.authority.acceptReport report s = .ok reply t ↔
      ReportCall c exe db report reply s t := by
  unfold IetsRun.openSQLite at opened; split at opened <;> try exact False.elim (Hydra.WP.EIO.throw_bind_ok_absurd opened)
  dsimp only at opened; obtain ⟨registry, _, port, tail⟩ := Hydra.WP.EIO.bind_ok opened; generalize c.initialScopes = scopes at tail; cases scopes <;> dsimp only at tail
  case' some scopes => split at tail <;> try exact False.elim (Hydra.WP.EIO.throw_bind_ok_absurd tail)
  all_goals
    obtain ⟨registration, _, _, installed⟩ := Hydra.WP.EIO.bind_ok tail; split at installed <;> try exact False.elim (Hydra.WP.EIO.throw_bind_ok_absurd installed)
    obtain ⟨checkpoints, _, _, sealing⟩ := Hydra.WP.EIO.bind_ok installed; obtain ⟨seals, _, _, returned⟩ := Hydra.WP.EIO.bind_ok sealing
    obtain ⟨hr, _⟩ := Hydra.WP.EIO.pure_ok returned; cases hr; unfold SQLite.openRegistry at port; obtain ⟨db, _, _, linked⟩ := Hydra.WP.EIO.bind_ok port
    obtain ⟨hl, _⟩ := Hydra.WP.EIO.pure_ok linked; cases hl; exact ⟨db, fun _ _ _ _ => Iff.rfl⟩

/-- The physical receipt lookup, before any producer read. -/
public def Lookup (exe db : System.FilePath) (report : SQLite.Report)
    (reply : Option SQLite.ReportResult) (s t : World) : Prop :=
  SQLite.lookupReport exe db report none s = .ok reply t

/-- The controller consulted the live scope and its configured verifier. -/
public def ScopeCheck (config : Config E) (exe db : System.FilePath) (report : SQLite.Report)
    (scope : String) (s t : World) : Prop :=
  SQLite.reportScope exe db (some (Materialize.checkReport config.reader)) report none s =
    .ok (some scope) t

/-- The observed result of the guarded write, including any concurrent winner.
A returned tag alone supplies no proof of durability or history continuity. -/
public def Decision (exe db : System.FilePath) (report : SQLite.Report) (scope : Option String)
    (reply : SQLite.ReportResult) (s t : World) : Prop :=
  SQLite.commitReport exe db report scope none s = .ok reply t

/-- A prior receipt can be recovered even with an unrelated or unavailable
producer configuration. No fresh check or subsequent write is needed. -/
public theorem replay (hit : Lookup exe db r (some (.replayed canonical)) s t)
    (config : Config E) : ReportCall config exe db r (.replayed canonical) s t := by
  unfold ReportCall SQLite.acceptReport; exact Hydra.WP.EIO.bind_ok_iff.mpr ⟨_, t, hit, Hydra.WP.EIO.pure_eq _ _⟩

/-- Two properties of the SQLite queries and their decoded responses are
explicit premises. Lookup never announces a fresh recording. The transaction
cannot record a fresh row without a checked scope. Replay remains possible
at either step. The journal check concerns the submitted physical citation. -/
public theorem recorded
    (lookupNeverRecords : ∀ u, ¬ Lookup exe db r (some (.recorded canonical)) s u)
    (scopeRequired : ∀ u, ¬ Decision exe db r none (.recorded canonical) u t)
    (returned : ReportCall c exe db r (.recorded canonical) s t) :
    ∃ u v w scope,
      Lookup exe db r none s u ∧ ScopeCheck c exe db r scope u w ∧
      ReportChecked c ⟨r.shard, scope⟩ r v w ∧
      Decision exe db r (some scope) (.recorded canonical) w t := by
  unfold ReportCall SQLite.acceptReport at returned; obtain ⟨prior, u, lookup, next⟩ := Hydra.WP.EIO.bind_ok returned
  rcases prior with _ | prior <;> try (obtain ⟨hn, rfl⟩ := Hydra.WP.EIO.pure_ok next; cases hn; exact (lookupNeverRecords _ lookup).elim)
  obtain ⟨scope?, w, checked, written⟩ := Hydra.WP.EIO.bind_ok next
  rcases scope? with _ | scope
  · exact (scopeRequired _ written).elim
  have verifiedScope := checked; unfold SQLite.reportScope SQLite.reportScopeM at checked; rw [Hydra.WP.OptionT.readerT_mk_some_bind, Hydra.WP.OptionT.readerT_read_bind] at checked
  obtain ⟨line, m, _, tail⟩ := optionT_readerT_io_bind_some checked; obtain ⟨_, tail⟩ := optionT_readerT_guard_bind_some tail
  obtain ⟨value, v, _, verified⟩ := optionT_readerT_lift_bind_some tail; obtain ⟨ok, finish', observed, result⟩ := optionT_readerT_lift_bind_some verified
  obtain ⟨hok, result⟩ := optionT_readerT_guard_bind_some result; subst ok
  simp only [pure_bind, guard, ↓reduceIte, Hydra.WP.OptionT.run_pure, Hydra.WP.ReaderT.run_pure] at result
  obtain ⟨hr, hfw⟩ := Hydra.WP.EIO.pure_ok result; cases hr; rw [hfw] at observed
  exact ⟨u, v, w, scope, lookup, verifiedScope, observed, written⟩
end ReportCall
/-- Positive facts observed across reads, independent of order, multiplicity
and the availability of terminal markers. -/
public def positives (views : List (JournalView c)) : Set (List String × String) :=
  {p | ∃ view ∈ views, ∃ i, view.Emits i p.1 p.2}
variable {views : List (JournalView c)} {allowed : Semantics}

/-- Pairwise extension inside the permitted family suffices for a common
interpretation of any finite collection of independently valid prefixes. -/
public theorem common (possible : (allowed c.input).Nonempty)
    (combine : DirectedOn Preserves (allowed c.input))
    (valid : ∀ view ∈ views, view.Sound allowed) :
    ∃ reference ∈ allowed c.input, ∀ p ∈ positives views, reference p.1 = .present p.2 := by
  obtain ⟨answer, permitted, explains⟩ := common_of_directed (observed := fun view name fact => ∃ i, view.Emits i name fact) (views := views) possible combine
    (by intro view member; obtain ⟨_, ref, permitted, emits⟩ := valid view member; exact ⟨ref, permitted, fun name fact ⟨i, found⟩ => (emits i name fact found).2⟩)
  exact ⟨answer, permitted, fun _ ⟨view, member, found⟩ => explains view member _ _ found⟩

/-- Contradictory duplicates refute the premises, including within one journal. -/
public theorem consistent (possible : (allowed c.input).Nonempty)
    (combine : DirectedOn Preserves (allowed c.input))
    (valid : ∀ view ∈ views, view.Sound allowed) :
    Set.InjOn Prod.fst (positives views) := by
  obtain ⟨_, _, ref⟩ := common possible combine valid; rintro ⟨x, a⟩ ha ⟨y, b⟩ hb (h : x = y); subst y; exact Prod.ext rfl (Outcome.present.inj ((ref _ ha).symm.trans (ref _ hb)))
variable {obs : Observation} {coverage : Sealing.Coverage} {cert : Sealing.CertifiedCoverage} {m : Manifest}
private theorem assignment_eq {a b : SQLite.Assignment} (h : a.epoch = b.epoch) (w : some a.worker = some b.worker) :
    a = b := by cases a; cases b; simp_all
/-- Recover the exact child for an entry's settlement. -/
private theorem reconciled (checked : obs.certify coverage = some cert) {entry : SQLite.Entry} (member : entry ∈ obs.frontier.entries)
    {report : SQLite.Report} (physical : report ∈ obs.physical) {s e : String} {children : Array SQLite.Obligation}
    (terminal : entry.terminal = some (.settle report.shard report.assignment s e children)) :
    ∃ child ∈ coverage.children, report ∈ child.positives := by
  have matched := Sealing.checked_entry checked member; obtain ⟨child, found, _, _, shard, epoch, worker, contains⟩ := Sealing.Observation.certify_reconciles_positives checked member
  refine ⟨child, found, (contains report).mpr ⟨physical, ?_⟩⟩
  cases settlement : Sealing.settledUnder entry with
  | none => simp [Sealing.matchesEntry, settlement] at matched
  | some p =>
    obtain ⟨ident, stamp, writer, _, _, _, settled⟩ := Sealing.settlementBinding settlement; rw [terminal] at settled; have same := SQLite.Command.settle.inj (Option.some.inj settled)
    exact ⟨same.1.trans (ident.trans shard.symm), same.2.1.trans (assignment_eq (stamp.trans epoch.symm) (writer.trans worker.symm))⟩
/-- Physical replay correspondence required for each child. Connect retained
ordinals and assignments to the completed cursor independently of the
meaning of the jobs. -/
public def JournalView.Replays (view : JournalView c) (child : ChildReplay) : Prop :=
  child.parent = c.parent ∧ child.obligation = view.scope ∧
    child.citation.shard = view.scope.id ∧ child.citation.assignment = view.assignment ∧
    child.citation.invocation = view.cursor.attempt.invocation ∧
    child.citation.attempt = view.cursor.attempt.number ∧
    child.citation.reportCount = view.cursor.next ∧ view.cursor.outcome = some .completed ∧
    ∀ row ∈ child.positives, view.Cites row

/-- Scope of the finite request. -/
public def requested (manifest : Manifest) : Set (List String) :=
  {name | ∃ item ∈ manifest.required, item.name = name}

/-- Erase only the citation on a present report. -/
public def lookup (manifest : Manifest) (observation : Observation) : Answer :=
  fun name => match observation.lookup manifest.member name with
    | .present row => .present row.fact
    | .absent => .absent
    | .unknown => .unknown
    | .error e => nomatch e

/-- Required facts survive even when the settled replay and first citation
come from distinct assignments. -/
public theorem recovered
    (closed : m.certify obs = some cert.evidence)
    (checked : obs.certify coverage = some cert)
    (backed : ∀ child ∈ coverage.children, ∃ view ∈ views, view.Replays child)
    {name : List String} (required : name ∈ requested m) :
    ∃ first latest : SQLite.Report, obs.lookup m.member name = .present first ∧
      first.parent = obs.frontier.parent ∧ latest ∈ obs.physical ∧
      latest.name = name ∧ latest.fact = first.fact ∧
      (∃ entry ∈ obs.frontier.entries, ∃ s e successors, entry.terminal =
        some (.settle latest.shard latest.assignment s e successors)) ∧
      ∃ child ∈ coverage.children, latest ∈ child.positives ∧
        ∃ view ∈ views, view.Replays child ∧ view.Cites latest := by
  have bound : obs.frontier.parent.root.scope = m.evidence ∧ cert.evidence = m.evidence := by
    unfold Manifest.certify at closed; split at closed <;> try contradiction
    exact ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp (by assumption)).1, (Option.some.inj closed).symm⟩
  have covered : m.member obs.frontier.parent cert.evidence name = true := by
    obtain ⟨job, mem, same⟩ := required; simp only [Manifest.member, bound.1, bound.2, beq_self_eq_true, Bool.true_and]
    obtain ⟨i, h, rfl⟩ := Array.mem_iff_getElem.mp mem; exact Array.any_eq_true.mpr ⟨i, h, beq_iff_eq.mpr same⟩
  obtain ⟨_, first, _, _, found, parent, _, latest, entry, _, _, _, physical, _, key, fact, member, terminal⟩ := Manifest.certify_requires_positive closed covered
  obtain ⟨child, hc, hr⟩ := reconciled checked member physical terminal; obtain ⟨view, hv, evidence⟩ := backed child hc; have ⟨_, _, _, _, _, _, _, _, witnessed⟩ := evidence; exact ⟨first, latest, by simp [Sealing.Observation.lookup, found], parent, physical, key, fact, ⟨entry, member, _, _, _, terminal⟩, child, hc, hr, view, hv, evidence, witnessed latest hr⟩

/-- Reconcile the executable first-citation lookup and the merged positive
graph with one permitted answer throughout the finite positive manifest.
The witnesses may include superseded attempts and concurrent prefixes. -/
public theorem completed (possible : (allowed c.input).Nonempty)
    (combine : DirectedOn Preserves (allowed c.input))
    (valid : ∀ view ∈ views, view.Sound allowed)
    (parent : obs.frontier.parent = c.parent)
    (closed : m.certify obs = some cert.evidence)
    (checked : obs.certify coverage = some cert)
    (backed : ∀ child ∈ coverage.children, ∃ view ∈ views, view.Replays child) :
    ∃ reference ∈ allowed c.input,
      Set.EqOn (lookup m obs) reference (requested m) ∧
      (∀ p ∈ positives views, reference p.1 = .present p.2) ∧
      ∀ name ∈ requested m, ∃ first : SQLite.Report,
        obs.lookup m.member name = .present first ∧ first.parent = c.parent ∧
        ∀ fact, (name, fact) ∈ positives views ↔ fact = first.fact := by
  obtain ⟨ref, permitted, explains⟩ := common possible combine valid
  have witnesses : ∀ name ∈ requested m, ∃ first : SQLite.Report, obs.lookup m.member name = .present first ∧ first.parent = c.parent ∧ (name, first.fact) ∈ positives views := by
    intro name required; obtain ⟨first, latest, answer, bound, _, same, fact, _, _, _, _, view, hv, _, cites⟩ := recovered closed checked backed required
    have emits := cites.2.2.2; rw [same, fact] at emits; exact ⟨first, answer, bound.trans parent, view, hv, latest.ordinal, emits⟩
  refine ⟨ref, permitted, ?_, explains, ?_⟩
  · intro name hn; obtain ⟨first, answer, _, positive⟩ := witnesses name hn; simp [lookup, answer, explains _ positive]
  · intro name hn; obtain ⟨first, answer, bound, positive⟩ := witnesses name hn; exact ⟨first, answer, bound, fun fact => ⟨fun found => Outcome.present.inj ((explains _ found).symm.trans (explains _ positive)), fun eq => eq.symm ▸ positive⟩⟩

/-- A positive can be interpreted before a successful receipt. The caller
links canonical rows to validated journal prefixes or replays. -/
public theorem open_refinement (possible : (allowed c.input).Nonempty)
    (combine : DirectedOn Preserves (allowed c.input))
    (valid : ∀ view ∈ views, view.Sound allowed)
    (unsealed : obs.receipt = none)
    (cited : ∀ row ∈ obs.canonical, ∃ view ∈ views, view.Cites row) (manifest : Manifest) :
    ∃ reference ∈ allowed c.input,
      Distributed.knownGraph (lookup manifest obs) Set.univ ⊆
        Distributed.knownGraph reference Set.univ := by
  obtain ⟨ref, permitted, explains⟩ := common possible combine valid; refine ⟨ref, permitted, ?_⟩; rintro ⟨name, answer⟩ member; obtain ⟨scope, rfl, known⟩ := Distributed.mem_knownGraph_iff.mp member; refine Distributed.mem_knownGraph_iff.mpr ⟨scope, ?_, known⟩
  cases h : obs.canonical.find? (·.name == name) with
  | none => exact (known (by simp [lookup, Sealing.Observation.lookup, h, Sealing.covers, unsealed])).elim
  | some row =>
    obtain ⟨view, hv, _, _, _, emits⟩ := cited row (Array.mem_of_find?_eq_some h)
    have hname : row.name = name := beq_iff_eq.mp (Array.find?_some (a := row) h)
    rw [hname] at emits
    simp [lookup, Sealing.Observation.lookup, h, explains (name, row.fact) ⟨view, hv, row.ordinal, emits⟩]

/-- Missing requested positives prevent joint certification. -/
public theorem missing (backed : ∀ child ∈ coverage.children, ∃ view ∈ views, view.Replays child)
    {name : List String} (required : name ∈ requested m)
    (silent : ∀ fact, (name, fact) ∉ positives views) :
    ¬ ∃ candidate : Sealing.CertifiedCoverage, m.certify obs = some candidate.evidence ∧
      obs.certify coverage = some candidate := by
  rintro ⟨candidate, closed, checked⟩; obtain ⟨_, latest, _, _, _, same, _, _, _, _, _, view, hv, _, cites⟩ := recovered closed checked backed required; have emits := cites.2.2.2; rw [same] at emits; exact silent _ ⟨view, hv, latest.ordinal, emits⟩

/-- A positive announced before a takeover and the eventual normalized
lookup agree on the requested name. The family must include both the
historical prefix and the successful replacement replays. -/
public theorem replacement (possible : (allowed c.input).Nonempty)
    (combine : DirectedOn Preserves (allowed c.input))
    (valid : ∀ view ∈ views, view.Sound allowed)
    (parent : obs.frontier.parent = c.parent)
    (closed : m.certify obs = some cert.evidence)
    (checked : obs.certify coverage = some cert)
    (backed : ∀ child ∈ coverage.children, ∃ view ∈ views, view.Replays child)
    {before : Observation} {name : List String} {old : SQLite.Report}
    (required : name ∈ requested m)
    (visible : before.lookup m.member name = .present old)
    (historical : ∃ view ∈ views, view.Cites old) :
    lookup m obs name = lookup m before name := by
  obtain ⟨_, _, exactOn, explains, _⟩ := completed possible combine valid parent closed checked backed; obtain ⟨view, hv, _, _, _, emits⟩ := historical
  rw [Sealing.Observation.lookup_denotes, Discovery.lookup_present_iff, Sealing.Observation.discovery] at visible; obtain ⟨row, found, eq⟩ := Option.map_eq_some_iff.mp visible; cases eq
  have hname : old.name = name := beq_iff_eq.mp (Array.find?_some (a := old) found)
  rw [hname] at emits; rw [exactOn required]; exact (explains (name, old.fact) ⟨view, hv, old.ordinal, emits⟩).trans (by simp [lookup, Sealing.Observation.lookup, found])

/-- Two disjoint positives, each permitted on its own, need not be
permitted together. Neither name is disputed by another positive. -/
public theorem independent_is_insufficient :
    ∃ left right : Answer,
      left ["a"] = .present "A" ∧ right ["b"] = .present "B" ∧
      left ["b"] = .unknown ∧ right ["a"] = .unknown ∧
      ¬ ∃ ref ∈ ({left,right} : Set Answer),
        ref ["a"] = .present "A" ∧ ref ["b"] = .present "B" := by
  let left : Answer := fun n => if n = ["a"] then .present "A" else .unknown; let right : Answer := fun n => if n = ["b"] then .present "B" else .unknown
  refine ⟨left, right, rfl, rfl, rfl, rfl, ?_⟩; rintro ⟨ref, member, a, b⟩
  rcases Set.mem_insert_iff.mp member with rfl | h <;> try cases b
  rw [Set.mem_singleton_iff.mp h] at a; cases a

end Hydra.Controller.ShardAuthority.Refinement
