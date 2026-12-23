module

public import HydraRegistryShardSQLite.IetsCoverage
public import HydraRegistryShardSQLite.IetsRun
public import HydraRegistryShardSQLite.Sealing
public import HydraEvaluationLaws.Remote.Poll
public import HydraEvaluationLaws.Execution.DistributedEvaluation
public import HydraEvaluationLaws.Execution.ShardAuthority
public import HydraFoundationProof.WP
import Batteries.Lean.LawfulMonad
import Init.Internal.Order.While
import all HydraEvaluation.IetsJournal.Reader
import all HydraEvaluationApi.Journal
import all HydraEvaluationApi.Remote
import all HydraEvaluationShards.ParallelEvaluation
import all HydraRegistryShardSQLite.IetsCoverage
import all HydraRegistryShardSQLite.IetsRun
import all HydraRegistryShardSQLite.ReplayCheckpoint
import all HydraRegistryShardSQLite.Registry
import all HydraRegistryShardSQLite.Sealing
import all HydraRegistryShards.ShardAuthority.Materialize
public import HydraRegistryShardSQLiteLaws.ShardAuthority.Refinement.Core
import all HydraRegistryShardSQLiteLaws.ShardAuthority.Refinement.Core

namespace Hydra.Controller.ShardAuthority.Refinement

open Hydra.Evaluator Hydra.Evaluation Hydra.WP Std.WP
open IetsCoverage (Manifest)
open IetsRun (Config)
open Sealing (Observation ChildReplay)
open scoped Hydra.WP
set_option experimental.vcgen true
variable {E : Type} {c : Config E}
variable {scope : SQLite.Obligation} {r : SQLite.Report} {s t : World}

section
open ReplayCheckpoint

open Remote.PageHistory IetsJournal

/-- Read an ordinary report at its stored ordinal, retaining the original line. -/
@[expose] public def DecodedRow (raw : Journal.ReportAt ByteArray) (typed : Journal.ReportAt ParallelEvaluation.Row) : Prop :=
  ∃ report line, decodeReport raw.report = .ok (report, line) ∧ typed = ⟨raw.ordinal, .report report line⟩

/-- A successful ordinary read with a terminal preserves the raw page's
coordinates, order and count and decodes each row and the marker. -/
private theorem ordinary_page
    {raw : Journal.Reader ByteArray ByteArray ByteArray} {chunk : Fin c.geometry.count} {origin : ParallelEvaluation.Attribution}
    {attempt : Journal.Attempt} {start limit : Nat} {page : Journal.Page ByteArray ParallelEvaluation.Row TerminalOutcome}
    {terminal : Journal.Terminal TerminalOutcome} (ordinary : c.input.inventoryRowLimit = none)
    (read : (ParallelEvaluation.readerFor c.input chunk origin raw).readPage attempt start limit s = .ok (.page page) t)
    (closed : page.terminal = some terminal) :
    ∃ rows bytes observed,
      raw.readPage attempt start limit s = .ok (.page ⟨page.attempt, page.source, page.start, rows, some ⟨terminal.reportCount, bytes⟩⟩) t ∧
      rows.toList.Forall₂ DecodedRow page.reports.toList ∧ decodeObservedTerminal page.attempt page.source bytes = .ok observed ∧
      terminal.outcome = observed.outcome := by
  simp only [ParallelEvaluation.readerFor, ordinary, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    readWith, payloadDecoder, Remote.PayloadDecoder.reader] at read
  have houter : ∃ p : Journal.Page ByteArray ByteArray ByteArray, ∃ u rs w m,
      raw.readPage attempt start limit s = .ok (.page p) u ∧
      (p.reports.mapM fun (entry : Journal.ReportAt ByteArray) => do
        let report ← IO.ofExcept ((Except.mapError fun error => s!"cannot read Iets report at ordinal {entry.ordinal}: {error}") do
          let __x ← decodeReport entry.report; pure (ParallelEvaluation.Row.report __x.1 __x.2))
        return (⟨entry.ordinal, report⟩ : Journal.ReportAt ParallelEvaluation.Row)) u = .ok rs w ∧
      (p.terminal.mapM fun (marker : Journal.Terminal ByteArray) => do
        let outcome ← IO.ofExcept (do
          let outcome ← ((fun outcome : ObservedTerminal => outcome.outcome) <$>
            decodeObservedTerminal p.attempt p.source marker.outcome).mapError fun error => s!"cannot read Iets terminal observation: {error}"
          unless outcome.validReportCount marker.reportCount do throw "a prelaunch refusal must have zero reports"
          return outcome)
        return (⟨marker.reportCount, outcome⟩ : Journal.Terminal TerminalOutcome)) w = .ok m t ∧
      page = ⟨p.attempt, p.source, p.start, rs, m⟩ := by
    generalize hmap : (@Array.mapM (Journal.ReportAt ByteArray) (Journal.ReportAt ParallelEvaluation.Row) IO _ : _) = mapFn at read
    apply Triple.of_ok read; vcgen <;> simp_all
  obtain ⟨p, u, rs, w, m, first, decoded, observed, rfl⟩ := houter; dsimp only at closed; subst m
  obtain ⟨hsz, hi, rfl⟩ := Hydra.WP.Array.mapM_EIO_ok DecodedRow (fun x y u v d => by
    cases hd : decodeReport x.report with
    | error => rw [hd] at d; simp only [Except.mapError, Hydra.WP.IO.ofExcept_eq] at d; exact (Hydra.WP.EIO.throw_bind_ok_absurd d).elim
    | ok pair => obtain ⟨report, line⟩ := pair; rw [hd] at d; simp only [Except.mapError] at d; apply Triple.of_ok d; vcgen <;> simp_all [DecodedRow]) decoded
  have rows : p.reports.toList.Forall₂ DecodedRow rs.toList :=
    List.forall₂_iff_get.mpr ⟨hsz, fun i hx hy => by simpa only [List.get_eq_getElem, Array.getElem_toList] using hi i hx hy⟩
  cases term : p.terminal with
  | none => rw [term] at observed; cases (Hydra.WP.EIO.pure_ok observed).1
  | some marker =>
    rw [term] at observed; dsimp only [Option.mapM] at observed; rw [map_eq_pure_bind] at observed
    have hobs : ∃ obs, decodeObservedTerminal p.attempt p.source marker.outcome = .ok obs ∧ terminal = ⟨marker.reportCount, obs.outcome⟩ ∧ u = t := by
      apply Triple.of_ok observed; vcgen
      cases he : decodeObservedTerminal p.attempt p.source marker.outcome with
      | error => simp [he, Except.mapError, bind, Except.bind] at *
      | ok obs => refine ⟨obs, rfl, ?_⟩; simp [he, Except.mapError, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at *; split at * <;> simp_all
    obtain ⟨obs, he, htermEq, rfl⟩ := hobs; cases htermEq
    refine ⟨p.reports, marker.outcome, obs, ?_, rows, he, rfl⟩; rw [first]; cases p; cases term; rfl

/-- Bytes actually read by an ordinary resumed pass, in order. The same
store acknowledgments link the raw calls to the decoded pages. -/
public inductive ByteSuffix (store : Store) (request : Request)
    (raw : Journal.Reader ByteArray ByteArray ByteArray) (attempt : Journal.Attempt) (source : ByteArray)
    (count : Nat) (closed : ByteArray) (outcome : String) (marker : TerminalOutcome → Option String)
    (inspect : ParallelEvaluation.Row → Option (Option (List String × String))) (limit : Nat) :
    Nat → World → World → List ByteArray → Prop where
  /-- At a completed cursor this pass reads no further bytes. -/
  | done {s : World} : ByteSuffix store request raw attempt source count closed outcome marker inspect limit count s s []
  /-- Decode one raw page in order and resume after its last row. -/
  | page {start : Nat} {s u v t : World} {remaining : List ByteArray}
      {rows : Array (Journal.ReportAt ByteArray)} {typed : Array (Journal.ReportAt ParallelEvaluation.Row)}
      {observed : ObservedTerminal}
      (read : raw.readPage attempt start (min limit (count - start)) s = .ok (.page ⟨attempt, source, start, rows, some ⟨count, closed⟩⟩) u)
      (decoded : rows.toList.Forall₂ DecodedRow typed.toList)
      (progress : 0 < typed.size) (bounded : typed.size ≤ min limit (count - start))
      (ordinals : (typed.zipIdx.all fun (row, i) => row.ordinal == start + i) = true)
      (sealRead : decodeObservedTerminal attempt source closed = .ok observed)
      (accepted : marker observed.outcome = some outcome)
      (advanced : PageAdvance store request count outcome inspect ⟨attempt, source, start, typed, some ⟨count, observed.outcome⟩⟩ u v)
      (tail : ByteSuffix store request raw attempt source count closed outcome marker inspect limit (start + typed.size) v t remaining) :
      ByteSuffix store request raw attempt source count closed outcome marker inspect limit start s t
        (rows.toList.map (·.report) ++ remaining)

/-- At the ordinary checkpoint call inside replayChecked, a sealed nonempty
history protects the exact first JSONL record and the marker used to load
the cursor. The deployment supplies protection and the raw probe association. -/
private theorem checkpoint_report
    {store : Store} {request : Request} {pageLimit budget : Nat} {result : ReplayCheckpoint.Result}
    {raw : Journal.Reader ByteArray ByteArray ByteArray} {chunk : Fin c.geometry.count} {origin : ParallelEvaluation.Attribution}
    {identity : JournalBinding.Identity} {state : Hydra.AuthorityPromotion.State Entry}
    {source bytes closed : ByteArray} {rest : List ByteArray} {marker : TerminalOutcome → Option String}
    {inspect : ParallelEvaluation.Row → Option (Option (List String × String))}
    (ordinary : c.input.inventoryRowLimit = none) (protectedAt : Covered state identity.producerAttempt ⟨source, bytes :: rest, some closed⟩)
    (provider : Probe state raw identity.producerAttempt s)
    (run : store.verify request (fun key => pure (if key == identity then some (ParallelEvaluation.readerFor c.input chunk origin raw) else none))
      marker inspect pageLimit budget s = .ok result t) (available : result ≠ .unavailable) :
    JournalBinding.Identity.parse request.assignment.worker = .ok identity ∧
    identity.source = some source ∧ ∃ report line observed job outcome v,
      raw.readPage identity.producerAttempt 0 1 s = .ok (.page ⟨identity.producerAttempt, source, 0, #[⟨0, bytes⟩], some ⟨rest.length + 1, closed⟩⟩) v ∧
      decodeReport bytes = .ok (report, line) ∧ decodeObservedTerminal identity.producerAttempt source closed = .ok observed ∧
      inspect (.report report line) = some job ∧ marker observed.outcome = some outcome ∧
      CheckpointLoad store request (job.map fun (name, fact) =>
        ⟨request.parent, request.obligation.id, request.assignment, 0, name, fact⟩).toArray (rest.length + 1) outcome v ∧
      ∀ witness, result = .verified witness →
        VerifiedSuffix store request (ParallelEvaluation.readerFor c.input chunk origin raw)
          identity.producerAttempt source (rest.length + 1) outcome marker inspect pageLimit budget
          (job.map fun (name, fact) => ⟨request.parent, request.obligation.id, request.assignment, 0, name, fact⟩).toArray witness v t := by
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
  rcases shape with ⟨empty, _⟩ | ⟨_, row, job, one, inspected, hpos⟩; · cases empty
  cases one; rw [hpos] at loaded suffix
  refine ⟨parsed, src.trans (congrArg some (binding.symm.trans src')), report, line, obs, job, outcome, v, first, hd, he, inspected, mark, loaded, ?_⟩
  rw [← src', binding]; exact fun witness verified => suffix witness verified (Nat.succ_pos _)

/-- A covered result from the decision callback used by openSQLite with
ordinary checkpointing enabled. This starts at the callback, before any
subsequent attempt to commit its decision. -/
public def CoveredDecision (config : Config E) (store : Store) (manifest : Manifest) (obs : Observation)
    (coverage : Sealing.Coverage) (s t : World) : Prop :=
  config.input.inventoryRowLimit = none ∧ config.incrementalManifest = some manifest ∧
  config.checkDecision (some (store, manifest)) obs s = .ok (.covered coverage) t

/-- One iteration of the configured ordinary verifier. A connection must
be obtained for the retained identity at this occurrence of the entry. -/
@[expose] public def CheckpointCall (config : Config E) (store : Store) (manifest : Manifest)
    (obs : Observation) (entry : SQLite.Entry) (child : ChildReplay) (s t : World) : Prop :=
  ∃ assignment a b next chunk identity origin calls u witness,
    let settlement := SQLite.Command.settle entry.obligation.id assignment a b next
    let request : Request := ⟨obs.frontier.parent, entry.obligation, assignment, settlement, "hydra.iets.ordinary-manifest-replay.v2"⟩
    let marker := fun outcome => if manifest.complete obs.frontier.parent entry.obligation #[] outcome then some "completed" else none
    let inspect := fun (row : ParallelEvaluation.Row) => do
      let (r, _) ← row.report?; guard (ParallelEvaluation.reportInScope config.geometry chunk r && manifest.allowsReport r)
      return Materialize.positiveProjection r
    entry.terminal = some settlement ∧ config.chunkFor entry.obligation = some chunk ∧
    JournalBinding.Identity.parse assignment.worker = .ok identity ∧ Materialize.workerIdentity origin = assignment.worker ∧
    (∃ profile, origin = ParallelEvaluation.attributionFor config.input chunk identity.producerAttempt
      profile identity.authority identity.originStore) ∧
    config.connect identity s = .ok (some calls) u ∧
    store.verify request (fun key => pure (if key == identity then some (ParallelEvaluation.readerFor config.input chunk origin calls.reader) else none))
      marker inspect (min config.pageReports (calls.maxPageReports.getD config.pageReports)) config.replayReports u = .ok (.verified witness) t ∧
    obs.checkpointReplay witness = some child

/-- Ordered replay of the observed frontier. Each occurrence consumes the
output state of its predecessor and contributes exactly one child. -/
public inductive FrontierCalls (config : Config E) (store : Store) (manifest : Manifest)
    (obs : Observation) : List SQLite.Entry → List ChildReplay → World → World → Prop where
  /-- No entries require no calls. -/
  | nil {s : World} : FrontierCalls config store manifest obs [] [] s s
  /-- A verified occurrence is followed by the remaining calls. -/
  | cons {entry entries child children s u t} (call : CheckpointCall config store manifest obs entry child s u)
      (tail : FrontierCalls config store manifest obs entries children u t) :
      FrontierCalls config store manifest obs (entry :: entries) (child :: children) s t

/-- The covered ordinary callback verifies the entire supplied frontier
in order, before asking the configured certificate policy. -/
private theorem covered_frontier {store : Store} {manifest : Manifest} {obs : Observation} {coverage : Sealing.Coverage}
    (decision : CoveredDecision c store manifest obs coverage s t) :
    obs.frontier.parent = c.parent ∧ ∃ w, FrontierCalls c store manifest obs obs.frontier.entries.toList coverage.children.toList s w ∧
      c.certify obs w = .ok (some coverage.evidence) t := by
  obtain ⟨_, _, callback⟩ := decision
  have hdec : ∃ children selected w, c.replayChecked obs (some (store, manifest)) s = .ok (.ok (children, selected)) w ∧
      selected = true ∧ c.certify obs w = .ok (some coverage.evidence) t ∧ coverage.children = children := by
    apply Triple.of_ok callback; unfold IetsRun.Config.checkDecision; vcgen <;> simp_all; cases ‹_ = coverage›; simp_all
  obtain ⟨children, selected, w, run, hsel, certify, hchildEq⟩ := hdec; subst selected; rw [hchildEq]
  unfold IetsRun.Config.replayChecked IetsRun.Config.replayCheckedM at run; rw [Hydra.WP.ReaderT.run_read_bind] at run; dsimp only at run
  split at run <;> try (obtain ⟨_, ⟨⟩⟩ := Hydra.WP.ReaderT.exceptT_throw_bind_error run)
  rename_i parent; simp at parent; refine ⟨parent.1, w, ?_, certify⟩
  clear callback hchildEq certify; rw [← Array.forIn_toList] at run
  generalize obs.frontier.entries.toList = entries at run ⊢; generalize hp : (#[] : Array ChildReplay) = prefixChildren at run
  suffices ∃ suffixChildren, children.toList = prefixChildren.toList ++ suffixChildren ∧ FrontierCalls c store manifest obs entries suffixChildren s w by
    obtain ⟨suffixChildren, eq, calls⟩ := this; simp [← hp] at eq; exact eq.symm ▸ calls
  clear hp; induction entries generalizing prefixChildren s with
  | nil =>
    simp only [List.forIn_nil, pure_bind, Std.HashMap.isEmpty_empty, ↓reduceIte, Hydra.WP.ReaderT.run_pure, Hydra.WP.ExceptT.run_pure] at run
    obtain ⟨hp, rfl⟩ := Hydra.WP.EIO.pure_ok run; cases (Prod.mk.inj (Except.ok.inj hp)).1; exact ⟨[], by simp, .nil⟩
  | cons entry entries ih =>
    rw [Hydra.WP.ReaderT.run_bind] at run; obtain ⟨acc, z, loop, finish⟩ := Hydra.WP.ExceptT.bind_ok run
    rw [List.forIn_cons, Hydra.WP.ReaderT.run_bind] at loop; obtain ⟨step, y, action, yielded⟩ := Hydra.WP.ExceptT.bind_ok loop
    cases settled : entry.terminal with
    | none => rw [settled] at action; obtain ⟨_, ⟨⟩⟩ := Hydra.WP.ReaderT.exceptT_throw_bind_error action
    | some terminal =>
      rw [settled] at action; cases terminal with
      | claim | abandon => obtain ⟨_, ⟨⟩⟩ := Hydra.WP.ReaderT.exceptT_throw_bind_error action
      | settle shard assignment a b next =>
        dsimp only at action; split at action
        · rename_i shardEq; have : shard = entry.obligation.id := beq_iff_eq.mp shardEq; subst shard
          cases routeEq : c.route entry.obligation assignment with
          | error => rw [routeEq] at action; obtain ⟨_, ⟨⟩⟩ := Hydra.WP.ReaderT.exceptT_throw_bind_error action
          | ok route =>
            rw [routeEq, Hydra.WP.ReaderT.run_bind] at action
            obtain ⟨cs, u, connect0, rest⟩ := Hydra.WP.ExceptT.bind_ok action; have connect := Hydra.WP.ExceptT.lift_ok_iff.mp connect0
            rcases cs with _ | calls
            · obtain ⟨_, ⟨⟩⟩ := Hydra.WP.ReaderT.exceptT_throw_bind_error rest
            · rw [Hydra.WP.ReaderT.run_bind] at rest
              obtain ⟨ver, y', verify0, after⟩ := Hydra.WP.ExceptT.bind_ok rest; have verify := Hydra.WP.ExceptT.lift_ok_iff.mp verify0
              cases ver with
              | unavailable | paused => obtain ⟨_, ⟨⟩⟩ := Hydra.WP.ReaderT.exceptT_throw_bind_error after
              | verified witness =>
                dsimp only at after
                cases check : obs.checkpointReplay witness with
                | none => rw [check] at after; obtain ⟨_, ⟨⟩⟩ := Hydra.WP.ReaderT.exceptT_throw_bind_error after
                | some child =>
                  rw [check, Hydra.WP.ReaderT.run_pure, Hydra.WP.ExceptT.run_pure] at after
                  obtain ⟨ha, rfl⟩ := Hydra.WP.EIO.pure_ok after; cases ha
                  obtain ⟨chunk, parsed, worker, authority, attempt, originStore, origin⟩ := route_fields routeEq
                  obtain ⟨suffixChildren, eq, tail⟩ := ih (prefixChildren.push child)
                    (by rw [Hydra.WP.ReaderT.run_bind]; exact Hydra.WP.ExceptT.bind_ok_iff.mpr ⟨acc, z, yielded, finish⟩)
                  exact ⟨child :: suffixChildren, by simpa using eq,
                    .cons ⟨assignment, a, b, next, route.chunk, route.identity, route.origin, calls, u, witness,
                      settled, chunk, parsed, worker, ⟨route.worker.profile, by rw [origin, authority, attempt, originStore]⟩, connect, verify, check⟩ tail⟩
        · obtain ⟨_, ⟨⟩⟩ := Hydra.WP.ReaderT.exceptT_throw_bind_error action

/-- Repeated entries are counted once per occurrence. -/
public theorem FrontierCalls.length {store : Store} {manifest : Manifest} {obs : Observation}
    {entries : List SQLite.Entry} {children : List ChildReplay} (calls : FrontierCalls c store manifest obs entries children s t) :
    children.length = entries.length := by induction calls <;> simp_all

/-- Every supplied entry has a child verified by a call at some intermediate state. -/
public theorem FrontierCalls.listed {store : Store} {manifest : Manifest} {obs : Observation}
    {entries : List SQLite.Entry} {children : List ChildReplay} {entry : SQLite.Entry}
    (calls : FrontierCalls c store manifest obs entries children s t) (member : entry ∈ entries) :
    ∃ child ∈ children, ∃ u v, CheckpointCall c store manifest obs entry child u v := by
  induction calls with
  | nil => cases member
  | cons call _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨_, List.mem_cons_self, _, _, call⟩
    · obtain ⟨child, found, u, v, verified⟩ := ih later; exact ⟨child, List.mem_cons_of_mem _ found, u, v, verified⟩

/-- At any listed occurrence with a nonempty protected journal, recover
the raw opening probe and exact typed suffix at the connection's own state. -/
public theorem CheckpointCall.observed {store : Store} {manifest : Manifest} {obs : Observation} {entry : SQLite.Entry}
    {child : ChildReplay} {assignment : SQLite.Assignment} {a b : String} {next : Array SQLite.Obligation}
    {state : Hydra.AuthorityPromotion.State Entry} {source bytes closed : ByteArray} {rest : List ByteArray}
    (ordinary : c.input.inventoryRowLimit = none) (settled : entry.terminal = some (.settle entry.obligation.id assignment a b next))
    (authority : ∀ identity calls u, JournalBinding.Identity.parse assignment.worker = .ok identity →
      c.connect identity s = .ok (some calls) u → Covered state identity.producerAttempt ⟨source, bytes :: rest, some closed⟩ ∧
      Probe state calls.reader identity.producerAttempt u)
    (call : CheckpointCall c store manifest obs entry child s t) :
    let request : Request := ⟨obs.frontier.parent, entry.obligation, assignment, .settle entry.obligation.id assignment a b next, "hydra.iets.ordinary-manifest-replay.v2"⟩
    let marker := fun outcome => if manifest.complete obs.frontier.parent entry.obligation #[] outcome then some "completed" else none
    ∃ chunk identity origin calls u v report line observed witness,
      let inspect := fun (row : ParallelEvaluation.Row) => do
        let (r, _) ← row.report?; guard (ParallelEvaluation.reportInScope c.geometry chunk r && manifest.allowsReport r); return Materialize.positiveProjection r
      c.chunkFor entry.obligation = some chunk ∧ JournalBinding.Identity.parse assignment.worker = .ok identity ∧
      identity.source = some source ∧ c.connect identity s = .ok (some calls) u ∧ Materialize.workerIdentity origin = assignment.worker ∧
      store.verify request (fun key => pure (if key == identity then some (ParallelEvaluation.readerFor c.input chunk origin calls.reader) else none))
        marker inspect (min c.pageReports (calls.maxPageReports.getD c.pageReports)) c.replayReports u = .ok (.verified witness) t ∧
      calls.reader.readPage identity.producerAttempt 0 1 u = .ok (.page ⟨identity.producerAttempt, source, 0, #[⟨0, bytes⟩], some ⟨rest.length + 1, closed⟩⟩) v ∧
      decodeReport bytes = .ok (report, line) ∧ decodeObservedTerminal identity.producerAttempt source closed = .ok observed ∧
      ParallelEvaluation.reportInScope c.geometry chunk report ∧ manifest.allowsReport report ∧
      manifest.complete obs.frontier.parent entry.obligation #[] observed.outcome ∧
      CheckpointLoad store request ((Materialize.positiveProjection report).map fun (name, fact) =>
        ⟨obs.frontier.parent, entry.obligation.id, assignment, 0, name, fact⟩).toArray (rest.length + 1) "completed" v ∧
      VerifiedSuffix store request (ParallelEvaluation.readerFor c.input chunk origin calls.reader) identity.producerAttempt source
        (rest.length + 1) "completed" marker inspect (min c.pageReports (calls.maxPageReports.getD c.pageReports)) c.replayReports
        ((Materialize.positiveProjection report).map fun (name, fact) => ⟨obs.frontier.parent, entry.obligation.id, assignment, 0, name, fact⟩).toArray witness v t ∧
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
public theorem covered_checkpoint {store : Store} {manifest : Manifest} {obs : Observation} {entry : SQLite.Entry}
    {coverage : Sealing.Coverage} {assignment : SQLite.Assignment} {a b : String} {next : Array SQLite.Obligation}
    {state : Hydra.AuthorityPromotion.State Entry} {source bytes closed : ByteArray} {rest : List ByteArray}
    (one : obs.frontier.entries = #[entry]) (settled : entry.terminal = some (.settle entry.obligation.id assignment a b next))
    (authority : ∀ identity calls u, JournalBinding.Identity.parse assignment.worker = .ok identity →
      c.connect identity s = .ok (some calls) u → Covered state identity.producerAttempt ⟨source, bytes :: rest, some closed⟩ ∧
      Probe state calls.reader identity.producerAttempt u)
    (decision : CoveredDecision c store manifest obs coverage s t) :
    let request : Request := ⟨obs.frontier.parent, entry.obligation, assignment, .settle entry.obligation.id assignment a b next, "hydra.iets.ordinary-manifest-replay.v2"⟩
    let marker := fun outcome => if manifest.complete obs.frontier.parent entry.obligation #[] outcome then some "completed" else none
    obs.frontier.parent = c.parent ∧
    ∃ chunk identity origin calls u v report line observed witness child w,
      let inspect := fun (row : ParallelEvaluation.Row) => do
        let (r, _) ← row.report?; guard (ParallelEvaluation.reportInScope c.geometry chunk r && manifest.allowsReport r); return Materialize.positiveProjection r
      c.chunkFor entry.obligation = some chunk ∧ JournalBinding.Identity.parse assignment.worker = .ok identity ∧
      identity.source = some source ∧ c.connect identity s = .ok (some calls) u ∧ Materialize.workerIdentity origin = assignment.worker ∧
      store.verify request (fun key => pure (if key == identity then some (ParallelEvaluation.readerFor c.input chunk origin calls.reader) else none))
        marker inspect (min c.pageReports (calls.maxPageReports.getD c.pageReports)) c.replayReports u = .ok (.verified witness) w ∧
      calls.reader.readPage identity.producerAttempt 0 1 u = .ok (.page ⟨identity.producerAttempt, source, 0, #[⟨0, bytes⟩], some ⟨rest.length + 1, closed⟩⟩) v ∧
      decodeReport bytes = .ok (report, line) ∧ decodeObservedTerminal identity.producerAttempt source closed = .ok observed ∧
      ParallelEvaluation.reportInScope c.geometry chunk report ∧ manifest.allowsReport report ∧
      manifest.complete obs.frontier.parent entry.obligation #[] observed.outcome ∧
      CheckpointLoad store request ((Materialize.positiveProjection report).map fun (name, fact) =>
        ⟨obs.frontier.parent, entry.obligation.id, assignment, 0, name, fact⟩).toArray (rest.length + 1) "completed" v ∧
      VerifiedSuffix store request (ParallelEvaluation.readerFor c.input chunk origin calls.reader) identity.producerAttempt source
        (rest.length + 1) "completed" marker inspect (min c.pageReports (calls.maxPageReports.getD c.pageReports)) c.replayReports
        ((Materialize.positiveProjection report).map fun (name, fact) => ⟨obs.frontier.parent, entry.obligation.id, assignment, 0, name, fact⟩).toArray witness v w ∧
      obs.checkpointReplay witness = some child ∧ coverage.children = #[child] ∧ c.certify obs w = .ok (some coverage.evidence) t := by
  obtain ⟨parent, w, calls, certify⟩ := covered_frontier decision; rw [one] at calls; generalize children : coverage.children.toList = cs at calls
  cases calls with
  | cons call tail =>
    cases tail
    obtain ⟨chunk, identity, origin, calls', u, v, report, line, observed, witness, scope, parsed, src, connect, worker, verify, first, decoded, termDecoded, allowed, accepted, completed, loaded, suffix, check⟩ :=
      call.observed decision.1 settled authority
    exact ⟨parent, chunk, identity, origin, calls', u, v, report, line, observed, witness, _, w, scope, parsed, src, connect, worker, verify, first, decoded, termDecoded, allowed, accepted, completed, loaded, suffix, check, Array.toList_inj.mp children, certify⟩
end

private theorem optionT_readerT_bind_some {ρ α β : Type} {x : OptionT (ReaderT ρ IO) α}
    {k : α → OptionT (ReaderT ρ IO) β} {r : ρ} {v : β} {s t : World}
    (ok : (x >>= k).run.run r s = .ok (some v) t) :
    ∃ a m, x.run.run r s = .ok (some a) m ∧ (k a).run.run r m = .ok (some v) t := by
  rw [Hydra.WP.OptionT.run_bind, Hydra.WP.ReaderT.run_bind] at ok
  obtain ⟨res, m, hx, hk⟩ := Hydra.WP.EIO.bind_ok ok
  cases res with | none => cases (Hydra.WP.EIO.pure_ok hk).1 | some a => exact ⟨a, m, hx, hk⟩

private theorem optionT_readerT_guard_some {ρ : Type} {p : Prop} [Decidable p] {r : ρ} {u : Unit} {s t : World}
    (ok : (guard p : OptionT (ReaderT ρ IO) Unit).run.run r s = .ok (some u) t) : p ∧ s = t := by
  by_cases hp : p
  · simp only [guard, hp, ↓reduceIte, pure, OptionT.pure, OptionT.mk, OptionT.run, ReaderT.pure, ReaderT.run] at ok
    exact ⟨hp, (Hydra.WP.EIO.pure_ok ok).2⟩
  · simp only [guard, hp, ↓reduceIte, failure, OptionT.fail, OptionT.mk, OptionT.run, ReaderT.run] at ok
    cases (Hydra.WP.EIO.pure_ok ok).1

/-- A successful fresh check reads the assigned producer at the cited ordinal.
The observed row, including its original JSONL text, justifies a citation in
any historical prefix retaining that row under the checked binding. Authentic
storage and the existence of such a prefix remain provider obligations.
The submitted event needs to agree on the projected fact only. -/
public theorem checked_citation (ok : ReportChecked c scope r s t) :
    ∃ (chunk : Fin c.geometry.count) (worker : IetsRun.Worker) (row : ParallelEvaluation.Row),
      let origin := ParallelEvaluation.attributionFor c.input chunk worker.attempt worker.profile worker.authority worker.originStore
      r.parent = c.parent ∧ scope.id = r.shard ∧ c.chunkFor scope = some chunk ∧
      row.report?.bind (Materialize.positiveProjection ∘ Prod.fst) = some (r.name, r.fact) ∧
      c.geometry.owner r.name = chunk ∧ Materialize.workerIdentity origin = r.assignment.worker ∧
      (∃ identity calls u page,
        JournalBinding.Identity.parse r.assignment.worker = .ok identity ∧
        worker.authority = identity.authority ∧ worker.attempt = identity.producerAttempt ∧ worker.originStore = identity.originStore ∧
        c.connect identity s = .ok (some calls) u ∧
        (ParallelEvaluation.readerFor c.input chunk origin calls.reader).readPage worker.attempt r.ordinal 1 u = .ok (.page page) t ∧
        page.attempt = worker.attempt ∧ page.source = origin.binding ∧ page.start = r.ordinal ∧
        page.reports = #[⟨r.ordinal, row⟩] ∧ ∀ terminal ∈ page.terminal, r.ordinal < terminal.reportCount) ∧
      ∀ cursor : ParallelEvaluation.Cursor,
        cursor.attempt = worker.attempt → cursor.source = origin.binding → cursor.received[r.ordinal]? = some row →
        let view : JournalView c := ⟨scope, chunk, worker, r.assignment, cursor⟩; view.Bound ∧ view.Cites r := by
  unfold ReportChecked Materialize.checkReport at ok; obtain ⟨j, u, hres, read⟩ := Hydra.WP.EIO.bind_ok ok
  rcases j with _ | journal <;> try cases (Hydra.WP.EIO.pure_ok read).1
  dsimp only at read; split at read <;> try cases (Hydra.WP.EIO.pure_ok read).1
  obtain ⟨reply, v, received, checked⟩ := Hydra.WP.EIO.bind_ok read
  rcases reply with _ | _ | _ | page <;> dsimp only at checked <;> try exact False.elim (Hydra.WP.EIO.throw_ok_absurd checked)
  split at checked <;> try cases (Hydra.WP.EIO.pure_ok checked).1
  split at checked <;> try cases (Hydra.WP.EIO.pure_ok checked).1
  generalize hrows : page.reports = arr at checked
  rcases arr with ⟨_ | ⟨row, _ | ⟨y, ys⟩⟩⟩ <;> try (change (throw (IO.userError "expected one committed evaluator journal row") : EIO IO.Error Bool) v = .ok true t at checked; exact False.elim (Hydra.WP.EIO.throw_ok_absurd checked))
  rename_i checks header limit; obtain ⟨observed, rfl⟩ := Hydra.WP.EIO.pure_ok checked
  simp only [Bool.and_eq_true, beq_iff_eq] at checks observed header
  unfold IetsRun.Config.reader IetsRun.Config.readerM at hres; rw [Hydra.WP.OptionT.readerT_read_bind] at hres
  obtain ⟨_, w1, hg, h1⟩ := optionT_readerT_bind_some hres; obtain ⟨parent, rfl⟩ := optionT_readerT_guard_some hg
  cases routeEq : c.route scope r.assignment with
  | error => rw [routeEq] at h1; exact (Hydra.WP.OptionT.fail_EIO_some_absurd h1).elim
  | ok route =>
    rw [routeEq] at h1; obtain ⟨calls, w2, hconn, h2⟩ := optionT_readerT_bind_some h1
    obtain ⟨hjeq, rfl⟩ := Hydra.WP.EIO.pure_ok h2; cases Option.some.inj hjeq
    obtain ⟨calls', _, hc, hdone⟩ := Hydra.WP.EIO.bind_ok hconn; obtain ⟨hceq, rfl⟩ := Hydra.WP.EIO.pure_ok hdone; cases Option.some.inj hceq
    obtain ⟨optC, _, connect, hmatch⟩ := Hydra.WP.EIO.bind_ok hc
    rcases optC with _ | c0; · exact (Hydra.WP.EIO.throw_ok_absurd hmatch).elim
    obtain ⟨hce, rfl⟩ := Hydra.WP.EIO.pure_ok hmatch; cases hce
    simp only [Materialize.ReportReader.matches, Bool.and_eq_true, beq_iff_eq] at checks
    obtain ⟨⟨shard, ⟨⟨⟨⟨⟨invocation, _⟩, _⟩, _⟩, _⟩, assigned⟩⟩, owns⟩ := checks
    obtain ⟨partition, parsed, _, authority, number, store, origin⟩ := route_fields routeEq
    rw [origin] at assigned received header
    refine ⟨route.chunk, route.worker, row.report, parent, shard, partition, observed.2, owns.2, assigned,
      ⟨_, _, _, _, parsed, authority, number, store, connect, received, by rw [header.1.1]; rfl, by rw [header.1.2], header.2,
        by rw [hrows, ← observed.1]; cases row; rfl, fun terminal member => by rw [Option.mem_def.mp member] at limit; simpa using limit⟩,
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
    {service : IetsRun.Service E} {a b : World} (opened : IetsRun.openSQLite exe path c realizations a = .ok service b) :
    ∃ db, ∀ report reply s t, service.authority.acceptReport report s = .ok reply t ↔ ReportCall c exe db report reply s t := by
  have hport : ∃ port u, SQLite.openRegistry exe path c.settle (some (Materialize.checkReport c.reader)) (some c.checkClaim) none a = .ok port u ∧ service.authority = port := by
    apply Triple.of_ok opened; unfold IetsRun.openSQLite; vcgen; all_goals (subst_vars; exact ⟨_, _, ‹_›, rfl⟩)
  obtain ⟨port, u, hreg, hauth⟩ := hport
  have hdb : ∃ db, port.acceptReport = fun report => SQLite.acceptReport exe db (some (Materialize.checkReport c.reader)) report none := by
    apply Triple.of_ok hreg; unfold SQLite.openRegistry; vcgen; cases ‹_ = port›; exact ⟨_, rfl⟩
  obtain ⟨db, heq⟩ := hdb; exact ⟨db, fun report reply s t => by simp [ReportCall, hauth, heq]⟩

/-- The physical receipt lookup, before any producer read. -/
public def Lookup (exe db : System.FilePath) (report : SQLite.Report) (reply : Option SQLite.ReportResult) (s t : World) : Prop :=
  SQLite.lookupReport exe db report none s = .ok reply t

/-- The controller consulted the live scope and its configured verifier. -/
public def ScopeCheck (config : Config E) (exe db : System.FilePath) (report : SQLite.Report) (scope : String) (s t : World) : Prop :=
  SQLite.reportScope exe db (some (Materialize.checkReport config.reader)) report none s = .ok (some scope) t

/-- The observed result of the guarded write, including any concurrent winner.
A returned tag alone supplies no proof of durability or history continuity. -/
public def Decision (exe db : System.FilePath) (report : SQLite.Report) (scope : Option String) (reply : SQLite.ReportResult) (s t : World) : Prop :=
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
    ∃ u v w scope, Lookup exe db r none s u ∧ ScopeCheck c exe db r scope u w ∧
      ReportChecked c ⟨r.shard, scope⟩ r v w ∧ Decision exe db r (some scope) (.recorded canonical) w t := by
  have hrec : ∃ u w scope, Lookup exe db r none s u ∧ ScopeCheck c exe db r scope u w ∧ Decision exe db r (some scope) (.recorded canonical) w t := by
    unfold ReportCall at returned; apply Triple.of_ok returned; unfold SQLite.acceptReport; vcgen
    · subst_vars; exact (lookupNeverRecords _ ‹_›).elim
    · cases hpr : ‹Option SQLite.ReportResult› with
      | some p => exact False.elim (‹∀ prior, _ = some prior → False› p hpr)
      | none => cases hsc : ‹Option String› with
        | none => subst_vars; exact (scopeRequired _ ‹_›).elim
        | some scope => subst_vars; exact ⟨_, _, _, ‹_›, ‹_›, ‹_›⟩
  obtain ⟨u, w, scope, lookup, verifiedScope, written⟩ := hrec
  have hsc := verifiedScope; unfold ScopeCheck SQLite.reportScope SQLite.reportScopeM at hsc
  rw [Hydra.WP.OptionT.readerT_mk_some_bind, Hydra.WP.OptionT.readerT_read_bind] at hsc
  obtain ⟨_, _, _, h1⟩ := optionT_readerT_bind_some hsc; obtain ⟨_, _, _, h2⟩ := optionT_readerT_bind_some h1
  obtain ⟨sc, w3, _, h3⟩ := optionT_readerT_bind_some h2; obtain ⟨b, _, hv, h4⟩ := optionT_readerT_bind_some h3
  obtain ⟨_, _, hg2, h5⟩ := optionT_readerT_bind_some h4; obtain ⟨hb, rfl⟩ := optionT_readerT_guard_some hg2; subst hb
  obtain ⟨hseq, hw⟩ := Hydra.WP.EIO.pure_ok h5; cases Option.some.inj hseq
  exact ⟨u, w3, w, scope, lookup, verifiedScope, hw ▸ Hydra.WP.OptionT.lift_some hv, written⟩
end ReportCall

/-- Positive facts observed across reads, independent of order, multiplicity
and the availability of terminal markers. -/
public def positives (views : List (JournalView c)) : Set (List String × String) :=
  {p | ∃ view ∈ views, ∃ i, view.Emits i p.1 p.2}
variable {views : List (JournalView c)} {allowed : Semantics}

/-- Pairwise extension inside the permitted family suffices for a common
interpretation of any finite collection of independently valid prefixes. -/
public theorem common (possible : (allowed c.input).Nonempty) (combine : DirectedOn Preserves (allowed c.input))
    (valid : ∀ view ∈ views, view.Sound allowed) : ∃ reference ∈ allowed c.input, ∀ p ∈ positives views, reference p.1 = .present p.2 := by
  obtain ⟨answer, permitted, explains⟩ := common_of_directed (observed := fun view name fact => ∃ i, view.Emits i name fact) (views := views) possible combine
    (fun view member => let ⟨_, ref, permitted, emits⟩ := valid view member; ⟨ref, permitted, fun name fact ⟨i, found⟩ => (emits i name fact found).2⟩)
  exact ⟨answer, permitted, fun _ ⟨view, member, found⟩ => explains view member _ _ found⟩

/-- Contradictory duplicates refute the premises, including within one journal. -/
public theorem consistent (possible : (allowed c.input).Nonempty) (combine : DirectedOn Preserves (allowed c.input))
    (valid : ∀ view ∈ views, view.Sound allowed) : Set.InjOn Prod.fst (positives views) := by
  obtain ⟨_, _, ref⟩ := common possible combine valid; rintro ⟨x, a⟩ ha ⟨y, b⟩ hb (h : x = y)
  subst y; exact Prod.ext rfl (Outcome.present.inj ((ref _ ha).symm.trans (ref _ hb)))
variable {obs : Observation} {coverage : Sealing.Coverage} {cert : Sealing.CertifiedCoverage} {m : Manifest}
private theorem assignment_eq {a b : SQLite.Assignment} (h : a.epoch = b.epoch) (w : some a.worker = some b.worker) : a = b := by cases a; cases b; simp_all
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
  child.parent = c.parent ∧ child.obligation = view.scope ∧ child.citation.shard = view.scope.id ∧
    child.citation.assignment = view.assignment ∧ child.citation.invocation = view.cursor.attempt.invocation ∧
    child.citation.attempt = view.cursor.attempt.number ∧ child.citation.reportCount = view.cursor.next ∧
    view.cursor.outcome = some .completed ∧ ∀ row ∈ child.positives, view.Cites row

/-- Scope of the finite request. -/
public def requested (manifest : Manifest) : Set (List String) := {name | ∃ item ∈ manifest.required, item.name = name}

/-- Erase only the citation on a present report. -/
public def lookup (manifest : Manifest) (observation : Observation) : Answer :=
  fun name => match observation.lookup manifest.member name with
    | .present row => .present row.fact | .absent => .absent | .unknown => .unknown | .error e => nomatch e

/-- Required facts survive even when the settled replay and first citation
come from distinct assignments. -/
public theorem recovered (closed : m.certify obs = some cert.evidence) (checked : obs.certify coverage = some cert)
    (backed : ∀ child ∈ coverage.children, ∃ view ∈ views, view.Replays child) {name : List String} (required : name ∈ requested m) :
    ∃ first latest : SQLite.Report, obs.lookup m.member name = .present first ∧ first.parent = obs.frontier.parent ∧
      latest ∈ obs.physical ∧ latest.name = name ∧ latest.fact = first.fact ∧
      (∃ entry ∈ obs.frontier.entries, ∃ s e successors, entry.terminal = some (.settle latest.shard latest.assignment s e successors)) ∧
      ∃ child ∈ coverage.children, latest ∈ child.positives ∧ ∃ view ∈ views, view.Replays child ∧ view.Cites latest := by
  have bound : obs.frontier.parent.root.scope = m.evidence ∧ cert.evidence = m.evidence := by
    unfold Manifest.certify at closed; split at closed <;> try contradiction
    exact ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp ‹_›).1, (Option.some.inj closed).symm⟩
  have covered : m.member obs.frontier.parent cert.evidence name = true := by
    obtain ⟨job, mem, same⟩ := required; simp only [Manifest.member, bound.1, bound.2, beq_self_eq_true, Bool.true_and]
    obtain ⟨i, h, rfl⟩ := Array.mem_iff_getElem.mp mem; exact Array.any_eq_true.mpr ⟨i, h, beq_iff_eq.mpr same⟩
  obtain ⟨_, first, _, _, found, parent, _, latest, entry, _, _, _, physical, _, key, fact, member, terminal⟩ := Manifest.certify_requires_positive closed covered
  obtain ⟨child, hc, hr⟩ := reconciled checked member physical terminal; obtain ⟨view, hv, evidence⟩ := backed child hc; have ⟨_, _, _, _, _, _, _, _, witnessed⟩ := evidence
  exact ⟨first, latest, by simp [Sealing.Observation.lookup, found], parent, physical, key, fact, ⟨entry, member, _, _, _, terminal⟩, child, hc, hr, view, hv, evidence, witnessed latest hr⟩

/-- Reconcile the executable first-citation lookup and the merged positive
graph with one permitted answer throughout the finite positive manifest.
The witnesses may include superseded attempts and concurrent prefixes. -/
public theorem completed (possible : (allowed c.input).Nonempty) (combine : DirectedOn Preserves (allowed c.input))
    (valid : ∀ view ∈ views, view.Sound allowed) (parent : obs.frontier.parent = c.parent)
    (closed : m.certify obs = some cert.evidence) (checked : obs.certify coverage = some cert)
    (backed : ∀ child ∈ coverage.children, ∃ view ∈ views, view.Replays child) :
    ∃ reference ∈ allowed c.input, Set.EqOn (lookup m obs) reference (requested m) ∧
      (∀ p ∈ positives views, reference p.1 = .present p.2) ∧
      ∀ name ∈ requested m, ∃ first : SQLite.Report, obs.lookup m.member name = .present first ∧
        first.parent = c.parent ∧ ∀ fact, (name, fact) ∈ positives views ↔ fact = first.fact := by
  obtain ⟨ref, permitted, explains⟩ := common possible combine valid
  have witnesses : ∀ name ∈ requested m, ∃ first : SQLite.Report, obs.lookup m.member name = .present first ∧ first.parent = c.parent ∧ (name, first.fact) ∈ positives views := by
    intro name required; obtain ⟨first, latest, answer, bound, _, same, fact, _, _, _, _, view, hv, _, cites⟩ := recovered closed checked backed required
    have emits := cites.2.2.2; rw [same, fact] at emits; exact ⟨first, answer, bound.trans parent, view, hv, latest.ordinal, emits⟩
  refine ⟨ref, permitted, fun name hn => ?_, explains, fun name hn => ?_⟩
  · obtain ⟨first, answer, _, positive⟩ := witnesses name hn; simp [lookup, answer, explains _ positive]
  · obtain ⟨first, answer, bound, positive⟩ := witnesses name hn
    exact ⟨first, answer, bound, fun fact => ⟨fun found => Outcome.present.inj ((explains _ found).symm.trans (explains _ positive)), fun eq => eq.symm ▸ positive⟩⟩

/-- A positive can be interpreted before a successful receipt. The caller
links canonical rows to validated journal prefixes or replays. -/
public theorem open_refinement (possible : (allowed c.input).Nonempty) (combine : DirectedOn Preserves (allowed c.input))
    (valid : ∀ view ∈ views, view.Sound allowed) (unsealed : obs.receipt = none)
    (cited : ∀ row ∈ obs.canonical, ∃ view ∈ views, view.Cites row) (manifest : Manifest) :
    ∃ reference ∈ allowed c.input, Distributed.knownGraph (lookup manifest obs) Set.univ ⊆ Distributed.knownGraph reference Set.univ := by
  obtain ⟨ref, permitted, explains⟩ := common possible combine valid; refine ⟨ref, permitted, ?_⟩
  rintro ⟨name, answer⟩ member; obtain ⟨scope, rfl, known⟩ := Distributed.mem_knownGraph_iff.mp member
  refine Distributed.mem_knownGraph_iff.mpr ⟨scope, ?_, known⟩
  cases h : obs.canonical.find? (·.name == name) with
  | none => exact (known (by simp [lookup, Sealing.Observation.lookup, h, Sealing.covers, unsealed])).elim
  | some row =>
    obtain ⟨view, hv, _, _, _, emits⟩ := cited row (Array.mem_of_find?_eq_some h)
    have hname : row.name = name := beq_iff_eq.mp (Array.find?_some (a := row) h); rw [hname] at emits
    simp [lookup, Sealing.Observation.lookup, h, explains (name, row.fact) ⟨view, hv, row.ordinal, emits⟩]

/-- Missing requested positives prevent joint certification. -/
public theorem missing (backed : ∀ child ∈ coverage.children, ∃ view ∈ views, view.Replays child)
    {name : List String} (required : name ∈ requested m) (silent : ∀ fact, (name, fact) ∉ positives views) :
    ¬ ∃ candidate : Sealing.CertifiedCoverage, m.certify obs = some candidate.evidence ∧ obs.certify coverage = some candidate := by
  rintro ⟨candidate, closed, checked⟩; obtain ⟨_, latest, _, _, _, same, _, _, _, _, _, view, hv, _, cites⟩ := recovered closed checked backed required
  have emits := cites.2.2.2; rw [same] at emits; exact silent _ ⟨view, hv, latest.ordinal, emits⟩

/-- A positive announced before a takeover and the eventual normalized
lookup agree on the requested name. The family must include both the
historical prefix and the successful replacement replays. -/
public theorem replacement (possible : (allowed c.input).Nonempty) (combine : DirectedOn Preserves (allowed c.input))
    (valid : ∀ view ∈ views, view.Sound allowed) (parent : obs.frontier.parent = c.parent)
    (closed : m.certify obs = some cert.evidence) (checked : obs.certify coverage = some cert)
    (backed : ∀ child ∈ coverage.children, ∃ view ∈ views, view.Replays child) {before : Observation}
    {name : List String} {old : SQLite.Report} (required : name ∈ requested m)
    (visible : before.lookup m.member name = .present old) (historical : ∃ view ∈ views, view.Cites old) :
    lookup m obs name = lookup m before name := by
  obtain ⟨_, _, exactOn, explains, _⟩ := completed possible combine valid parent closed checked backed; obtain ⟨view, hv, _, _, _, emits⟩ := historical
  rw [Sealing.Observation.lookup_denotes, Discovery.lookup_present_iff, Sealing.Observation.discovery] at visible
  obtain ⟨row, found, eq⟩ := Option.map_eq_some_iff.mp visible; cases eq
  have hname : old.name = name := beq_iff_eq.mp (Array.find?_some (a := old) found); rw [hname] at emits; rw [exactOn required]
  exact (explains (name, old.fact) ⟨view, hv, old.ordinal, emits⟩).trans (by simp [lookup, Sealing.Observation.lookup, found])

end Hydra.Controller.ShardAuthority.Refinement
