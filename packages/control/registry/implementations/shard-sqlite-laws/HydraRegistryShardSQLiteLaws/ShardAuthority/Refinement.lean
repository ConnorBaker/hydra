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

end

/-- Positive facts observed across reads, independent of order, multiplicity
and the availability of terminal markers. -/
public def positives (views : List (JournalView c)) : Set (List String × String) :=
  {p | ∃ view ∈ views, ∃ i, view.Emits i p.1 p.2}
variable {views : List (JournalView c)} {allowed : Semantics}

/-- Pairwise extension inside the permitted family suffices for a common
interpretation of any finite collection of independently valid prefixes. -/
private theorem common (possible : (allowed c.input).Nonempty) (combine : DirectedOn Preserves (allowed c.input))
    (valid : ∀ view ∈ views, view.Sound allowed) : ∃ reference ∈ allowed c.input, ∀ p ∈ positives views, reference p.1 = .present p.2 := by
  obtain ⟨answer, permitted, explains⟩ := common_of_directed (observed := fun view name fact => ∃ i, view.Emits i name fact) (views := views) possible combine
    (fun view member => let ⟨_, ref, permitted, emits⟩ := valid view member; ⟨ref, permitted, fun name fact ⟨i, found⟩ => (emits i name fact found).2⟩)
  exact ⟨answer, permitted, fun _ ⟨view, member, found⟩ => explains view member _ _ found⟩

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
private theorem recovered (closed : m.certify obs = some cert.evidence) (checked : obs.certify coverage = some cert)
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
