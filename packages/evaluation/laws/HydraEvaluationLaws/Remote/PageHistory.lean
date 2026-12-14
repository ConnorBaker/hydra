module

public import HydraEvaluationLaws.Grpc.ReportRanges.JournalPull
public import HydraEvaluationLaws.Remote.Replay
public import HydraAuthority.AuthorityPromotion
import all HydraAuthority.AuthorityPromotion
import all HydraEvaluation.Remote

/-! The byte journal at a protected cut. The logical entry for a seal binds
both the count and outcome. This projection of an applied snapshot is not a
storage encoding. A serving adapter must justify protection and the connection
between the actual page and a snapshot of the requested journal. -/

namespace Hydra.Evaluator.Remote.PageHistory

open Grpc.ReportRanges.History (Snapshot)
open Journal (Attempt Terminal ReportAt)
open Hydra.AuthorityPromotion (State)

/-- The protected observations of one provisioned attempt, in commit order. -/
public inductive Entry where
  | bind (attempt : Attempt) (source : ByteArray)
  | report (bytes : ByteArray)
  | seal (marker : Terminal ByteArray)

/-- A sealed journal ends with its marker, even when it has no rows. -/
@[expose] public def log (attempt : Attempt) (snap : Snapshot) : List Entry :=
  .bind attempt snap.source :: (snap.rows.map Entry.report ++ snap.terminal.toList.map Entry.seal)

/-- A provisioned authority protected all the observations at this cut. -/
@[expose] public def Covered (state : State Entry) (attempt : Attempt) (snap : Snapshot) : Prop :=
  log attempt snap <+: state.protectedLog

/-- At an eligible serving epoch, a single applied snapshot above the cut. -/
@[expose] public def Served (state : State Entry) (attempt : Attempt) (snap : Snapshot) : Prop :=
  ∃ finish epoch, Relation.ReflTransGen State.Step state finish ∧
    finish.CanServe epoch (log attempt snap)

/-- Open prefixes may grow. A sealed attempt cannot gain or lose a report
or change its outcome. -/
public structure Extends (prior later : Snapshot) : Prop where
  source : later.source = prior.source
  rows : prior.rows <+: later.rows
  sealed : prior.outcome.isSome → later = prior

private def row : Entry → Option ByteArray
  | .report bytes => some bytes
  | _ => none

private def marker : Entry → Option (Terminal ByteArray)
  | .seal value => some value
  | _ => none

variable {state : State Entry} {attempt : Attempt} {prior later : Snapshot}

/-- Promotion preserves the whole protected observation. It imposes
no order between two independently served unprotected suffixes. -/
public theorem monotone (covered : Covered state attempt prior) (served : Served state attempt later) :
    Extends prior later := by
  obtain ⟨finish, epoch, steps, applied⟩ := served
  have pre := List.cons_prefix_cons.mp (List.IsPrefix.trans covered (State.served_prefix_of_steps steps applied))
  have source := (Entry.bind.inj pre.1).2.symm
  have rows : prior.rows <+: later.rows := by
    simpa [List.filterMap_map, Function.comp_def, row] using pre.2.filterMap row
  refine ⟨source, rows, ?_⟩
  have seals : prior.terminal.toList <+: later.terminal.toList := by
    simpa [List.filterMap_map, Function.comp_def, marker] using pre.2.filterMap marker
  cases prior with
  | mk src old terminal =>
    cases later with
    | mk actual new outcome =>
      cases terminal <;> cases outcome <;>
        simp [Snapshot.terminal] at rows source seals ⊢
      exact ⟨source, (rows.eq_of_length seals.1).symm, seals.2.symm⟩

/-- At an exact cut these conditions are also sufficient in the promotion
model. A permitted newer writer may carry any extension of an open prefix.
This does not promise physical availability of such a writer. -/
public theorem served_iff (exact : state.protectedLog = log attempt prior) :
    Served state attempt later ↔ Extends prior later := by
  refine ⟨monotone (by rw [Covered, exact]), fun ext => ?_⟩
  have allowed : state.protectedLog <+: log attempt later := by
    rw [exact]
    cases h : prior.outcome with
    | some value => rw [ext.sealed (by simp [h])]
    | none =>
      obtain ⟨tail, rows⟩ := ext.rows
      simp [log, Snapshot.terminal, h, ← rows, ext.source, List.append_assoc]
  let candidate : Hydra.Fencing.State (List Entry) := ⟨state.writer.epoch + 1, log attempt later⟩
  have move : state.CanPromote candidate := ⟨Nat.lt_succ_self _, allowed⟩
  exact ⟨_, candidate.epoch, .single (.promote state candidate move), rfl, allowed, List.prefix_rfl⟩

/-- Protecting only source and report bytes would admit a missing seal.
Protecting the terminal observation rules out that same reply. -/
public theorem missing_seal {bytes : State ByteArray}
    (covered : Covered state attempt prior) (done : prior.outcome.isSome)
    (applied : Grpc.ReportRanges.History.Applied bytes prior) :
    Grpc.ReportRanges.History.Applied bytes {prior with outcome := none} ∧
    ¬ Served state attempt {prior with outcome := none} := by
  refine ⟨applied, fun served => ?_⟩
  have eq := congrArg Snapshot.outcome ((monotone covered served).sealed done)
  simp [← eq] at done

/-- Deployment premise at one particular opening call. A successful page
has a witness at the requested authority and attempt, including the first
retained row if present and the marker visible at that snapshot. No guarantee
of delivery, producer progress or future service is required. -/
@[expose] public def Probe (state : State Entry) (reader : Journal.Reader ByteArray ByteArray ByteArray)
    (attempt : Attempt) (initial : ST.Internal.Void IO.RealWorld) : Prop :=
  ∀ page final, reader.readPage attempt 0 1 initial = .ok (.page page) final →
    ∃ snap, Served state attempt snap ∧ page.source = snap.source ∧
      page.reports.toList.map (·.report) = snap.rows.take 1 ∧ page.terminal = snap.terminal

/-- At a common cut, the resumed bytes and each subsequently accepted row
must be covered. Their witnessing snapshots may differ. -/
public structure ProtectedReplay (state : State Entry) (first : Cursor ByteArray ByteArray ByteArray)
    (rows : List (ReportAt ByteArray)) : Prop where
  resumed : ∃ snap, Covered state first.attempt snap ∧ snap.source = first.source ∧
    first.received.toList <+: snap.rows
  recorded : ∀ entry ∈ rows, ∃ snap, Covered state first.attempt snap ∧
    snap.rows[entry.ordinal]? = some entry.report

variable {first last : Cursor ByteArray ByteArray ByteArray} {initial final : ST.Internal.Void IO.RealWorld}
  {rows : List (ReportAt ByteArray)}

/-- A finite replay, including a retry after an interrupted poll, retains an
ordered prefix of every later served snapshot. No seal is necessary. -/
public theorem replay_prefix (calls : Poll.Calls first initial rows last final)
    (protectedRows : ProtectedReplay state first rows)
    (served : Served state first.attempt later) :
    later.source = first.source ∧ last.received.toList <+: later.rows := by
  obtain ⟨_, prior, source, retained⟩ := protectedRows.resumed
  have grows := monotone prior served
  refine ⟨grows.source.trans source, (calls.prefix_iff _).mpr ⟨retained.trans grows.rows, ?_⟩⟩
  intro entry mem
  obtain ⟨_, protectedAt, stored⟩ := protectedRows.recorded entry mem
  obtain ⟨inside, equal⟩ := List.getElem?_eq_some_iff.mp stored
  exact (List.prefix_iff_getElem?.mp (monotone protectedAt served).rows _ inside).trans
    (congrArg some equal)

/-- Completion additionally requires protection of the marker seen by
the poller, which may come from a different call than the final row. -/
public theorem replay_complete {outcome : ByteArray}
    (calls : Poll.Calls first initial rows last final)
    (protectedRows : ProtectedReplay state first rows)
    (done : last.outcome = some outcome)
    (marker : ∃ snap, Covered state first.attempt snap ∧ snap.terminal = last.terminal)
    (served : Served state first.attempt later) :
    last.received.toList = later.rows ∧ later.outcome = some outcome := by
  obtain ⟨snap, protectedAt, exact⟩ := marker
  have preserved := (replay_prefix calls protectedRows served).2
  cases seen : last.terminal with
  | none => simp [Cursor.outcome, Cursor.completedMarker, seen] at done
  | some value =>
    rw [seen] at exact
    obtain ⟨result, yes, rfl⟩ := Option.map_eq_some_iff.mp exact
    have equal := (monotone protectedAt served).sealed (by simp [yes])
    subst later
    simp [Cursor.outcome, Cursor.completedMarker, seen] at done
    exact ⟨preserved.eq_of_length (by simpa [Cursor.next] using done.1.symm), yes.trans (congrArg some done.2)⟩

end Hydra.Evaluator.Remote.PageHistory
