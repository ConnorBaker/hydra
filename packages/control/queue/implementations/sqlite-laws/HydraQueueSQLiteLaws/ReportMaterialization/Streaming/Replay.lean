module

public import HydraQueueSQLiteLaws.ReportMaterialization.Streaming.Pass
public import HydraQueueLaws.Registry.ReportMaterialization.Inventory
import all HydraQueueSQLiteLaws.ReportMaterialization.Streaming.Pass
import all HydraQueueLaws.Registry.ReportMaterialization.Interrupted
import all HydraQueueLaws.Registry.PositiveDiscovery
import all HydraIngestion.Remote
import all HydraRegistryLaws.Execution.RealizationRegistration
import all HydraRegistryLaws.Protocol.ReportMaterialization

/-! A restarted open pass may stop before or beyond an old checkpoint.
Replay of one selection needs journal protection only through its first
report. Continuity of the registry is a separate requirement. -/

namespace Hydra.Controller.ReportMaterialization.Streaming

open Hydra.Completion (Key)
open Hydra.Controller.RealizationHandoff (Registry)
open Hydra.Controller.NamedEvaluationMaterialization (Rule Item)
open Hydra.Controller.PositiveDiscovery (check)
open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt)
open Hydra.Evaluator.Remote.PageHistory (Snapshot Applied)
open Hydra.Controller.ReportMaterialization.Runtime (history history_keeps)

variable {Id Input Provenance Evidence : Type}
local notation "Event" => Iets.Report × String

variable {attempt : Attempt} {source : Hydra.Evaluation.InputObservation Id Input Provenance}
    {encode : Hydra.Evaluation.InputObservation Id Input Provenance → ByteArray}
    {journal retry : Snapshot → Prop} {authority route : Option String}
    {registry other : Registry Attempt (List String) String Evidence} {rules : Array Rule}
    {make : AcceptedReport Id Input Provenance → String → Evidence}
    {note callback : Item Evidence → Key → IO Unit}
    {gate notify : Progress ByteArray Id Input Provenance String Evidence → IO Unit}
    {bytes rows : List ByteArray} {events entries : List Event}
    {pairs again : List (Item Evidence × Key)} {state after : State ByteArray Id Input Provenance}

private theorem take_eq {α : Type} {xs ys : List α} {i : Nat}
    (pre : xs <+: ys) (inside : i < xs.length) :
    xs.take (i + 1) = ys.take (i + 1) := by
  obtain ⟨suffix, rfl⟩ := pre
  exact (List.take_append_of_le_length inside).symm

/-- An open replay need only use applied snapshots above a cut protecting
the old source and bytes through the selected ordinal. The name, job and
original line survive exactly when the replay cursor has passed that row.
The two passes can use different routes, registries and callbacks. -/
public theorem Run.replay_citation
    (first : Run attempt source encode journal authority registry rules make note gate bytes events pairs state)
    (second : Run attempt source encode retry route other rules make callback notify rows entries again after)
    {i : Nat} {name : List String}
    (c : PositiveDiscovery.Citation state attempt (encode source) i name)
    (lineage : ∀ snap, retry snap → snap.source = encode source → snap.outcome = none →
      i < snap.rows.length → ∃ start, encode source :: bytes.take (i + 1) <+: start.protectedLog ∧
        Applied start snap) :
    i < after.cursor.next ↔ ∃ d, check after attempt (encode source) i name = some d ∧
      d.job = c.job ∧ d.line = c.line := by
  have a := first.exact
  have b := second.exact
  have row : state.cursor.received.toList[i]? = some (⟨name, .ok c.job⟩, c.line) := by
    rw [Array.getElem?_toList, c.received]
  constructor
  · intro passed
    have bound : i < bytes.length := by
      rw [a.length, ← a.received]
      exact (List.getElem?_eq_some_iff.mp row).choose
    have later : i < rows.length := by
      rw [b.length, ← b.received, Array.length_toList]
      exact passed
    obtain ⟨_, snap, legal, _, _, src, pre, empty⟩ := second.applied (by intro e; simp [e] at later)
    obtain ⟨_, covered, _, _, steps, serves⟩ :=
      lineage snap legal src empty (lt_of_lt_of_le later pre.length_le)
    obtain ⟨more, eq⟩ := covered.trans (AuthorityPromotion.State.served_prefix_of_steps steps serves)
    rw [List.cons_append] at eq
    have kept : bytes.take (i + 1) <+: snap.rows := ⟨more, (List.cons.inj eq).2⟩
    have same : bytes.take (i + 1) = rows.take (i + 1) := by
      rw [take_eq pre later, ← take_eq kept (by simp [bound] : i < (bytes.take (i + 1)).length)]
      simp
    have sameRows : state.cursor.received.toList.take (i + 1) = after.cursor.received.toList.take (i + 1) := by
      rw [a.received, b.received]
      apply (List.map_inj_right (fun _ _ => Except.ok.inj (ε := String))).mp
      rw [List.map_take, List.map_take, ← a.decoded, ← b.decoded, ← List.map_take, ← List.map_take, same]
    have found : after.cursor.received.toList[i]? = some (⟨name, .ok c.job⟩, c.line) := by
      simpa [List.getElem?_take, row] using congrArg (·[i]?) sameRows.symm
    have earlier := (first_at row).mp c.first
    have take : state.cursor.received.toList.take i = after.cursor.received.toList.take i := by
      simpa [List.take_take] using congrArg (List.take i) sameRows
    rw [take] at earlier
    obtain ⟨d, ok, job⟩ := checked b found earlier
    rw [Array.getElem?_toList, d.received] at found
    exact ⟨d, ok, job, (Prod.mk.inj (Option.some.inj found)).2⟩
  · rintro ⟨d, _⟩
    exact (Array.getElem?_eq_some_iff.mp d.received).choose

/-- Compare two checked inventories containing the respective receipts for
this selection. If the later inventory extends the first, the restarted
pass returns the original item and key precisely when it reaches that row.
This concerns membership. Repeated selections can repeat the callback. -/
public theorem Run.replay_receipt [DecidableEq Evidence]
    (first : Run attempt source encode journal authority registry rules make note gate bytes events pairs state)
    (second : Run attempt source encode retry route other rules make callback notify rows entries again after)
    {i : Nat} {name : List String} {output : String} {evidence : Evidence} {key : Key}
    {lower upper : UInt64} {before current : Array (Item Evidence × Key)}
    (extendsInventory : Inventory.continues lower upper before current = true)
    (lineage : ∀ snap, retry snap → snap.source = encode source → snap.outcome = none →
      i < snap.rows.length → ∃ start, encode source :: bytes.take (i + 1) <+: start.protectedLog ∧
        Applied start snap) :
    let item : Item Evidence := ⟨⟨attempt, name, output⟩, i, evidence⟩
    (item, key) ∈ pairs → (item, key) ∈ before →
    (∀ k, (item, k) ∈ again → (item, k) ∈ current) →
    ∀ k, (item, k) ∈ again ↔ i < after.cursor.next ∧ k = key := by
  intro item old saved observed
  have same (k : Key) (seen : (item, k) ∈ again) : k = key := by
    obtain ⟨model, _, prior, valid, _, done⟩ :=
      Inventory.explains_receipt extendsInventory item k (observed k seen)
    have bound := (Inventory.check_exact valid item key).mpr saved
    rw [(history model prior).ensure_replay _ item key (history_keeps model prior _ _ bound)] at done
    exact (Hydra.Realization.Registration.Result.registered.inj (Prod.mk.inj done).1).symm
  intro k
  constructor
  · intro seen
    obtain ⟨_, _, row, _⟩ := second.exact.first_callback seen
    have bound := (List.getElem?_eq_some_iff.mp row).choose
    rw [Array.length_toList] at bound
    exact ⟨bound, same k seen⟩
  · rintro ⟨passed, rfl⟩
    obtain ⟨u, v, w, called, returned⟩ := first.exact.receipts _ old
    obtain ⟨c, _, _, selected, eq⟩ :=
      (first.receipt_iff i name output evidence).mp ⟨_, u, v, w, old, called, returned⟩
    obtain ⟨d, ok, job, _⟩ := (first.replay_citation second c lineage).mp passed
    obtain ⟨k', _, _, _, member, _⟩ := (second.receipt_iff i name output evidence).mpr
      ⟨d, ok, by rw [d.membership, second.exact.input], by rw [job]; exact selected,
        by rw [eq]; simp [PositiveDiscovery.Citation.acceptedReport, first.exact.input,
          second.exact.input, job]⟩
    rw [← same k' member]
    exact member

/-- Identical evidence replayed to two independent registries with disjoint
allocation ranges need not recover the same key. -/
public theorem independent_registries [DecidableEq Evidence] (item : Item Evidence) :
    let fresh := @Hydra.Realization.Registration.State.empty Attempt (List String) String Evidence
    ((fresh 1).ensure 2 item).1 = .registered ⟨1, 0⟩ ∧
    ((fresh 2).ensure 3 item).1 = .registered ⟨2, 0⟩ := by
  exact ⟨rfl, rfl⟩

/-- Protection through the cited position suffices to recover the
positive membership from two open passes. Only the common payload cut
and its length are supplied. Equality with the consumed bytes follows
from the last applied page of the original pass. -/
public theorem Run.replay_membership
    (first : Run attempt source encode journal authority registry rules make note gate bytes events pairs state)
    (second : Run attempt source encode retry route other rules make callback notify rows entries again after)
    {i : Nat} {name : List String}
    (c : PositiveDiscovery.Citation state attempt (encode source) i name)
    {cut : Hydra.AuthorityPromotion.State ByteArray}
    (original : ∀ snap, journal snap → Applied cut snap)
    (replacement : ∀ snap, retry snap → Applied cut snap)
    (protectedRow : i + 1 < cut.protectedLog.length) :
    i < after.cursor.next ↔
      after.table.interpret.result.membership name = some (source, c.job) ∧
      ∃ d, check after attempt (encode source) i name = some d ∧
        d.job = c.job ∧ d.line = c.line ∧ d.acceptedReport = c.acceptedReport := by
  have bound : i < bytes.length := by
    rw [first.exact.length, ← first.exact.received, Array.length_toList]
    exact (Array.getElem?_eq_some_iff.mp c.received).choose
  obtain ⟨_, snap, legal, _, _, src, pre, _⟩ := first.applied (by intro e; simp [e] at bound)
  obtain ⟨_, _, steps, served⟩ := original snap legal
  have placed := AuthorityPromotion.State.served_prefix_of_steps steps served
  have consumed : encode source :: bytes <+: snap.source :: snap.rows :=
    List.cons_prefix_cons.mpr ⟨src.symm, pre⟩
  have through : encode source :: bytes.take (i + 1) <+: cut.protectedLog := by
    have eq := (take_eq consumed (i := i + 1) (by simpa using bound)).trans
      (take_eq placed protectedRow).symm
    change (encode source :: bytes).take (i + 1 + 1) <+: _
    rw [eq]
    exact List.take_prefix ..
  rw [first.replay_citation second c (fun a h _ _ _ => ⟨cut, through, replacement a h⟩)]
  constructor
  · rintro ⟨d, checked, value, line⟩
    refine ⟨by rw [d.membership, value, second.exact.input], d, checked, value, line, ?_⟩
    simp [PositiveDiscovery.Citation.acceptedReport, value, first.exact.input, second.exact.input]
  · rintro ⟨_, d, valid, job, line, _⟩
    exact ⟨d, valid, job, line⟩

end Hydra.Controller.ReportMaterialization.Streaming
