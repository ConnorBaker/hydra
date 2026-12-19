module

public import HydraQueueLaws.Registry.ReportMaterialization.LostReply
import all HydraQueueLaws.Registry.ReportMaterialization.Interrupted
import all HydraQueueLaws.Registry.ReportMaterialization.Runtime
import all HydraRegistryLaws.Protocol.ReportMaterialization

/-! Retry from the old checkpoint after a registration call without a reply.
Only the fresh rows through that call have to recur. A later page may be
shorter or longer. The two providers need a common history of bindings. -/

namespace Hydra.Controller.ReportMaterialization.Runtime

open Hydra.Completion (Key)
open Hydra.Controller.RealizationHandoff (Registry)
open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt ReportAt)
open Hydra.Protocol.ReportMaterialization (recorded)
open Hydra.Realization.Registration (Intent Origin)

variable {Source Id Input Provenance Event Job Diagnostic Terminal Observation Selection Evidence : Type}
local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Item" => Intent Attempt (List String) Selection Evidence
local notation "Citation" => Core.AcceptedReport Id Input Provenance Job
local notation "Checkpoint" => Core.State Source Id Input Provenance Event Job Diagnostic Terminal

variable [DecidableEq Job] [DecidableEq Diagnostic] [DecidableEq Observation] {s t : Token}

variable {interpret : Event → List String × Except Diagnostic Job} {observe : Job → Observation}
    {registry : Registry Attempt (List String) Selection Evidence} {attempt : Attempt}
    {select : Core.AcceptedReport Id Input Provenance Job → Array Selection}
    {evidence : Core.AcceptedReport Id Input Provenance Job → Selection → Evidence}
    {onReceipt : Intent Attempt (List String) Selection Evidence → Key → IO Unit}
    {prior : Ingestion.ReportTable Id Input Provenance Job Diagnostic Terminal}
    {rows : Array (ReportAt Event)} {ordinal : Nat} {cause : IO.Error}
    {pairs : List (Intent Attempt (List String) Selection Evidence × Key)}
    {item : Intent Attempt (List String) Selection Evidence}
    {rest : List (Intent Attempt (List String) Selection Evidence)}
    {rep : Token → Hydra.Realization.Registration.State Attempt (List String) Selection Evidence → Prop}
    {start : Hydra.Realization.Registration.State Attempt (List String) Selection Evidence}

local notation "Table" => Ingestion.ReportTable Id Input Provenance Job Diagnostic Terminal
local notation "Model" => Hydra.Realization.Registration.State Attempt (List String) Selection Evidence

private theorem append_prefix {tail : List (ReportAt Event)} {z w : Table × List Item}
    (fold : tail.foldlM (appendRow interpret observe attempt select evidence) z = some w) :
    z.2 <+: w.2 := by
  induction tail generalizing z with
  | nil => cases fold; exact List.prefix_refl _
  | cons row tail ih =>
    rw [List.foldlM_cons] at fold
    cases h : appendRow interpret observe attempt select evidence z row with
    | none => rw [h] at fold; contradiction
    | some next =>
      rw [h] at fold
      refine List.IsPrefix.trans ?_ (ih (z := next) fold)
      unfold appendRow at h
      cases e : Core.selectRow observe attempt z.1 ⟨row.ordinal, interpret row.report⟩ with
      | error => rw [e] at h; contradiction
      | ok result =>
        rw [e] at h
        cases h
        exact List.prefix_append _ _

/-- The retried classifier starts with exactly the earlier requests,
the unanswered occurrence and the remaining selections of its row.
No successful fold on the old page suffix is needed. -/
public theorem Unanswered.request_prefix
    (lost : Unanswered interpret observe registry attempt select evidence onReceipt
      prior rows s t ordinal cause pairs item rest)
    {fresh : Array (ReportAt Event)} {next : Table} {items : List Item}
    (through : ∀ pre row tail, rows.toList = pre ++ row :: tail → row.ordinal = ordinal →
      pre ++ [row] <+: fresh.toList)
    (fold : fresh.toList.foldlM (appendRow interpret observe attempt select evidence)
      (prior, []) = some (next, items)) :
    pairs.map Prod.fst ++ item :: rest <+: items := by
  obtain ⟨pre, row, tail, z, accepted, _, split, atRow, _, _, first, _, last, _⟩ := lost
  obtain ⟨suffix, same⟩ := through pre row tail split atRow
  rw [← same, List.append_assoc, List.foldlM_append, first] at fold
  simp only [List.singleton_append, List.foldlM_cons, Option.bind_eq_bind, Option.bind_some, last] at fold
  exact append_prefix (z := (accepted, pairs.map Prod.fst ++ item :: rest)) fold

/-- A successful registration under a continuing history either finds
its exact binding or starts with this origin unbound. A conflict at
the start would still be a conflict at the end. -/
public theorem Keeps.binding_at_entry {before after : Model} {key : Key}
    (kept : Keeps before after) (seen : recorded after item key) :
    before.bindings item.origin = none ∨ recorded before item key := by
  cases h : before.bindings item.origin with
  | none => exact .inl rfl
  | some b =>
    have present : recorded before ⟨item.origin, b.ordinal, b.evidence⟩ b.key := h
    have later := kept _ _ present
    change after.bindings item.origin = some b at later
    right
    unfold recorded at seen ⊢
    rw [h, ← later, seen]

variable [DecidableEq (Origin Attempt (List String) Selection)] [DecidableEq Evidence]

private theorem recovered_prefix {state : Model} {all : List (Item × Key)}
    (order : pairs.map Prod.fst ++ item :: rest <+: all.map Prod.fst)
    (earlier : ∀ p ∈ pairs, recorded state p.1 p.2)
    (later : ∀ p ∈ all, recorded state p.1 p.2) :
    ∃ key tail, all = pairs ++ (item, key) :: tail ∧
      rest <+: tail.map Prod.fst ∧ recorded state item key := by
  obtain ⟨suffix, split⟩ := order
  rw [List.append_assoc, List.cons_append] at split
  obtain ⟨left, right, parts, head, remaining⟩ := List.map_eq_append_iff.mp split.symm
  have same := same_pairs state left pairs head
    (fun p h => later p (parts ▸ List.mem_append_left right h)) earlier
  subst left
  obtain ⟨⟨i, k⟩, tail, rfl, eq, tailOrder⟩ := List.map_eq_cons_iff.mp remaining
  change i = item at eq
  subst i
  exact ⟨k, tail, parts, ⟨suffix, tailOrder.symm⟩, later (item, k) (by simp [parts])⟩

/-- Retry a failed registration pass from its prior checkpoint. Use
`step_lost` for the first invocation. After its unanswered call, assume
the earlier bindings survive up to the next successful poll. Both
providers must reflect their own positive exchanges. On an actual
successful retry, all earlier callbacks return for the same occurrences
and keys, followed by the interrupted request and the rest of its row.

The binding of that request is either already exact at the new poll or
absent there and present at the end. Neither case identifies the writer.
The two page suffixes and terminal observations need not be equal. -/
public theorem Unanswered.resumed [DecidableEq Source] [DecidableEq Event] [DecidableEq Terminal]
    {checkpoint : Checkpoint}
    (lost : Unanswered interpret observe registry checkpoint.cursor.attempt select evidence onReceipt
      checkpoint.table rows s t ordinal cause pairs item rest)
    (initial : rep s start) (sound : Reflects rep registry onReceipt)
    (reader : Journal.Reader Source Event Terminal)
    (other : Registry Attempt (List String) Selection Evidence)
    (callback : Item → Key → IO Unit) (limit : Nat) (x y : Token)
    (page : Core.Progress Source Id Input Provenance Event Job Diagnostic Terminal Selection Evidence)
    (view : Token → Model → Prop) (correct : Reflects view other callback)
    (ok : Core.step reader interpret observe other checkpoint limit select evidence callback x =
      .ok (.ok page) y)
    (through : ∀ progress v, Remote.poll reader checkpoint.cursor limit x = .ok (.ok progress) v →
      ∀ pre row tail, rows.toList = pre ++ row :: tail → row.ordinal = ordinal →
        pre ++ [row] <+: progress.reports.toList)
    (resume : ∀ u before progress v, Rounds registry onReceipt s pairs u → rep u before →
      registry.ensure item u = .error cause t →
      Remote.poll reader checkpoint.cursor limit x = .ok (.ok progress) v →
      ∃ saved, view v saved ∧ Keeps before saved) :
    ∃ u before progress v saved final key tail,
      Rounds registry onReceipt s pairs u ∧ rep u before ∧ registry.ensure item u = .error cause t ∧
      Remote.poll reader checkpoint.cursor limit x = .ok (.ok progress) v ∧
      view v saved ∧ Keeps before saved ∧ view y final ∧ Keeps saved final ∧
      page.registrations.toList = pairs ++ (item, key) :: tail ∧ rest <+: tail.map Prod.fst ∧
      Rounds other callback v (pairs ++ (item, key) :: tail) y ∧ recorded final item key ∧
      (saved.bindings item.origin = none ∨ recorded saved item key) ∧
      ∀ upper, Recovery.Calls upper saved saved pairs ∧
        (Recovery.Calls upper saved saved (pairs ++ [(item, key)]) ↔ saved.bindings item.origin ≠ none) := by
  obtain ⟨u, before, rounds, represented, failed, replay⟩ := lost.retry initial sound
  obtain ⟨progress, v, _, poll, fold, rounds', _, _⟩ :=
    step_returns interpret observe other select evidence callback reader checkpoint limit page ok
  have order := lost.request_prefix (through progress v poll) fold
  obtain ⟨saved, savedRep, preserved⟩ := resume u before progress v rounds represented failed poll
  obtain ⟨final, finalRep, kept, recordedAll⟩ := rounds'.retained savedRep correct
  have earlier := (replay saved preserved 0).1.recorded_all
  obtain ⟨key, tail, parts, suffix, seen⟩ :=
    recovered_prefix order (fun p h => kept _ _ (earlier p h)) recordedAll
  have entry := kept.binding_at_entry seen
  refine ⟨u, before, progress, v, saved, final, key, tail, rounds, represented, failed, poll,
    savedRep, preserved, finalRep, kept, parts, suffix, parts ▸ rounds', seen, entry, ?_⟩
  intro upper
  obtain ⟨old, extra⟩ := replay saved preserved upper
  refine ⟨old, (extra key).trans ?_⟩
  constructor
  · intro present
    unfold recorded at present
    simp [present]
  · intro bound
    exact entry.resolve_left bound

end Hydra.Controller.ReportMaterialization.Runtime
