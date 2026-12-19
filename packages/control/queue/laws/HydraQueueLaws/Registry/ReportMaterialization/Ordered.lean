module

public import HydraQueueLaws.Registry.ReportMaterialization.Recovery
public import HydraRegistryLaws.Protocol.ReportMaterialization.Ordered
import all HydraQueueLaws.Registry.ReportMaterialization.Recovery

/-! A registration pass proposes a word of the ordered consumer session.
The independent page guard decides whether a completed exchange warrants
its checkpoint. A successful word can be replayed from retained bindings
without reconstructing the registry's earlier history. -/

namespace Hydra.Controller.ReportMaterialization.Recovery

open Hydra.Evaluation (InputObservation Prefix)
open Hydra.Evaluator.Journal (Attempt)
open Hydra.Protocol.ReportMaterialization
open Hydra.Realization.Registration (Origin State)

variable {α : Type}

/-- Candidate events before validating the report guard. Only a complete
exchange proposes a checkpoint. A lost reply reveals no key. An interruption
specifies the returned prefix alone, leaving any in-flight call unspecified. -/
public def Pass.proposal (pass : Pass α) : List (Ordered.Event α) :=
  let earlier := Ordered.Event.page :: pass.returned.flatMap Ordered.round
  match pass.exit with
  | .interrupted => earlier
  | .lost (item, _) => earlier ++ [.request item, .lost item]
  | .refused item => earlier ++ [.request item, .refused item]
  | .callbackFailed (item, key) =>
    earlier ++ [.request item, .receipt item key, .callbackFailed]
  | .pageFailed => earlier ++ [.pageFailed]
  | .complete => Ordered.success pass.returned

/-- Only a normal exit proposes a checkpoint. -/
public theorem Pass.checkpoint_mem (pass : Pass α) :
    Ordered.Event.checkpoint ∈ pass.proposal ↔ pass.exit = .complete := by
  obtain ⟨returned, exit⟩ := pass
  cases exit <;> simp [proposal, Ordered.success, List.mem_flatMap, Ordered.round]

private def returnedPair : Ordered.Event α → Option (α × Hydra.Completion.Key)
  | .returned item key => some (item, key)
  | _ => none

private theorem success_returns (pairs : List (α × Hydra.Completion.Key)) :
    (Ordered.success pairs).filterMap returnedPair = pairs := by
  unfold Ordered.success
  split <;> simp [returnedPair, List.filterMap_flatMap, Ordered.round]

/-- A checkpointed word itself determines the complete list of returned
receipts. The observer needs no information about unobserved calls. -/
public theorem Pass.ordered_returns (pass : Pass α) {items : List α}
    {recorded : α → Hydra.Completion.Key → Prop} {guard : Prop} {p : Ordered.Prefix items []}
    (trace : (Ordered.session items recorded guard).MTr .ready pass.proposal (.checkpointed p)) :
    pass.exit = .complete ∧ p.returned = pass.returned := by
  have word := ((Ordered.checkpoint_iff p _).mp trace).1
  have complete := pass.checkpoint_mem.mp (by rw [word]; simp [Ordered.success])
  rw [proposal, complete] at word
  have equal : Ordered.success p.returned = Ordered.success pass.returned := word.symm
  refine ⟨complete, ?_⟩
  simpa only [success_returns] using congrArg (List.filterMap returnedPair) equal

variable {Name Selection Evidence Source Id Input Provenance Job Diagnostic Outcome : Type}
variable [DecidableEq (Origin Attempt Name Selection)] [DecidableEq Evidence]
variable {upper : Nat} {start final : State Attempt Name Selection Evidence}
  {pass : Pass (Obligation Name Selection Evidence)}
  (batch : Batch Source (Name × Except Diagnostic Job) Outcome Name Selection Evidence)
  (encode : InputObservation Id Input Provenance → Source)
  (before after : Prefix Id Input Provenance Name Job Diagnostic Outcome)

/-- Every incomplete exchange has an ordered trace, independently of the
report guard. Interruption records a prefix which might still admit an
extension. The other failures are observed explicitly in the word. -/
public theorem Run.failure_trace {items : List (Obligation Name Selection Evidence)}
    (run : Run upper start final items pass) (incomplete : pass.exit ≠ .complete) (guard : Prop) :
    ∃ t, (Ordered.session items (recorded final) guard).MTr .ready pass.proposal t := by
  obtain ⟨returned, exit⟩ := pass
  have kept : ∀ pair ∈ returned, recorded final pair.1 pair.2 :=
    fun pair member => run.confirmed pair ((Pass.prefixes _).1.subset member)
  have ordering := run.order
  have ending := run.ending
  cases exit with
  | complete => contradiction
  | interrupted =>
    obtain ⟨tail, split⟩ := ordering
    exact ⟨_, Ordered.prefix_trace (rest := tail) ⟨returned, split⟩ kept⟩
  | refused item =>
    obtain ⟨tail, split, _⟩ := ending
    let p : Ordered.Prefix items (item :: tail) := ⟨returned, split.symm⟩
    exact ⟨_, (Cslib.LTS.MTr.append_iff _).mpr ⟨_, Ordered.prefix_trace p kept,
      .stepL (.request p) (.stepL (.refused p) .refl)⟩⟩
  | lost pair =>
    obtain ⟨item, key⟩ := pair
    obtain ⟨tail, split⟩ := ordering
    let p : Ordered.Prefix items (item :: tail) :=
      ⟨returned, by simpa [Pass.committed] using split⟩
    exact ⟨_, (Cslib.LTS.MTr.append_iff _).mpr ⟨_, Ordered.prefix_trace p kept,
      .stepL (.request p) (.stepL (.lost p) .refl)⟩⟩
  | callbackFailed pair =>
    obtain ⟨item, key⟩ := pair
    obtain ⟨tail, split⟩ := ordering
    let p : Ordered.Prefix items (item :: tail) :=
      ⟨returned, by simpa [Pass.committed, Pass.confirmed] using split⟩
    have receipt := run.confirmed (item, key) (by simp [Pass.confirmed])
    exact ⟨_, (Cslib.LTS.MTr.append_iff _).mpr ⟨_, Ordered.prefix_trace p kept,
      .stepL (.request p) (.stepL (.receipt p receipt) (.stepL (.callbackFailed p key) .refl))⟩⟩
  | pageFailed =>
    obtain ⟨split, nonempty⟩ := ending
    let p : Ordered.Prefix items [] := ⟨returned, by simpa using split.symm⟩
    have present : p.returned ≠ [] := by
      intro empty
      exact nonempty (split.trans (by rw [show returned = [] from empty]; rfl))
    exact ⟨_, (Cslib.LTS.MTr.append_iff _).mpr ⟨_, Ordered.prefix_trace p kept,
      .stepL (.pageFailed p present) .refl⟩⟩

variable [DecidableEq Name] [DecidableEq (Except Diagnostic Job)]

/-- Check the source and the full ordered report fold independently of
registration, including for a page with no selected intents. -/
public def ReportGuard : Prop :=
  encode before.source = batch.cursor.source ∧
    acceptReports before batch.page.reports.toList = .ok after

/-- For this pass, advancement is equivalent to an ordered checkpoint
on its proposed events with the same returned receipts and final registry.
An interrupted prefix may still admit an extension in the session. -/
public theorem advance_iff_ordered (run : Run upper start final batch.intents pass) :
    advance batch encode before run = some (batch.next, after) ↔
    ∃ p : Ordered.Prefix batch.intents [],
      (Ordered.session batch.intents (recorded final) (ReportGuard batch encode before after)).MTr
        .ready pass.proposal (.checkpointed p) := by
  constructor
  · intro step
    obtain ⟨_, complete, confirmed, all, guard, _⟩ := projected batch encode before run step
    let p : Ordered.Prefix batch.intents [] := ⟨pass.returned, by simpa using all⟩
    refine ⟨p, (Ordered.checkpoint_iff p _).mpr
      ⟨by simp [Pass.proposal, complete, p], ⟨guard.sourceMatches, guard.reportsAccepted⟩, ?_⟩⟩
    simpa only [confirmed, p] using run.confirmed
  · rintro ⟨p, trace⟩
    obtain ⟨_, ⟨source, accepted⟩, _⟩ := (Ordered.checkpoint_iff p _).mp trace
    have complete := (pass.ordered_returns trace).1
    simp [advance, complete, source, accepted, Except.toOption]

/-- Any successful ordered word justified by a fixed registry admits
a new pass with exactly these events and keys, starting and ending in
that registry. This infers no previous allocation or callback history. -/
public theorem ordered_replay {p : Ordered.Prefix batch.intents []}
    {events : List (Ordered.Event (Obligation Name Selection Evidence))}
    (trace : (Ordered.session batch.intents (recorded final) (ReportGuard batch encode before after)).MTr
      .ready events (.checkpointed p)) (limit : Nat) :
    let pass : Pass (Obligation Name Selection Evidence) := ⟨p.returned, .complete⟩
    ∃ replay : Run limit final final batch.intents pass,
      pass.proposal = events ∧ advance batch encode before replay = some (batch.next, after) := by
  intro pass
  obtain ⟨word, _, kept⟩ := (Ordered.checkpoint_iff p _).mp trace
  have all : p.returned.map Prod.fst = batch.intents := by simpa using p.split
  have run : Run limit final final batch.intents pass := by
    refine ⟨retry_of_recorded final limit kept, ?_, all.symm⟩
    rw [← all]
    exact List.prefix_refl _
  have same : pass.proposal = events := word.symm
  refine ⟨run, same, (advance_iff_ordered batch encode before after run).mpr ⟨p, ?_⟩⟩
  rwa [same]

end Hydra.Controller.ReportMaterialization.Recovery
