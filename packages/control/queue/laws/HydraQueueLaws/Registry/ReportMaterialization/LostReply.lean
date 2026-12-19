module

public import HydraQueueLaws.Registry.ReportMaterialization.Interrupted
import all HydraQueueLaws.Registry.ReportMaterialization.Interrupted
import all HydraQueueLaws.Registry.ReportMaterialization.Runtime
import all HydraQueue.ReportMaterialization.Core
import all HydraRegistryLaws.Protocol.ReportMaterialization.Ordered

/-! An observed registration IO error reveals a local call without a reply.
The intent may already have a binding, even from an earlier occurrence in
this very pass. Replay of its key needs separate registry evidence. -/

namespace Hydra.Controller.ReportMaterialization.Runtime

open Hydra.Completion (Key)
open Hydra.Controller.RealizationHandoff (Registry)
open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt ReportAt)
open Hydra.Protocol.ReportMaterialization (recorded)
open Hydra.Protocol.ReportMaterialization.Ordered (Prefix session round prefix_trace checkpoint_iff success)
open Hydra.Realization.Registration (Intent Origin)

variable {Source Id Input Provenance Event Job Diagnostic Terminal Observation Selection Evidence : Type}
local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Item" => Intent Attempt (List String) Selection Evidence
local notation "Citation" => Core.AcceptedReport Id Input Provenance Job
local notation "Checkpoint" => Core.State Source Id Input Provenance Event Job Diagnostic Terminal

variable [DecidableEq Job] [DecidableEq Diagnostic] [DecidableEq Observation] {s t : Token}

/-- A registration IO error at the actual step boundary follows a successful
poll. Just the rows through the interrupted row are classified. The successful
registration prefix includes every returned callback in execution order. -/
public theorem step_lost [DecidableEq Source] [DecidableEq Event] [DecidableEq Terminal]
    (reader : Journal.Reader Source Event Terminal)
    (interpret : Event → List String × Except Diagnostic Job) (observe : Job → Observation)
    (registry : Registry Attempt (List String) Selection Evidence)
    (prior : Checkpoint) (limit : Nat)
    (select : Citation → Array Selection) (evidence : Citation → Selection → Evidence)
    (onReceipt : Item → Key → IO Unit) (ordinal : Nat) (cause : IO.Error)
    (failed : Core.step reader interpret observe registry prior limit select evidence onReceipt s =
      .ok (.error (.registrationIO ordinal cause)) t) :
    ∃ progress u pairs item rest, Remote.poll reader prior.cursor limit s = .ok (.ok progress) u ∧
      Unanswered interpret observe registry prior.cursor.attempt select evidence onReceipt
        prior.table progress.reports u t ordinal cause pairs item rest := by
  unfold Core.step at failed
  obtain ⟨reply, u, poll, rest⟩ := bind_returns failed
  cases reply with
  | error => cases (pure_returns rest).1
  | ok progress =>
    obtain ⟨_, _, h, rest'⟩ := bind_returns rest
    obtain ⟨rfl, rfl⟩ := pure_returns h
    obtain ⟨result, _, call, last⟩ := bind_returns rest'
    cases result with
    | error e =>
      obtain ⟨eq, rfl⟩ := pure_returns last
      cases eq
      obtain ⟨pairs, item, rest, lost⟩ := registerRows_lost interpret observe registry
        prior.cursor.attempt select evidence onReceipt prior.table progress.reports ordinal cause call
      exact ⟨progress, _, pairs, item, rest, poll, lost⟩
    | ok pair =>
      obtain ⟨_, _, h, finish⟩ := bind_returns last
      obtain ⟨rfl, rfl⟩ := pure_returns h
      dsimp only at finish
      split at finish <;> cases (pure_returns finish).1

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

/-- Stop after the last request, with no checkpoint in any extension of
this pass. The trace admits any further selection suffix and any guard.
Only the positive exchanges preceding the interruption need registry
evidence. The failed invocation itself could have committed or not. -/
public theorem Unanswered.ordered
    (lost : Unanswered interpret observe registry attempt select evidence onReceipt
      prior rows s t ordinal cause pairs item rest)
    (initial : rep s start) (sound : Reflects rep registry onReceipt)
    (suffix : List Item) (guard : Prop) :
    ∃ u final, Rounds registry onReceipt s pairs u ∧ rep u final ∧
      registry.ensure item u = .error cause t ∧
      let items := pairs.map Prod.fst ++ item :: (rest ++ suffix)
      let p : Prefix items (item :: (rest ++ suffix)) := ⟨pairs, rfl⟩
      let consumer := session items (recorded final) guard
      let events := (.page :: pairs.flatMap round) ++ [.request item, .lost item]
      consumer.MTr .ready events (.stopped (insert item p.seen) p.seen) ∧
        ∀ more q, ¬ consumer.MTr .ready (events ++ more) (.checkpointed q) := by
  obtain ⟨_, _, _, _, _, u, _, _, _, _, _, _, _, rounds, missed⟩ := lost
  obtain ⟨final, represented, _, kept⟩ := rounds.retained initial sound
  refine ⟨u, final, rounds, represented, missed, ?_⟩
  intro items p consumer events
  constructor
  · exact (Cslib.LTS.MTr.append_iff _).mpr
      ⟨_, prefix_trace p kept, .stepL (.request p) (.stepL (.lost p) .refl)⟩
  · intro more q trace
    have present : Hydra.Protocol.ReportMaterialization.Ordered.Event.lost item ∈ events ++ more :=
      List.mem_append_left _ (by simp [events])
    rw [((checkpoint_iff q _).mp trace).1] at present
    simp [success, List.mem_flatMap, round] at present

/-- Any registry extending the pre-call bindings supports exact model
replay of the confirmed prefix. Extending this replay by one specific
key for the unanswered request is equivalent to retaining that binding.
An IO error alone cannot supply the missing key. -/
public theorem Unanswered.retry [DecidableEq (Origin Attempt (List String) Selection)]
    [DecidableEq Evidence]
    (lost : Unanswered interpret observe registry attempt select evidence onReceipt
      prior rows s t ordinal cause pairs item rest)
    (initial : rep s start) (sound : Reflects rep registry onReceipt) :
    ∃ u final, Rounds registry onReceipt s pairs u ∧ rep u final ∧
      registry.ensure item u = .error cause t ∧
      ∀ saved, Keeps final saved → ∀ upper,
        Recovery.Calls upper saved saved pairs ∧
        ∀ key, Recovery.Calls upper saved saved (pairs ++ [(item, key)]) ↔ recorded saved item key := by
  obtain ⟨_, _, _, _, _, u, _, _, _, _, _, _, _, rounds, missed⟩ := lost
  obtain ⟨final, represented, _, kept⟩ := rounds.retained initial sound
  refine ⟨u, final, rounds, represented, missed, ?_⟩
  intro saved preserves upper
  have retry := Recovery.retry_of_recorded saved upper (receipts := pairs)
    (fun p h => preserves _ _ (kept p h))
  refine ⟨retry, fun key => ⟨fun calls => calls.recorded_all (item, key) (by simp), ?_⟩⟩
  intro binding
  exact Recovery.retry_of_recorded saved upper (by
    intro p h
    rcases List.mem_append.mp h with earlier | last
    · exact preserves _ _ (kept p earlier)
    · obtain rfl := List.mem_singleton.mp last
      exact binding)

end Hydra.Controller.ReportMaterialization.Runtime
