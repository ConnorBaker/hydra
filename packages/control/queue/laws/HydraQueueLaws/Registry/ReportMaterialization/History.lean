module

public import HydraQueueLaws.Registry.ReportMaterialization.Resumed
import all HydraQueueLaws.Registry.ReportMaterialization.Interrupted
import all HydraRegistryLaws.Protocol.ReportMaterialization

/-! Binding continuity from a reference registration history. A provider
still has to justify its linearization points and show that a restart
continues the same registry. An IO error alone gives neither fact. -/

namespace Hydra.Controller.ReportMaterialization.Runtime

open Hydra.Completion (Key)
open Hydra.Controller.RealizationHandoff (Registry)
open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt ReportAt)
open Hydra.Protocol.ReportMaterialization (recorded)
open Hydra.Realization.Registration (Intent Origin)

variable {Selection Evidence : Type}
local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Item" => Intent Attempt (List String) Selection Evidence
local notation "Model" => Hydra.Realization.Registration.State Attempt (List String) Selection Evidence
local notation "Provider" => Registry Attempt (List String) Selection Evidence
variable [DecidableEq (Origin Attempt (List String) Selection)] [DecidableEq Evidence]

/-- The reference transitions linearized between observations, including
other clients, negative replies and changed allocation limits. -/
public def history (initial : Model) (calls : List (Nat × Item)) : Model :=
  calls.foldl (fun state call => (state.ensure call.1 call.2).2) initial

/-- Every earlier binding survives a finite reference history. -/
public theorem history_keeps (initial : Model) (calls : List (Nat × Item)) :
    Keeps initial (history initial calls) := by
  induction calls generalizing initial with
  | nil => exact fun _ _ h => h
  | cons call rest ih =>
    intro item key binding
    exact ih _ item key (initial.binding_preserved call.1 call.2 _ _ binding)

/-- A positive transition between two histories preserves the starting
bindings and establishes its own receipt, even if the reply goes unseen. -/
public theorem hidden_receipt {initial next : Model} {item : Item} {key : Key} {limit : Nat}
    (prior : List (Nat × Item))
    (positive : (history initial prior).ensure limit item = (.registered key, next))
    (later : List (Nat × Item)) :
    Keeps initial (history next later) ∧ recorded (history next later) item key := by
  have one : Recovery.Calls limit (history initial prior) next [(item, key)] := .snoc .nil positive
  refine ⟨?_, history_keeps next later _ _ (one.recorded_all (item, key) (by simp))⟩
  intro old k h
  have kept := (history initial prior).binding_preserved limit item _ _ (history_keeps initial prior old k h)
  rw [positive] at kept
  exact history_keeps next later _ _ kept

/-- A successful exchange satisfies `Reflects` when its positive reply has
a reference linearization point and all intervening operations through
callback return are reference transitions. -/
public theorem reflects_of_history (rep : Token → Model → Prop)
    (provider : Provider) (callback : Item → Key → IO Unit)
    (linear : ∀ u v w state item key, rep u state →
      provider.ensure item u = .ok (.registered key) v → callback item key v = .ok () w →
      ∃ prior limit next later, (history state prior).ensure limit item = (.registered key, next) ∧
        rep w (history next later)) :
    Reflects rep provider callback := by
  intro u v w state item key represented success returned
  obtain ⟨prior, limit, next, later, positive, finish⟩ :=
    linear u v w state item key represented success returned
  exact ⟨_, finish, hidden_receipt prior positive later⟩

variable {Source Id Input Provenance Event Job Diagnostic Terminal Observation : Type}
local notation "Checkpoint" => Core.State Source Id Input Provenance Event Job Diagnostic Terminal

variable [DecidableEq Job] [DecidableEq Diagnostic] [DecidableEq Observation] {s t : Token}

variable {interpret : Event → List String × Except Diagnostic Job} {observe : Job → Observation}
    {registry : Registry Attempt (List String) Selection Evidence}
    {select : Core.AcceptedReport Id Input Provenance Job → Array Selection}
    {evidence : Core.AcceptedReport Id Input Provenance Job → Selection → Evidence}
    {onReceipt : Intent Attempt (List String) Selection Evidence → Key → IO Unit}
    {rows : Array (ReportAt Event)} {ordinal : Nat} {cause : IO.Error}
    {pairs : List (Intent Attempt (List String) Selection Evidence × Key)}
    {item : Intent Attempt (List String) Selection Evidence}
    {rest : List (Intent Attempt (List String) Selection Evidence)}
    {rep : Token → Hydra.Realization.Registration.State Attempt (List String) Selection Evidence → Prop}
    {start : Hydra.Realization.Registration.State Attempt (List String) Selection Evidence}

/-- Across a lost positive reference transition, preserve the hidden
key through intervening calls and the actual successful retry. -/
public theorem replay_hidden [DecidableEq Source] [DecidableEq Event] [DecidableEq Terminal]
    {checkpoint : Checkpoint}
    (lost : Unanswered interpret observe registry checkpoint.cursor.attempt select evidence onReceipt
      checkpoint.table rows s t ordinal cause pairs item rest)
    (initial : rep s start) (sound : Reflects rep registry onReceipt)
    (reader : Journal.Reader Source Event Terminal)
    (other : Provider)
    (callback : Item → Key → IO Unit) (limit : Nat) (x y : Token)
    (page : Core.Progress Source Id Input Provenance Event Job Diagnostic Terminal Selection Evidence)
    (view : Token → Model → Prop) (correct : Reflects view other callback)
    (ok : Core.step reader interpret observe other checkpoint limit select evidence callback x =
      .ok (.ok page) y)
    (through : ∀ progress v, Remote.poll reader checkpoint.cursor limit x = .ok (.ok progress) v →
      ∀ pre row tail, rows.toList = pre ++ row :: tail → row.ordinal = ordinal →
        pre ++ [row] <+: progress.reports.toList)
    (known : Key)
    (linear : ∀ u before progress v, Rounds registry onReceipt s pairs u → rep u before →
      registry.ensure item u = .error cause t →
      Remote.poll reader checkpoint.cursor limit x = .ok (.ok progress) v →
      ∃ prior upper next later, (history before prior).ensure upper item = (.registered known, next) ∧
        view v (history next later)) :
    pairs ++ [(item, known)] <+: page.registrations.toList := by
  let linked := fun (token : Token) (state : Model) => view token state ∧ recorded state item known
  have valid : Reflects linked other callback := by
    intro u v w state request key start success done
    obtain ⟨next, represented, kept, seen⟩ := correct u v w state request key start.1 success done
    exact ⟨next, ⟨represented, kept _ _ start.2⟩, kept, seen⟩
  have resume : ∀ u before progress v, Rounds registry onReceipt s pairs u → rep u before →
      registry.ensure item u = .error cause t →
      Remote.poll reader checkpoint.cursor limit x = .ok (.ok progress) v →
      ∃ saved, linked v saved ∧ Keeps before saved := by
    intro u before progress v calls represented miss poll
    obtain ⟨prior, upper, next, later, positive, finish⟩ := linear u before progress v calls represented miss poll
    obtain ⟨kept, hidden⟩ := hidden_receipt prior positive later
    exact ⟨_, ⟨finish, hidden⟩, kept⟩
  obtain ⟨_, _, progress, v, saved, _, key, tail, _, _, _, poll, atPoll, _, _, _, receipts,
    _, _, _, empty | bound, _⟩ := lost.resumed initial sound reader other callback limit x y
      page linked valid ok through resume
  · have h := atPoll.2
    unfold recorded at h
    rw [empty] at h
    contradiction
  · have h := atPoll.2
    unfold recorded at h bound
    have equal := h.symm.trans bound
    cases equal
    exact ⟨tail, by rw [receipts, List.append_assoc]; rfl⟩

end Hydra.Controller.ReportMaterialization.Runtime
