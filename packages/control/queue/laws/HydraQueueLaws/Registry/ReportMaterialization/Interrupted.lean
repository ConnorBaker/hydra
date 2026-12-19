module

public import HydraQueueLaws.Registry.ReportMaterialization.Runtime
import all HydraRegistryLaws.Protocol.ReportMaterialization

/-! Exact registration replay at a failed final notification. The two
invocations can use different readers, registries, callbacks and limits.
A registry simulation at individual successful exchanges and a retention
condition across the failure are external obligations. -/

namespace Hydra.Controller.ReportMaterialization.Runtime

open Hydra.Completion (Key)
open Hydra.Controller.RealizationHandoff (Registry)
open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt)
open Hydra.Protocol.ReportMaterialization (recorded)
open Hydra.Realization.Registration (Intent Origin)

variable {Selection Evidence : Type}
local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Item" => Intent Attempt (List String) Selection Evidence
local notation "Model" => Hydra.Realization.Registration.State Attempt (List String) Selection Evidence
local notation "Provider" => Registry Attempt (List String) Selection Evidence

/-- Earlier bindings remain exact. Other origins and the allocation cursor
may change. -/
public def Keeps (before after : Model) : Prop :=
  ∀ item key, recorded before item key → recorded after item key

/-- Local provider obligation. From a represented registry, a positive reply
followed by a normally returning receipt callback leaves a represented
extension containing that exact binding. No requirement on other replies. -/
public def Reflects (rep : Token → Model → Prop) (registry : Provider)
    (callback : Item → Key → IO Unit) : Prop :=
  ∀ u v w state item key, rep u state →
    registry.ensure item u = .ok (.registered key) v →
    callback item key v = .ok () w →
    ∃ next, rep w next ∧ Keeps state next ∧ recorded next item key

variable {rep : Token → Hydra.Realization.Registration.State Attempt (List String) Selection Evidence → Prop}
  {registry : Registry Attempt (List String) Selection Evidence}
  {callback : Intent Attempt (List String) Selection Evidence → Key → IO Unit}
  {s t : Token}

/-- Accumulate the local obligations in actual invocation order. -/
public theorem Rounds.retained {pairs : List (Item × Key)} {start : Model}
    (rounds : Rounds registry callback s pairs t) (initial : rep s start)
    (sound : Reflects rep registry callback) :
    ∃ final, rep t final ∧ Keeps start final ∧
      ∀ pair ∈ pairs, recorded final pair.1 pair.2 := by
  induction rounds with
  | nil => exact ⟨start, initial, fun _ _ h => h, by simp⟩
  | push earlier registered returned ih =>
    obtain ⟨middle, represented, kept, all⟩ := ih
    obtain ⟨final, valid, more, last⟩ := sound _ _ _ _ _ _ represented registered returned
    refine ⟨final, valid, fun i k h => more i k (kept i k h), ?_⟩
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact more _ _ (all p h)
    · obtain rfl := List.mem_singleton.mp h
      exact last

variable [DecidableEq (Origin Attempt (List String) Selection)] [DecidableEq Evidence]

private theorem same_pairs (state : Model) (xs ys : List (Item × Key))
    (same : xs.map Prod.fst = ys.map Prod.fst)
    (first : ∀ p ∈ xs, recorded state p.1 p.2)
    (second : ∀ p ∈ ys, recorded state p.1 p.2) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using same.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      obtain ⟨i, k⟩ := x
      obtain ⟨j, l⟩ := y
      simp only [List.map_cons, List.cons.injEq] at same
      obtain ⟨rfl, same⟩ := same
      have a := state.ensure_replay 0 i k (first (i, k) (by simp))
      have b := state.ensure_replay 0 i l (second (i, l) (by simp))
      have keys := a.symm.trans b
      cases keys
      rw [ih ys same (fun p h => first p (List.mem_cons_of_mem _ h))
        (fun p h => second p (List.mem_cons_of_mem _ h))]

variable {Source Id Input Provenance Event Job Diagnostic Terminal Observation : Type}
local notation "Checkpoint" => Core.State Source Id Input Provenance Event Job Diagnostic Terminal
local notation "Page" => Core.Progress Source Id Input Provenance Event Job Diagnostic Terminal Selection Evidence
local notation "Citation" => Core.AcceptedReport Id Input Provenance Job
local notation "Reader" => Journal.Reader Source Event Terminal

/-- Even without a second successful delivery, the failed gate retains
the old checkpoint. In any extension of the represented pre-notification
registry, the reference model can replay the complete batch at any limit.
A restart must preserve these bindings to apply this result. -/
public theorem model_retry [DecidableEq Source] [DecidableEq Event] [DecidableEq Job]
    [DecidableEq Diagnostic] [DecidableEq Terminal] [DecidableEq Observation]
    (interpret : Event → List String × Except Diagnostic Job) (observe : Job → Observation)
    (select : Citation → Array Selection) (evidence : Citation → Selection → Evidence)
    (prior : Checkpoint) (reader : Reader) (limit : Nat) (page : Page) (notify : Page → IO Unit)
    (ok : Core.step reader interpret observe registry prior limit select evidence callback s =
      .ok (.ok page) t)
    (sound : Reflects rep registry callback)
    (initial : ∀ progress u, Remote.poll reader prior.cursor limit s = .ok (.ok progress) u →
      ∃ state, rep u state)
    (failure : ∃ cause, (Core.notify prior page notify t).val.2 = .error cause) :
    (Core.notify prior page notify t).val.1 = prior ∧
    page.registrations.toList ≠ [] ∧
    ∃ final, rep t final ∧ ∀ saved, Keeps final saved →
      ∀ upper, Recovery.Calls upper saved saved page.registrations.toList := by
  obtain ⟨cause, failure⟩ := failure
  rcases notify_result prior page notify t with ⟨good, _⟩ | ⟨e, present, _, failed⟩
  · rw [good] at failure
    contradiction
  obtain ⟨progress, u, _, poll, _, rounds, _, _⟩ :=
    step_returns interpret observe registry select evidence callback reader prior limit page ok
  obtain ⟨start, startRep⟩ := initial progress u poll
  obtain ⟨final, finalRep, _, kept⟩ := rounds.retained startRep sound
  exact ⟨by rw [failed], present, final, finalRep, fun saved preserved upper =>
    Recovery.retry_of_recorded saved upper (fun p h => preserved _ _ (kept p h))⟩

/-- Retry after actual notification failure. Equal fresh rows under the
same choices yield exactly the same ordered registrations. The modeled
registry at retry supports replay with no allocation even at limit zero.
There is no guarantee that either step or any later callback succeeds. -/
public theorem interrupted [DecidableEq Source] [DecidableEq Event] [DecidableEq Job]
    [DecidableEq Diagnostic] [DecidableEq Terminal] [DecidableEq Observation]
    (interpret : Event → List String × Except Diagnostic Job) (observe : Job → Observation)
    (select : Citation → Array Selection) (evidence : Citation → Selection → Evidence)
    (prior : Checkpoint) (reader : Reader) (limit : Nat) (page : Page) (notify : Page → IO Unit)
    (ok : Core.step reader interpret observe registry prior limit select evidence callback s =
      .ok (.ok page) t)
    (sound : Reflects rep registry callback)
    (initial : ∀ progress u, Remote.poll reader prior.cursor limit s = .ok (.ok progress) u →
      ∃ state, rep u state)
    (failure : ∃ cause, (Core.notify prior page notify t).val.2 = .error cause)
    (other : Provider) (onReceipt : Item → Key → IO Unit)
    (read : Reader) (bound : Nat) (again : Page) (x y : Token) (view : Token → Model → Prop)
    (next : Core.step read interpret observe other prior bound select evidence onReceipt x =
      .ok (.ok again) y)
    (correct : Reflects view other onReceipt)
    (sameRows : ∀ p q u v,
      Remote.poll reader prior.cursor limit s = .ok (.ok p) u →
      Remote.poll read prior.cursor bound x = .ok (.ok q) v → p.reports = q.reports)
    (resume : ∀ final q v, rep t final → Remote.poll read prior.cursor bound x = .ok (.ok q) v →
      ∃ retained, view v retained ∧ Keeps final retained) :
    (Core.notify prior page notify t).val.1 = prior ∧
    page.registrations.toList ≠ [] ∧
    again.registrations = page.registrations ∧
    ∃ q v saved, Remote.poll read prior.cursor bound x = .ok (.ok q) v ∧ view v saved ∧
      ∀ upper, Recovery.Calls upper saved saved page.registrations.toList := by
  obtain ⟨old, present, final, finalRep, replay⟩ :=
    model_retry interpret observe select evidence prior reader limit page notify ok sound initial failure
  obtain ⟨progress, u, table, poll, order, _, _, _⟩ :=
    step_returns interpret observe registry select evidence callback reader prior limit page ok
  obtain ⟨new, v, _, poll', order', rounds', _, _⟩ :=
    step_returns interpret observe other select evidence onReceipt read prior bound again next
  obtain ⟨saved, savedRep, preserved⟩ := resume final new v finalRep poll'
  have calls := replay saved preserved
  have kept := (calls 0).recorded_all
  obtain ⟨last, _, extended, retained⟩ := rounds'.retained savedRep correct
  rw [sameRows _ _ _ _ poll poll', order'] at order
  refine ⟨old, present, ?_, new, v, saved, poll', savedRep, calls⟩
  exact Array.toList_inj.mp (same_pairs last _ _ (congrArg Prod.snd (Option.some.inj order))
    retained (fun p h => extended _ _ (kept p h)))

end Hydra.Controller.ReportMaterialization.Runtime
