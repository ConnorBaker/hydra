module

public import HydraRegistryRealizationApi.RealizationRegistration
public import HydraQueueLaws.Registry.ReportMaterialization.History
public import Mathlib.Data.List.Forall2
import all HydraRegistryLaws.Protocol.ReportMaterialization
import all HydraQueueLaws.Registry.ReportMaterialization.History
import all HydraQueueLaws.Registry.ReportMaterialization.Runtime
import all HydraQueueLaws.Registry.ReportMaterialization.Interrupted
import HydraFoundationProof.WP

/-! Sound realization inventory entries from one protected registration
history. These are membership claims, independent of completeness,
ordering, and the separate trigger and worker observations. -/

namespace Hydra.Controller.RealizationInventory

open Hydra.Completion (Key)
open Hydra.Evaluator.Journal (Attempt)
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Hydra.Controller.ReportMaterialization
open Hydra.WP Std.WP

public abbrev Model := Hydra.Realization.Registration.State Attempt (List String) String ByteArray
public abbrev Row := SelectedIntent × Key

/-- Every observed intent carries the ordinal, evidence and key protected
at this cut, indexed by the full origin. -/
@[expose] public def Reflects (cut : Model) (rows : Array Row) : Prop :=
  ∀ r ∈ rows, cut.bindings r.1.origin = some ⟨r.1.ordinal, r.1.evidence, r.2⟩

/-- One committed positive transition in the supplied registration history.
Its caller need not have seen the receipt. -/
@[expose] public def Registered (start : Model) (calls : List (Nat × SelectedIntent)) (row : Row) : Prop :=
  ∃ prior limit next later,
    calls = prior ++ (limit, row.1) :: later ∧
    (Runtime.history start prior).ensure limit row.1 = (.registered row.2, next)

/-- Later operations, including conflicting retries, preserve the exact
evidence and key of this registration. -/
public theorem Registered.retained {start : Model} {calls : List (Nat × SelectedIntent)} {row : Row}
    (registered : Registered start calls row) :
    (Runtime.history start calls).bindings row.1.origin = some ⟨row.1.ordinal, row.1.evidence, row.2⟩ := by
  obtain ⟨prior, limit, next, later, rfl, committed⟩ := registered
  have kept := (Runtime.hidden_receipt prior committed later).2
  unfold Runtime.history at committed ⊢
  rw [List.foldl_append, List.foldl_cons]
  dsimp only
  rw [committed]
  exact kept

/-- Any finite suffix of the registration history preserves prior rows. -/
public theorem Reflects.later {cut : Model} {rows : Array Row}
    (sound : Reflects cut rows) (calls : List (Nat × SelectedIntent)) :
    Reflects (Runtime.history cut calls) rows := by
  intro row member
  exact Runtime.history_keeps cut calls row.1 row.2 (sound row member)

local notation "Token" => ST.Internal.Void IO.RealWorld
variable {s t : Token}

section
set_option experimental.vcgen true

private theorem pure_apply {ε α : Type} (x : α) (s : Token) :
    (pure x : EIO ε α) s = .ok x s := by
  apply Triple.ok_of
  vcgen

private theorem bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β} {b : β} {s t : Token} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen
    grind
  · rintro ⟨a, u, hx, hf⟩
    rw [EIO.bind_of_ok _ hx, hf]

end

public scoped instance : LawfulMonad IO := LawfulMonad.mk' _
  (by
    intro α x
    funext w
    cases hx : x w with
    | ok a u =>
      apply Triple.ok_of
      set_option experimental.vcgen true in
      vcgen <;> grind
    | error e u =>
      apply Triple.error_of
      set_option experimental.vcgen true in
      vcgen <;> grind)
  (by
    intro α β x f
    funext w
    exact EIO.bind_of_ok _ (pure_apply x w))
  (by
    intro α β γ x f g
    funext w
    cases hx : x w with
    | error e u =>
      rw [EIO.bind_of_error _ hx, EIO.bind_of_error _ (EIO.bind_of_error _ hx)]
    | ok a u =>
      have hxf : (x >>= f) w = f a u := EIO.bind_of_ok _ hx
      rw [EIO.bind_of_ok _ hx]
      cases hf : f a u with
      | error e v =>
        rw [EIO.bind_of_error _ (by rw [hxf, hf]), EIO.bind_of_error _ hf]
      | ok b v =>
        rw [EIO.bind_of_ok _ (by rw [hxf, hf]), EIO.bind_of_ok _ hf])

/-- A successful traversal preserves the input position of every returned row. -/
public theorem mapped {α β : Type} {f : α → IO β} {xs : Array α} {ys : Array β}
    (h : xs.mapM f s = .ok ys t) :
    List.Forall₂ (fun x y => ∃ a b, f x a = .ok y b) xs.toList ys.toList := by
  rw [Array.mapM_eq_mapM_toList, ← bind_pure_comp] at h
  obtain ⟨items, _, done, h⟩ := bind_ok.mp h
  rw [pure_apply] at h
  cases h
  rw [List.toList_toArray]
  clear h
  generalize xs.toList = inputs at *
  induction inputs generalizing s items with
  | nil => rw [List.mapM_nil] at done; rw [pure_apply] at done; cases done; exact .nil
  | cons x xs ih =>
    rw [List.mapM_cons] at done
    obtain ⟨y, u, first, tail⟩ := bind_ok.mp done
    obtain ⟨_, _, rest, tail⟩ := bind_ok.mp tail
    rw [pure_apply] at tail
    cases tail
    exact .cons ⟨s, u, first⟩ (ih _ rest)

end Hydra.Controller.RealizationInventory
