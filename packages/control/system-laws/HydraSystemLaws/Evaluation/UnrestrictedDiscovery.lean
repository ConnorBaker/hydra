module

public import HydraEvaluation.IetsInventoryJournal.Partition
public import HydraNixLaws.Iets
public import HydraStoreApi.Evaluation

/-!
# Unrestricted Iets discovery coverage

Combines `Iets.controlled_spawn` process isolation, single effective input
binding across all partition chunks, and `partitionTree_sound` to characterize
reported jobs, diagnostics, certified absences, and uncertified unknowns over
a common attribute tree `actual`. Paths beneath unresolved, erroring, or
skipped ancestors or uncertified aggregates stay outside `certified` and
therefore observe `.unknown` rather than false `.absent`.
-/

namespace Hydra.Evaluator.IetsInventoryJournal

open Hydra.Evaluation
open Hydra.Evaluator.IetsInventory (Producer)
open Hydra.Evaluator.ShardPlanner (Geometry)

/-- Shared effective input binding and isolated spawn configuration across
every chunk producer in a partitioned Iets evaluation run. -/
public structure EffectiveInputContext (g : Geometry) (expected : List Producer)
    (binding : ByteArray) where
  /-- Per-producer verified launch descriptor. -/
  launch : Producer → IetsContext.Launch
  /-- Per-producer prepared command arguments. -/
  prepared : Producer → Array String
  /-- Every expected producer binds the exact same effective input bytes. -/
  commonBinding : ∀ p ∈ expected, p.binding = binding
  /-- Each worker launches with no inherited environment and rooted at `/`. -/
  isolated : ∀ p ∈ expected,
    let req := Iets.spawnArgs (launch p).executable (prepared p) (some (launch p))
    req.inheritEnv = false ∧ req.env = (launch p).environment ∧ req.cwd = some ⟨"/"⟩

/-- Construct an `EffectiveInputContext` directly from `Iets.controlled_spawn`
once all expected producers share one effective input binding. -/
public def EffectiveInputContext.ofControlledSpawn {g : Geometry}
    {expected : List Producer} {binding : ByteArray}
    (launch : Producer → IetsContext.Launch)
    (prepared : Producer → Array String)
    (commonBinding : ∀ p ∈ expected, p.binding = binding) :
    EffectiveInputContext g expected binding where
  launch := launch
  prepared := prepared
  commonBinding := commonBinding
  isolated := fun p _ => by
    have h := Iets.controlled_spawn (launch p) (prepared p)
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- First reported job or diagnostic across the checked partition projections. -/
@[expose] public def combinedReport {g : Geometry} (views : List (Projection g))
    (name : List String) : Option (Except Iets.Diagnostic Iets.Job) :=
  views.findSome? (·.answer name)

private theorem findSome?_eq_some_iff_of_agree {α β : Type*} (xs : List α) (f : α → Option β)
    (b : β) (agree : ∀ x ∈ xs, ∀ y ∈ xs, ∀ b₁ b₂, f x = some b₁ → f y = some b₂ → b₁ = b₂) :
    xs.findSome? f = some b ↔ ∃ x ∈ xs, f x = some b := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    cases hfx : f x with
    | some b' =>
      simp only [List.findSome?_cons, hfx, Option.some.injEq]
      constructor
      · intro hb
        subst hb
        exact ⟨x, List.mem_cons_self, hfx⟩
      · rintro ⟨y, hy, hfy⟩
        exact agree x List.mem_cons_self y hy b' b hfx hfy
    | none =>
      simp only [List.findSome?_cons, hfx]
      rw [ih (fun a ha c hc b₁ b₂ h₁ h₂ =>
        agree a (List.mem_cons_of_mem x ha) c (List.mem_cons_of_mem x hc) b₁ b₂ h₁ h₂)]
      constructor
      · rintro ⟨y, hy, hfy⟩
        exact ⟨y, List.mem_cons_of_mem x hy, hfy⟩
      · rintro ⟨y, hy, hfy⟩
        rcases List.mem_cons.mp hy with rfl | hrest
        · rw [hfx] at hfy; cases hfy
        · exact ⟨y, hrest, hfy⟩

/-- Under a single effective input binding, isolated worker launches, and a
checked `partitionTree` family over matched same-run mixed journals:
1. every chunk producer shares `binding`, runs isolated, and has a distinct
   `(authority, attempt)` identity in chunk order;
2. present jobs and diagnostics agree pointwise with `actual`;
3. absence holds precisely on `certified` paths absent in `actual` (where
   `certified` excludes unresolved/erroring/skipped ancestors and uncertified
   aggregates);
4. unreported paths outside `certified` yield `.unknown`, never `.absent`. -/
public theorem unrestricted_discovery_coverage {g : Geometry}
    {expected : List Producer} {journals : List (Sealed g)}
    {views : List (Projection g)} {binding : ByteArray}
    (ok : partitionTree expected journals = some views)
    (ctx : EffectiveInputContext g expected binding)
    (actual : List String → Option (Except Iets.Diagnostic Iets.Job))
    (children : List String → Set String)
    (report : ∀ journal ∈ journals, ∀ row observed, journal.Cites row →
      row.event = .report observed → actual observed.name = some observed.result)
    (inventory : ∀ journal ∈ journals, ∀ row frame, journal.Cites row →
      row.event = .inventory frame → actual frame.request.path = none ∧
        frame.Represents (children frame.request.path))
    (leaf : ∀ path result, actual path = some result → ∀ child suffix,
      actual (path ++ child :: suffix) = none)
    (edge : ∀ path child suffix result, actual (path ++ child :: suffix) = some result →
      child ∈ children path)
    (certified : Set (List String)) :
    let discovery : Discovery (List String) Iets.Job Iets.Diagnostic :=
      ⟨combinedReport views, certified⟩
    (views.map (·.replay.invocation.chunk) = g.chunks.toList ∧
      views.map (·.replay.invocation.producer) = expected ∧
      (expected.map fun p => (p.authority, p.attempt)).Nodup ∧
      (∀ p ∈ expected, p.binding = binding ∧
        let req := Iets.spawnArgs (ctx.launch p).executable (ctx.prepared p) (some (ctx.launch p))
        req.inheritEnv = false ∧ req.cwd = some ⟨"/"⟩)) ∧
    (∀ name job, discovery.lookup name = .present job ↔ actual name = some (.ok job)) ∧
    (∀ name diag, discovery.lookup name = .error diag ↔ actual name = some (.error diag)) ∧
    (∀ name, discovery.lookup name = .absent ↔ name ∈ certified ∧ actual name = none) ∧
    (∀ name, name ∉ certified → actual name = none → discovery.lookup name = .unknown) := by
  intro discovery
  have hroster := partitionTree_roster ok
  have hsound : ∀ name result, (∃ p ∈ views, p.answer name = some result) ↔ actual name = some result :=
    partitionTree_sound ok actual children report inventory leaf edge
  have hrep : ∀ name result, combinedReport views name = some result ↔ actual name = some result := by
    intro name result
    rw [combinedReport, findSome?_eq_some_iff_of_agree views (·.answer name) result ?_]
    · exact hsound name result
    · intro x hx y hy b₁ b₂ h₁ h₂
      have ha₁ := (hsound name b₁).mp ⟨x, hx, h₁⟩
      have ha₂ := (hsound name b₂).mp ⟨y, hy, h₂⟩
      exact Option.some.inj (ha₁.symm.trans ha₂)
  have hnone : ∀ name, combinedReport views name = none ↔ actual name = none := by
    intro name
    constructor
    · intro h
      cases ha : actual name with
      | none => rfl
      | some res =>
        have hs := (hrep name res).mpr ha
        rw [h] at hs
        cases hs
    · intro h
      cases hc : combinedReport views name with
      | none => rfl
      | some res =>
        have ha := (hrep name res).mp hc
        rw [h] at ha
        cases ha
  refine ⟨⟨hroster.2.1, hroster.2.2.1, hroster.2.2.2, fun p hp =>
      ⟨ctx.commonBinding p hp, (ctx.isolated p hp).1, (ctx.isolated p hp).2.2⟩⟩, ?_, ?_, ?_, ?_⟩
  · intro name job
    rw [Discovery.lookup_present_iff]
    exact hrep name (.ok job)
  · intro name diag
    rw [Discovery.lookup_error_iff]
    exact hrep name (.error diag)
  · intro name
    rw [Discovery.lookup_absent_iff]
    exact ⟨fun ⟨hn, hc⟩ => ⟨hc, (hnone name).mp hn⟩, fun ⟨hc, ha⟩ => ⟨(hnone name).mpr ha, hc⟩⟩
  · intro name hnot ha
    exact (Discovery.lookup_unknown_iff discovery name).mpr ⟨(hnone name).mpr ha, hnot⟩

end Hydra.Evaluator.IetsInventoryJournal
