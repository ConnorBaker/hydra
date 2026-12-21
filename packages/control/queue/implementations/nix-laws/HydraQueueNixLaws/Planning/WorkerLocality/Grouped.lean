module

public import HydraFoundationProof.WP
public import HydraPlanningLaws.Forecast.Locality.Grouped.Cost
public import HydraQueueNix.Planning.WorkerLocality.Grouped
public import HydraQueueNixLaws.Planning.WorkerLocality
import all HydraQueueNix.Planning.WorkerLocality
import all HydraQueueNix.Planning.WorkerLocality.Grouped
import all HydraQueueNixLaws.Planning.WorkerLocality
import HydraFoundationProof.Distinct
import HydraPlanningLaws.Forecast.Locality.Grouped.Coverage
import Std.Data.HashSet.Lemmas

/-! Coverage, budget trace, and joint inventory cost decrease for grouped worker locality. -/

namespace Hydra.Controller.Planning.WorkerLocality.Grouped

open Hydra.Scheduler Hydra.Completion
open Hydra.Controller.DurableQueue.RealizationEligibility (Policy)
open Hydra.Scheduler.Locality.Grouped (Change Reading Inventory coverage improves improves_cost)
open Hydra.WP Std.WP

variable {offers : Capture} {policy : Policy} {clock : IO Nat} {observe : ObserveGroup}
  {deadline last cut : Nat} {s t : World} {estimate : Locality.Estimate}

private theorem map_result {α β γ : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (ok : xs.mapM f = some ys) (left : α → γ) (right : β → γ)
    (step : ∀ x y, f x = some y → left x = right y) :
    xs.map left = ys.map right := by
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.Forall₂.imp step (List.mapM_eq_some_iff_forall₂.mp ok)

private def key (target : Target offers policy) :=
  (target.route.claimant, target.selection.expected.derivationPath)

private theorem selected_exact {batch group : Batch offers policy} {plan : Snapshot.Plan}
    (found : selected batch plan = some group)
    (dest : Snapshot.Selection → UInt64 × String)
    (aligned : ∀ x ∈ batch, dest x.choice = key x) :
    plan.selected.toList.map dest = group.toList.map key ∧
    ∀ x ∈ group, dest x.choice = key x := by
  have result := congrArg (Array.toList <$> ·) found
  unfold selected at result
  rw [Array.toList_mapM] at result
  have pick (x : Snapshot.Selection) (y : Target offers policy)
      (h : batch.find? (·.choice == x) = some y) : dest x = dest y.choice := by
    have same := Array.find?_some h
    exact congrArg dest (beq_iff_eq.mp same).symm
  have choices := map_result result dest (fun x => dest x.choice) pick
  have roots := map_result result dest key fun x y h =>
    (pick x y h).trans (aligned y (Array.mem_of_find?_eq_some h))
  refine ⟨roots, ?_⟩
  simpa only [Array.mem_toList_iff] using List.map_eq_map_iff.mp (choices.symm.trans roots)

private theorem read_exact {group : Batch offers policy} {r : Reading}
    (ok : read clock observe deadline last estimate group s = .ok (some (cut, r)) t) :
    ∀ path, path ∈ r.scores.map Prod.fst ↔
      path ∈ group.toList.map (·.selection.expected.derivationPath) := by
  have exactScores : ∃ values, scores estimate group = some values ∧ r.scores = values := by
    apply Triple.of_ok ok
    unfold read
    set_option experimental.vcgen true in vcgen
    all_goals subst_vars
    all_goals grind
  obtain ⟨values, h, eq⟩ := exactScores
  unfold scores at h
  simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Bind.bind] at h
  obtain ⟨xs, listed, rfl⟩ := h
  have keys := map_result listed (·.selection.expected.derivationPath) Prod.fst fun x y found => by
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at found
    obtain ⟨_, _, rfl⟩ := found
    rfl
  intro path
  rw [eq, keys]
  simp only [List.mem_map, List.mem_distinct]

private theorem filtered (xs : Batch offers policy) (k : UInt64) (p : String) :
    p ∈ (xs.filter (·.route.claimant == k)).toList.map (·.selection.expected.derivationPath) ↔
      (k, p) ∈ xs.toList.map key := by
  simp only [List.mem_map, Array.mem_toList_iff, Array.mem_filter, beq_iff_eq, key,
    Prod.mk.injEq, and_assoc]

private theorem paths (xs : Batch offers policy) (k : UInt64) (p : String)
    (dest : Snapshot.Selection → UInt64 × String)
    (aligned : ∀ x ∈ xs, dest x.choice = key x) :
    (k, p) ∈ xs.toList.map key ↔ p ∈
      ((xs.filter (·.route.claimant == k)).map (·.choice)).toList.map (fun c => (dest c).2) := by
  rw [← filtered, Array.toList_map, List.map_map]
  apply iff_of_eq
  congr 1
  apply List.map_eq_map_iff.mpr
  intro x mem
  simp only [Array.mem_toList_iff, Array.mem_filter] at mem
  exact (congrArg Prod.snd (aligned x mem.1)).symm

private def Exact (old new : Batch offers policy) (c : Change) : Prop :=
  (∀ p, p ∈ c.before.scores.map Prod.fst ↔ (c.store, p) ∈ old.toList.map key) ∧
  (∀ p, p ∈ c.after.scores.map Prod.fst ↔ (c.store, p) ∈ new.toList.map key)

/-- Each store omitted by the actual pricing loop retains its roots.
The scores on both sides of every returned change cover exactly the
selected roots at its store. No truth assumption on byte counts is used. -/
public theorem costs_groups {batch : Array (Target offers policy)}
    {incumbent proposed : Snapshot.Plan} {cs : List Change}
    (ok : costs clock observe deadline last batch estimate incumbent proposed s =
      .ok (some (cut, cs)) t)
    (dest : Snapshot.Selection → UInt64 × String)
    (aligned : ∀ x ∈ batch,
      dest x.choice = (x.route.claimant, x.selection.expected.derivationPath)) :
    (∀ store : UInt64, (∀ path : String, (store, path) ∈ incumbent.selected.toList.map dest ↔
      (store, path) ∈ proposed.selected.toList.map dest) ∨ ∃ c ∈ cs, c.store = store) ∧
    ∀ c ∈ cs,
      (∀ path, path ∈ c.before.scores.map Prod.fst ↔
        (c.store, path) ∈ incumbent.selected.toList.map dest) ∧
      (∀ path, path ∈ c.after.scores.map Prod.fst ↔
        (c.store, path) ∈ proposed.selected.toList.map dest) := by
  unfold costs at ok
  split at ok <;> try cases (EIO.pure_ok ok).1
  cases initial : selected batch incumbent <;> rw [initial] at ok
  · cases (EIO.pure_ok ok).1
  rename_i old
  cases final : selected batch proposed <;> rw [final] at ok
  · cases (EIO.pure_ok ok).1
  rename_i new
  obtain ⟨before, oldKey⟩ := selected_exact initial dest aligned
  obtain ⟨after, newKey⟩ := selected_exact final dest aligned
  simp only [before, after]
  dsimp only at ok
  obtain ⟨⟨exit, acc, time⟩, u, run, done⟩ := EIO.bind_ok ok
  clear ok
  let Same := fun k => ∀ p, (k, p) ∈ old.toList.map key ↔ (k, p) ∈ new.toList.map key
  have remaining : ∀ k, k ∈ ((old ++ new).toList.map (·.route.claimant)).distinct ∨
      Same k ∨ ∃ c ∈ ([] : List Change), c.store = k := by
    intro k
    simp only [List.mem_distinct, List.mem_map, Array.mem_toList_iff, Array.mem_append]
    by_cases h : ∃ x, (x ∈ old ∨ x ∈ new) ∧ x.route.claimant = k
    · exact .inl h
    · right; left; intro p; simp only [List.mem_map, Array.mem_toList_iff, key, Prod.mk.injEq]; grind
  have exactSoFar : ∀ c ∈ ([] : List Change), Exact old new c := by simp
  generalize ((old ++ new).toList.map (·.route.claimant)).distinct = todo at run remaining
  generalize ([] : List Change) = seen at run remaining exactSoFar
  induction todo generalizing seen last s with
  | nil =>
    rw [List.forIn_nil] at run
    obtain ⟨⟨rfl, rfl, _⟩, rfl⟩ := EIO.pure_ok run
    obtain ⟨hSome, rfl⟩ := EIO.pure_ok done
    cases hSome
    exact ⟨fun k => (remaining k).resolve_left (by simp), exactSoFar⟩
  | cons store rest ih =>
    rw [List.forIn_cons] at run
    obtain ⟨step, b, acted, next⟩ := EIO.bind_ok run
    dsimp only at acted
    cases head : ((old.filter (·.route.claimant == store)) ++
      (new.filter (·.route.claimant == store)))[0]? <;> rw [head] at acted
    · obtain ⟨rfl, rfl⟩ := EIO.pure_ok acted; obtain ⟨⟨rfl, _, _⟩, rfl⟩ := EIO.pure_ok next
      cases (EIO.pure_ok done).1
    dsimp only at acted
    split at acted
    · split at acted
      · rename_i unchanged; obtain ⟨rfl, rfl⟩ := EIO.pure_ok acted
        refine ih _ next (fun k => ?_) exactSoFar
        rcases remaining k with h | h
        · rcases List.mem_cons.mp h with rfl | mem
          · exact .inr (.inl fun p => by
              rw [paths old _ p dest oldKey, paths new _ p dest newKey, beq_iff_eq.mp unchanged])
          · exact .inl mem
        · exact .inr h
      · obtain ⟨_ | ⟨middle, prev⟩, _, first, step⟩ := EIO.bind_ok acted
        · obtain ⟨rfl, rfl⟩ := EIO.pure_ok step; obtain ⟨⟨rfl, _, _⟩, rfl⟩ := EIO.pure_ok next
          cases (EIO.pure_ok done).1
        obtain ⟨_ | ⟨finish, curr⟩, _, second, step⟩ := EIO.bind_ok step
        · obtain ⟨rfl, rfl⟩ := EIO.pure_ok step; obtain ⟨⟨rfl, _, _⟩, rfl⟩ := EIO.pure_ok next
          cases (EIO.pure_ok done).1
        obtain ⟨rfl, rfl⟩ := EIO.pure_ok step
        refine ih _ next (fun k => ?_) (fun c mem => ?_)
        · rcases remaining k with h | h | ⟨c, mem, eq⟩
          · rcases List.mem_cons.mp h with rfl | mem
            · exact .inr (.inr ⟨_, List.mem_cons_self, rfl⟩)
            · exact .inl mem
          · exact .inr (.inl h)
          · exact .inr (.inr ⟨c, List.mem_cons_of_mem _ mem, eq⟩)
        · rcases List.mem_cons.mp mem with rfl | prior
          · exact ⟨fun p => (read_exact first p).trans (filtered old store p),
                   fun p => (read_exact second p).trans (filtered new store p)⟩
          · exact exactSoFar c prior
    · obtain ⟨rfl, rfl⟩ := EIO.pure_ok acted; obtain ⟨⟨rfl, _, _⟩, rfl⟩ := EIO.pure_ok next
      cases (EIO.pure_ok done).1

section
set_option experimental.vcgen true

variable {incumbent : Snapshot.Plan} {group : ObserveGroup}
  {advice : PhaseAdvice.Advice offers.snapshot incumbent}

private theorem checked {authority : LedgerLineage} {batch : Array (Target offers policy)}
    {estimate : Locality.Estimate} {after deadline : Nat}
    {proposal : PhaseAdvice.Advice offers.snapshot incumbent}
    (ok : decideChange clock group authority batch estimate after deadline proposal s = .ok advice t)
    (changed : advice.result.1 ≠ incumbent) :
    advice = proposal ∧
    ∃ last changes a b final,
      costs clock group deadline after batch estimate incumbent advice.result.1 s =
        .ok (some (last, changes)) a ∧ improves changes = true ∧
      authority.verify a = .ok () b ∧ clock b = .ok final t ∧
      after ≤ last ∧ last ≤ final ∧ final < deadline := by
  apply Triple.of_ok ok
  unfold decideChange
  vcgen
  all_goals subst_vars
  all_goals try rfl
  all_goals try (exfalso; exact changed PhaseAdvice.Advice.unavailable_plan)
  all_goals try (exfalso; rw [proposal.changed_iff.mpr changed] at *; exact ‹¬ _ = true› (by decide))
  · rename_i _ _ _ last changes hImp u _ hVer _ hClk hBounds hCosts
    cases u
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hBounds
    exact ⟨last, changes, _, _, _, hCosts, hImp, hVer, hClk,
      hBounds.1.1, hBounds.1.2, hBounds.2⟩

/-- A move requires the actual additive comparison and a strict decrease
in the checked joint readings for those two plans. Recheck lineage and
the original exclusive deadline after pricing the changed groups. -/
public theorem refine_changed {config : Config} {observe : Observe}
    {lineage : Option LedgerLineage} {pool : String}
    {planner : Snapshot → IO (Except String Snapshot.Plan)}
    (ok : refine clock config policy observe group lineage pool planner offers incumbent s =
      .ok advice t)
    (valid : offers.snapshot.validate incumbent = .ok ())
    (changed : advice.result.1 ≠ incumbent) :
    ∃ authority u start a b batch estimate cut c after last changes x y final,
      let deadline := start + config.timeoutMs
      lineage = some authority ∧
      Compared clock config policy observe authority planner offers incumbent advice.result.1 s u ∧
      clock s = .ok start a ∧ authority.verify a = .ok () b ∧
      probe clock observe deadline start (offers := offers) (policy := policy) batch b =
        .ok (some (cut, estimate)) c ∧
      Improvement offers policy observe deadline estimate incumbent advice.result.1 ∧
      costs clock group deadline after batch.toArray estimate incumbent advice.result.1 u =
        .ok (some (last, changes)) x ∧ improves changes = true ∧
      authority.verify x = .ok () y ∧ clock y = .ok final t ∧
      start ≤ after ∧ after ≤ last ∧ last ≤ final ∧ final < deadline := by
  apply Triple.of_ok ok
  unfold refine attempt
  vcgen
  all_goals try (exfalso; grind [PhaseAdvice.Advice.result, PhaseAdvice.Advice.unavailable_plan])
  subst_vars
  obtain ⟨u, trace, start, batch, estimate, after, a, first, early, _, _,
    ⟨b, c, cut, verify, probed⟩, improvement, done⟩ :=
    compared ‹comparePlacement _ _ _ _ _ _ _ _ _ _ = .ok _ _›
      (fun _ _ _ _ _ _ h => (checked h changed).1) valid changed
  obtain ⟨_, last, changes, x, y, final, priced, strict, again, timed, bounds⟩ :=
    checked done changed
  exact ⟨_, u, start, a, b, batch.toList, estimate, cut, c, after, last,
    changes, x, y, final, rfl, trace, first, verify, probed, improvement,
    by simpa using priced, strict, again, timed, early, bounds⟩

end

/-- Interpret a selection through its original named proposal. The default
outside this domain is irrelevant for every captured probe target. -/
public def destination (offers : Capture) (choice : Snapshot.Selection) : UInt64 × String :=
  match offers.callFor choice.requestId choice.alternative.id with
  | none => default
  | some grant =>
    match Agent.LaunchDescriptor.NamedCapacity.interpret grant.val.request.descriptor with
    | .ok (_, expected) => (grant.val.request.claimant, expected.derivationPath)
    | .error _ => default

/-- The cost function names exactly the store and root used for the probe. -/
public theorem destination_target (target : Target offers policy) :
    destination offers target.choice =
      (target.route.claimant, target.selection.expected.derivationPath) := by
  simp [destination, target.captured, target.selection.decoded, target.claimant]

variable {incumbent : Snapshot.Plan} {group : ObserveGroup}
  {advice : PhaseAdvice.Advice offers.snapshot incumbent}

/-- A changed placement admits these actual observations. Under one stable
inventory that explains both readings at each changed store, the full plan
cost decreases, counting each missing path once per receiving store. -/
public theorem moved_cost {config : Config} {observe : Observe}
    {lineage : Option LedgerLineage} {pool : String}
    {planner : Snapshot → IO (Except String Snapshot.Plan)}
    (ok : refine clock config policy observe group lineage pool planner offers incumbent s =
      .ok advice t)
    (valid : offers.snapshot.validate incumbent = .ok ())
    (changed : advice.result.1 ≠ incumbent) :
    ∃ authority u start a b batch estimate cut c after last changes x y final,
      let deadline := start + config.timeoutMs
      lineage = some authority ∧
      Compared clock config policy observe authority planner offers incumbent advice.result.1 s u ∧
      clock s = .ok start a ∧ authority.verify a = .ok () b ∧
      probe clock observe deadline start (offers := offers) (policy := policy) batch b =
        .ok (some (cut, estimate)) c ∧
      costs clock group deadline after batch.toArray estimate incumbent advice.result.1 u =
        .ok (some (last, changes)) x ∧ improves changes = true ∧
      authority.verify x = .ok () y ∧ clock y = .ok final t ∧ final < deadline ∧
      ∀ i : Inventory, (∀ c ∈ changes, i.reports c.store c.before ∧ i.reports c.store c.after) →
        i.cost (destination offers) advice.result.1 < i.cost (destination offers) incumbent := by
  obtain ⟨authority, u, start, a, b, batch, estimate, cut, c, after, last, changes, x, y, final,
    pinned, compared, first, checked, probed, _, priced, strict, again, timed, _, _, _, early⟩ :=
    refine_changed ok valid changed
  refine ⟨authority, u, start, a, b, batch, estimate, cut, c, after, last, changes, x, y, final,
    pinned, compared, first, checked, probed, priced, strict, again, timed, early, ?_⟩
  intro i reports
  obtain ⟨common, apart, old, new⟩ :=
    coverage (costs_groups priced (destination offers) (fun target _ => destination_target target))
  exact improves_cost strict apart ⟨old, fun c hc => (reports c hc).1⟩
    ⟨new, fun c hc => (reports c hc).2⟩

end Hydra.Controller.Planning.WorkerLocality.Grouped
