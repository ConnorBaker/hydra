module

public import HydraStore.DerivationFootprint
public import HydraStoreNixLaws.Closure
import all HydraStore.DerivationFootprint
public import HydraFoundationProof.WP
import Std.Data.TreeMap.Lemmas

/-! Relate a worker's grouped estimate to the two metadata tables it compared.
No observation here reads the contents or proves a stable store snapshot. -/

namespace Hydra.Store.DerivationFootprint

open PublicationEvidence
open Hydra.WP Std.WP

/-- The score is precisely the sum over absent rows, provided all
registrations that are present agree. Each path is counted once when
the rows are the entries of the source table. -/
public theorem missing_eq_some_iff (localRows : Table) (rows : List (String × Metadata))
    (bytes : Nat) :
    missing localRows rows = some bytes ↔
      (∀ row ∈ rows, ∀ observed, localRows[row.1]? = some observed → observed = row.2) ∧
      bytes = ((rows.filter fun row => localRows[row.1]?.isNone).map (·.2.narSize)).sum := by
  induction rows generalizing bytes with
  | nil => simp [missing, eq_comm]
  | cons row rest ih =>
    obtain ⟨path, expected⟩ := row
    simp only [List.forall_mem_cons]
    cases entry : localRows[path]? with
    | none =>
      simp only [missing, entry, Bind.bind, Option.bind_eq_some_iff, ih, List.filter_cons, Option.isNone_none,
        ↓reduceIte, List.map_cons, List.sum_cons]
      simp [eq_comm]
    | some actual =>
      by_cases same : actual = expected <;>
        simp [missing, entry, ih, same]

/-- For positive source sizes, zero means every measured source row
has an exact local registration. This is a statement about the rows
supplied to the comparison, not the physical contents of the store. -/
public theorem missing_zero_iff (localRows : Table) (rows : List (String × Metadata))
    (sizes : ∀ row ∈ rows, 0 < row.2.narSize) :
    missing localRows rows = some 0 ↔ ∀ row ∈ rows, localRows[row.1]? = some row.2 := by
  induction rows with
  | nil => simp [missing]
  | cons row rest ih =>
    obtain ⟨path, expected⟩ := row
    simp only [List.forall_mem_cons] at sizes ⊢
    specialize ih sizes.2
    rw [← ih]
    cases h : missing localRows rest <;> cases entry : localRows[path]? <;>
      simp [missing, h, entry, sizes.1.ne']

/-- For a table of distinct source addresses, a successful comparison supplies
a duplicate-free list of exactly the missing paths. Sizes need agree only on
those paths. Registrations present in both tables agree. -/
public theorem missing_paths {expected actual : Table} {bytes : Nat}
    (measured : missing actual expected.toList = some bytes) :
    (∀ (path : String) m n, expected[path]? = some m → actual[path]? = some n → n = m) ∧
    ∃ paths : List String, paths.Nodup ∧
      (∀ path, path ∈ paths ↔ (∃ m, expected[path]? = some m) ∧ actual[path]? = none) ∧
      ∀ size : String → Nat,
        (∀ (path : String) m, expected[path]? = some m → actual[path]? = none → size path = m.narSize) →
        bytes = (paths.map size).sum := by
  obtain ⟨same, total⟩ := (missing_eq_some_iff ..).mp measured
  let absent := expected.toList.filter fun row => actual[row.1]?.isNone
  refine ⟨fun path m n src dst =>
    same (path, m) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr src) n dst,
    absent.map Prod.fst, ?_, ?_, ?_⟩
  · have unique : (expected.toList.map Prod.fst).Nodup := by
      rw [Std.TreeMap.map_fst_toList_eq_keys]
      exact Std.TreeMap.nodup_keys
    exact List.pairwise_map.mpr ((List.pairwise_map.mp unique).filter _)
  · intro path
    simp [absent, List.mem_map, Std.TreeMap.mem_toList_iff_getElem?_eq_some]
  · intro size sizes
    rw [total, List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨path, m⟩ mem
    obtain ⟨src, dst⟩ := List.mem_filter.mp mem
    exact (sizes path m (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp src)
      (Option.isNone_iff_eq_none.mp dst)).symm

private abbrev OptReader (ρ α : Type) := OptionT (ReaderT ρ IO) α

private theorem optReader_bind_ok {ρ α β : Type} {x : OptReader ρ α} {f : α → OptReader ρ β}
    {r : ρ} {b : β} {s t : World} (h : ((x >>= f).run.run r) s = .ok (some b) t) :
    ∃ a u, (x.run.run r) s = .ok (some a) u ∧ ((f a).run.run r) u = .ok (some b) t := by
  rw [Hydra.WP.OptionT.run_bind, Hydra.WP.ReaderT.run_bind] at h
  obtain ⟨o, u, hx, hf⟩ := EIO.bind_ok h
  cases o with
  | none => cases (EIO.pure_ok hf).1
  | some a => exact ⟨a, u, hx, hf⟩

private theorem optReader_guard_ok {ρ : Type} {p : Prop} [Decidable p] {r : ρ} {s t : World}
    (h : ((guard p : OptReader ρ Unit).run.run r) s = .ok (some ()) t) : p ∧ s = t := by
  by_cases hp : p
  · simp only [guard, hp, ↓reduceIte, Hydra.WP.OptionT.run_pure, Hydra.WP.ReaderT.run_pure] at h
    exact ⟨hp, (EIO.pure_ok h).2⟩
  · simp only [guard, hp, ↓reduceIte, Hydra.WP.OptionT.run_failure, Hydra.WP.ReaderT.run_pure] at h
    cases (EIO.pure_ok h).1

private theorem optReader_lift_io_ok {ρ α : Type} {x : IO α} {r : ρ} {a : α} {s t : World}
    (h : ((liftM (m := IO) x : OptReader ρ α).run.run r) s = .ok (some a) t) : x s = .ok a t := by
  rw [Hydra.WP.OptionT.readerT_monadLift_io_run] at h
  obtain ⟨b, u, hx, hp⟩ := EIO.bind_ok h
  obtain ⟨hsome, rfl⟩ := EIO.pure_ok hp
  cases hsome
  exact hx

private theorem measureM_some {valid accept} {nix dir : System.FilePath} {source target : Nix.Client}
    {drvs : Array String} {deadline : Nat} {s t : World}
    {rows : List (String × Metadata)} {actual : Table} {bytes : Nat}
    (h : ((measureM drvs valid accept deadline).run.run ⟨nix, source, target, dir⟩) s =
      .ok (some (rows, actual, bytes)) t) :
    ∃ expected a b finish,
      closure nix source dir drvs deadline s = .ok expected a ∧ accept expected = true ∧
      query nix target dir (expected.toList.map Prod.fst).toArray true deadline a = .ok actual b ∧
      (∀ row ∈ actual.toList, ∀ ref ∈ row.2.references, actual.contains ref = true) ∧
      missing actual expected.toList = some bytes ∧ bytes < UInt64.size ∧
      (liftM IO.monoMsNow : IO Nat) b = .ok finish t ∧ finish < deadline := by
  unfold measureM at h
  rw [Hydra.WP.OptionT.readerT_read_bind] at h
  obtain ⟨_, s1, hg1, h⟩ := optReader_bind_ok h
  obtain ⟨_, rfl⟩ := optReader_guard_ok hg1
  obtain ⟨expected, a, hClos, h⟩ := optReader_bind_ok h
  replace hClos := optReader_lift_io_ok hClos
  obtain ⟨_, s2, hg2, h⟩ := optReader_bind_ok h
  obtain ⟨hAcc, rfl⟩ := optReader_guard_ok hg2
  obtain ⟨act, b, hQry, h⟩ := optReader_bind_ok h
  replace hQry := optReader_lift_io_ok hQry
  obtain ⟨_, s3, hg3, h⟩ := optReader_bind_ok h
  obtain ⟨hClosed, rfl⟩ := optReader_guard_ok hg3
  cases hMiss : missing act expected.toList with
  | none =>
    simp only [hMiss, Hydra.WP.OptionT.run_failure, Hydra.WP.ReaderT.run_pure] at h
    cases (EIO.pure_ok h).1
  | some n =>
    simp only [hMiss] at h
    obtain ⟨finish, s4, hg4, h⟩ := optReader_bind_ok h
    have hNow2 := optReader_lift_io_ok (x := (liftM IO.monoMsNow : IO Nat)) hg4
    obtain ⟨_, s5, hg5, h⟩ := optReader_bind_ok h
    obtain ⟨hLim, rfl⟩ := optReader_guard_ok hg5
    rw [Hydra.WP.OptionT.run_pure, Hydra.WP.ReaderT.run_pure] at h
    obtain ⟨hEq, rfl⟩ := EIO.pure_ok h
    cases hEq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hLim
    simp only [List.all_eq_true, Array.all_eq_true_iff_forall_mem] at hClosed
    exact ⟨expected, a, b, finish, hClos, hAcc, hQry, hClosed, hMiss, hLim.1, hNow2, hLim.2⟩

/-- Source closure traversal followed by the target query on those addresses
with missing registrations permitted only at the target. -/
public def Queried (nix : System.FilePath) (source target : Nix.Client)
    (dir : System.FilePath) (drvs : Array String) (deadline : Nat)
    (expected actual : Table) (a c : World) : Prop :=
  ∃ b, closure nix source dir drvs deadline a = .ok expected b ∧
    query nix target dir (expected.toList.map Prod.fst).toArray true deadline b = .ok actual c

private abbrev Trial := EarlyReturnT (Option Nat) IO

section
set_option experimental.vcgen true

private theorem caught {x : Trial (Option Nat)} {s t : World} {n : Nat}
    (ok : ((tryCatchThe IO.Error x fun _ => EarlyReturnT.return none) >>= fun e =>
      EarlyReturn.runK e pure pure : IO (Option Nat)) s = .ok (some n) t) :
    ∃ v, x s = .ok v t ∧ EarlyReturn.runK v id id = some n := by
  apply Triple.of_ok ok
  unfold EarlyReturnT.return EarlyReturn.runK
  dsimp only [MonadExceptOf.throw, instMonadExceptOfExceptT]
  vcgen
  all_goals subst_vars
  · rename_i e _ r _ hp
    cases e <;> (obtain ⟨rfl, rfl⟩ := EIO.pure_ok hp; exact ⟨_, r, rfl⟩)
  · exfalso
    rename_i hthrow _ h2
    change (pure (Except.error (none : Option Nat)) : IO _) _ = _ at hthrow
    obtain ⟨heq, _⟩ := EIO.pure_ok hthrow
    subst heq
    obtain ⟨hnone, _⟩ := EIO.pure_ok h2
    cases hnone

private theorem estimateChecked_trace {valid accept} {nix dir : System.FilePath} {source target : Nix.Client}
    {drvs : Array String} {s t : World} {bytes : Nat}
    (run : estimateChecked nix source target dir drvs valid accept s = .ok (some bytes) t) :
    ∃ start a expected actual c finish,
      (liftM IO.monoMsNow : IO Nat) s = .ok start a ∧
      Queried nix source target dir drvs (start + 2000) expected actual a c ∧
      (∀ row ∈ actual.toList, ∀ ref ∈ row.2.references, actual.contains ref = true) ∧
      missing actual expected.toList = some bytes ∧ bytes < UInt64.size ∧
      (liftM IO.monoMsNow : IO Nat) c = .ok finish t ∧ finish < start + 2000 ∧ accept expected = true := by
  unfold estimateChecked at run
  obtain ⟨value, ok, out⟩ := caught run
  apply Triple.of_ok ok
  dsimp only [ExceptT.run]
  vcgen
  subst_vars
  rename_i start x₁ hNow1 res _ hMeasure _ _ hp
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok hp
  rcases res with _ | ⟨rows, actual, rawBytes⟩
  · cases out
  cases Option.some.inj out
  obtain ⟨expected, a1, b1, finish, hClos, hAcc, hQry, hClosed, hMiss, hLim, hNow2, hFin⟩ :=
    measureM_some hMeasure
  exact ⟨start, x₁, expected, actual, b1, finish, BaseIO.toEIO_eq_ok.mpr hNow1, ⟨a1, hClos, hQry⟩,
    hClosed, hMiss, hLim, hNow2, hFin, hAcc⟩

end

/-- Recover the exact closure lookup and target query from a returned count.
Both observations share the worker's own two-second budget. -/
public theorem estimateGroup_trace {nix dir : System.FilePath} {source target : Nix.Client}
    {drvs : Array String} {s t : World} {bytes : Nat}
    (run : estimateGroup nix source target dir drvs s = .ok (some bytes) t) :
    ∃ start a expected actual c finish,
      (liftM IO.monoMsNow : IO Nat) s = .ok start a ∧
      Queried nix source target dir drvs (start + 2000) expected actual a c ∧
      (∀ row ∈ actual.toList, ∀ ref ∈ row.2.references, actual.contains ref = true) ∧
      missing actual expected.toList = some bytes ∧ bytes < UInt64.size ∧
      (liftM IO.monoMsNow : IO Nat) c = .ok finish t ∧ finish < start + 2000 := by
  unfold estimateGroup at run
  obtain ⟨start, a, expected, actual, c, finish, first, queried, closed, measured, limit, last,
    bound, _⟩ := estimateChecked_trace run
  exact ⟨start, a, expected, actual, c, finish, first, queried, closed, measured, limit, last, bound⟩

/-- The target table returned by a successful `estimateGroup` is closed under
`tableClosureOp actual`. -/
public theorem estimateGroup_actual_isClosed {nix dir : System.FilePath}
    {source target : Nix.Client} {drvs : Array String} {s t : World} {bytes : Nat}
    (run : estimateGroup nix source target dir drvs s = .ok (some bytes) t) :
    ∃ start a expected actual c finish,
      (liftM IO.monoMsNow : IO Nat) s = .ok start a ∧
      Queried nix source target dir drvs (start + 2000) expected actual a c ∧
      (Closure.tableClosureOp actual).IsClosed {path | path ∈ actual} ∧
      missing actual expected.toList = some bytes ∧ bytes < UInt64.size ∧
      (liftM IO.monoMsNow : IO Nat) c = .ok finish t ∧ finish < start + 2000 := by
  obtain ⟨start, a, expected, actual, c, finish, first, queried, closed, measured, limit, last,
    bound⟩ := estimateGroup_trace run
  refine ⟨start, a, expected, actual, c, finish, first, queried, ?_, measured, limit, last, bound⟩
  intro parent child hparent hstep
  obtain ⟨metadata, hmeta⟩ :=
    Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp hparent)
  have hrow : (parent, metadata) ∈ actual.toList :=
    Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hmeta
  have href : child ∈ metadata.references := by
    simpa [referencesAt, hmeta] using hstep
  exact Std.TreeMap.mem_iff_contains.mpr (closed (parent, metadata) hrow child href)

/-- A successful input estimate used the expected root identity and
measured missing registrations against that very source observation. -/
public theorem estimateArtifact_trace {nix : System.FilePath} {source target : Nix.Client}
    {root : Artifact} {s t : World} {bytes : Nat}
    (run : estimateArtifact nix source target root s = .ok (some bytes) t) :
    ∃ start a expected actual c finish,
      (liftM IO.monoMsNow : IO Nat) s = .ok start a ∧
      Queried nix source target "/nix/store" #[root.path] (start + 2000) expected actual a c ∧
      resolve expected root.path = some root ∧
      missing actual expected.toList = some bytes ∧
      (liftM IO.monoMsNow : IO Nat) c = .ok finish t ∧ finish < start + 2000 := by
  unfold estimateArtifact at run
  obtain ⟨start, a, expected, actual, c, finish, first, queried, _, measured, _, last,
    bound, matched⟩ := estimateChecked_trace run
  exact ⟨start, a, expected, actual, c, finish, first, queried, of_decide_eq_true matched,
    measured, last, bound⟩

end Hydra.Store.DerivationFootprint
