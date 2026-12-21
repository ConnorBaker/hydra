module

public import HydraStore.DerivationFootprint
public import HydraStoreNixLaws.Retention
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

section
open Lean.Order

@[spec]
private theorem spec_guard_OptionT {ρ ε : Type} {p : Prop} [Decidable p]
    (post : Unit → ρ → World → Prop) (eposts : (Unit → ρ → World → Prop) × (ε → World → Prop)) :
    Triple (guard p : OptionT (ReaderT ρ (EIO ε)) Unit)
      (fun r s => (p → post () r s) ∧ (¬p → eposts.1 () r s)) post eposts := by
  refine Triple.intro fun r s ⟨hp, hnp⟩ => ?_
  by_cases h : p <;> simp only [guard, h, ↓reduceIte, WP.wp, WP.trans, PredTrans.pushOptionT,
    PredTrans.apply_mk, pure, OptionT.pure, failure, OptionT.fail, OptionT.mk, OptionT.run]
  · rw [show (ReaderT.pure (some ()) : ReaderT ρ (EIO ε) (Option Unit)).run r s = .ok (some ()) s
      from EIO.pure_eq _ _]
    exact hp h
  · rw [show (ReaderT.pure none : ReaderT ρ (EIO ε) (Option Unit)).run r s = .ok none s
      from EIO.pure_eq _ _]
    exact hnp h

@[spec]
private theorem spec_failure_OptionT {m : Type → Type} {Pred EPosts : Type} [Monad m]
    [Assertion Pred] [Assertion EPosts] [WPMonad m Pred EPosts] {α : Type}
    (post : α → Pred) (eposts : (Unit → Pred) × EPosts) :
    Triple (failure : OptionT m α) (eposts.1 ()) post eposts := by
  refine Triple.intro ?_
  simp only [failure, OptionT.fail, OptionT.mk, WP.wp, WP.trans, PredTrans.pushOptionT,
    PredTrans.apply_mk, OptionT.run]
  exact WPMonad.pure_le_wp_pure none (pushOption post eposts.1) eposts.2

@[spec]
private theorem spec_monadLift_OptReader {ρ α : Type} (x : IO α)
    (post : α → ρ → World → Prop) (eposts : (Unit → ρ → World → Prop) × (IO.Error → World → Prop)) :
    Triple (MonadLiftT.monadLift x : OptionT (ReaderT ρ IO) α)
      (fun r s => wp x (fun a s' => post a r s') eposts.2 s) post eposts := by
  refine Triple.intro fun r s h => ?_
  simp only [WP.wp, WP.trans, PredTrans.pushOptionT, PredTrans.apply_mk] at h ⊢
  rw [Hydra.WP.OptionT.readerT_monadLift_io_run, EIO.bind_eq]
  cases hxs : x s <;> rw [hxs] at h
  · dsimp only; rw [EIO.pure_eq]; exact h
  · exact h

private theorem Triple.of_OptReader_some {ρ ε α : Type} {x : OptionT (ReaderT ρ (EIO ε)) α}
    {r : ρ} {a : α} {s t : World} {P : Prop}
    (h : (x.run.run r) s = .ok (some a) t)
    (ht : Triple x (fun u v => u = r ∧ v = s)
      (fun res _ v => res = a → v = t → P) (fun _ _ _ => True, fun _ _ => True)) :
    P := by
  have hwp := ht.le_wp r s ⟨rfl, rfl⟩
  simp only [WP.wp, WP.trans, PredTrans.pushOptionT, PredTrans.apply_mk] at hwp
  rw [h] at hwp; exact hwp rfl rfl

set_option experimental.vcgen true

private theorem measureM_some {valid accept} {nix dir : System.FilePath} {source target : Nix.Client}
    {drvs : Array String} {deadline : Nat} {s t : World}
    {rows₀ : List (String × Metadata)} {actual₀ : Table} {bytes₀ : Nat}
    (h : ((measureM drvs valid accept deadline).run.run ⟨nix, source, target, dir⟩) s =
      .ok (some (rows₀, actual₀, bytes₀)) t) :
    ∃ expected a b finish,
      closure nix source dir drvs deadline s = .ok expected a ∧ accept expected = true ∧
      query nix target dir (expected.toList.map Prod.fst).toArray true deadline a = .ok actual₀ b ∧
      (∀ row ∈ actual₀.toList, ∀ ref ∈ row.2.references, actual₀.contains ref = true) ∧
      missing actual₀ expected.toList = some bytes₀ ∧ bytes₀ < UInt64.size ∧
      (liftM IO.monoMsNow : IO Nat) b = .ok finish t ∧ finish < deadline := by
  apply Triple.of_OptReader_some h
  unfold measureM
  vcgen
  subst_vars
  rename_i _ _ _ a hClos hAcc b hQry hClosed bytes' hMiss finish t' hNow hLim hEq;
  simp only [Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Array.all_eq_true_iff_forall_mem] at *
  obtain ⟨_, rfl, rfl⟩ := hEq
  exact ⟨expected, a, b, finish, hClos, hAcc, hQry, hClosed, hMiss, hLim.1,
    BaseIO.toEIO_eq_ok.mpr hNow, hLim.2⟩

end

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
    have hthrow' : (pure (Except.error (none : Option Nat)) : IO _) _ = _ := hthrow
    obtain ⟨heq, _⟩ := EIO.pure_ok hthrow'
    subst heq; cases (EIO.pure_ok h2).1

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
