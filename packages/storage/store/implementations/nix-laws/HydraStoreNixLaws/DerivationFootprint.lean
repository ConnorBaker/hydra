module

public import HydraStore.DerivationFootprint
public import HydraStoreNixLaws.Closure
import all HydraStore.DerivationFootprint
import HydraFoundationProof.WP
import Std.Data.TreeMap.Lemmas

/-! Relate a worker's grouped estimate to the two metadata tables it compared.
No observation here reads the contents or proves a stable store snapshot. -/

namespace Hydra.Store.DerivationFootprint

open PublicationEvidence
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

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

private abbrev Trial := EarlyReturnT (Option Nat) IO

section
set_option experimental.vcgen true

private theorem eioBindOk {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {s t : Token} (ok : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok ok
  vcgen
  subst_vars
  rename_i a u hx _ _ hf
  exact ⟨a, u, hx, hf⟩

private theorem eioPureEq {ε α : Type} {a b : α} {s t : Token}
    (ok : (pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t :=
  Triple.of_ok ok (Triple.pure a fun _ hu ha ht => ⟨ha, hu.symm.trans ht⟩)

private theorem caught {x : Trial (Option Nat)} {s t : Token} {n : Nat}
    (ok : ((tryCatchThe IO.Error x fun _ => EarlyReturnT.return none) >>= fun e =>
      EarlyReturn.runK e pure pure : IO (Option Nat)) s = .ok (some n) t) :
    ∃ v, x s = .ok v t ∧ EarlyReturn.runK v id id = some n := by
  apply Triple.of_ok ok
  unfold EarlyReturnT.return EarlyReturn.runK
  dsimp only [MonadExceptOf.throw, instMonadExceptOfExceptT]
  vcgen
  all_goals subst_vars
  · rename_i e _ r _ hp
    cases e <;> (obtain ⟨rfl, rfl⟩ := eioPureEq hp; exact ⟨_, r, rfl⟩)
  · exfalso
    rename_i hthrow _ h2
    change (pure (Except.error (none : Option Nat)) : IO _) _ = _ at hthrow
    obtain ⟨heq, _⟩ := eioPureEq hthrow
    subst heq
    obtain ⟨hnone, _⟩ := eioPureEq h2
    cases hnone

end

/-- Source closure traversal followed by the target query on those addresses
with missing registrations permitted only at the target. -/
public def Queried (nix : System.FilePath) (source target : Nix.Client)
    (dir : System.FilePath) (drvs : Array String) (deadline : Nat)
    (expected actual : Table) (a c : Token) : Prop :=
  ∃ b, closure nix source dir drvs deadline a = .ok expected b ∧
    query nix target dir (expected.toList.map Prod.fst).toArray true deadline b = .ok actual c

section
set_option experimental.vcgen true

private theorem estimateChecked_trace {valid accept} {nix dir : System.FilePath} {source target : Nix.Client}
    {drvs : Array String} {s t : Token} {bytes : Nat}
    (run : estimateChecked nix source target dir drvs valid accept s = .ok (some bytes) t) :
    ∃ start a expected actual c finish,
      (liftM IO.monoMsNow : IO Nat) s = .ok start a ∧
      Queried nix source target dir drvs (start + 2000) expected actual a c ∧
      (∀ row ∈ actual.toList, ∀ ref ∈ row.2.references, actual.contains ref = true) ∧
      missing actual expected.toList = some bytes ∧ bytes < UInt64.size ∧
      (liftM IO.monoMsNow : IO Nat) c = .ok finish t ∧ finish < start + 2000 ∧ accept expected = true := by
  unfold estimateChecked at run
  obtain ⟨value, ok, out⟩ := caught run
  simp only [measureM, OptionT.run_bind, OptionT.run_lift,
    guard, failure, Alternative.failure, OptionT.fail, liftM, monadLift, MonadLift.monadLift,
    read, readThe, MonadReaderOf.read, ReaderT.read, ExceptT.run] at ok
  have oLift : ∀ {α : Type} (x : ReaderT EstimateEnv IO α),
      (OptionT.lift x : OptionT (ReaderT EstimateEnv IO) α) = OptionT.mk (some <$> x) :=
    fun _ => rfl
  have oPure : ∀ {α : Type} (a : α),
      (pure a : OptionT (ReaderT EstimateEnv IO) α) = OptionT.mk (pure (some a)) :=
    fun _ => rfl
  have rBind : ∀ {α β : Type} (x : ReaderT EstimateEnv IO α) (f : α → ReaderT EstimateEnv IO β) (r : EstimateEnv),
      (x >>= f) r = x r >>= fun a => f a r := fun _ _ _ => rfl
  have rPure : ∀ {α : Type} (a : α) (r : EstimateEnv), (pure a : ReaderT EstimateEnv IO α) r = pure a :=
    fun _ _ => rfl
  have rIte : ∀ {α : Type} (c : Prop) [Decidable c] (a b : ReaderT EstimateEnv IO α) (r : EstimateEnv),
      (if c then a else b) r = if c then a r else b r := by
    intro α c _ a b r
    split <;> rfl
  have rElim : ∀ {α β : Type} (o : Option α) (a : ReaderT EstimateEnv IO β)
      (b : α → ReaderT EstimateEnv IO β) (r : EstimateEnv),
      o.elim a b r = o.elim (a r) (fun x => b x r) := fun o _ _ _ => by cases o <;> rfl
  simp only [Option.elimM, oLift, oPure, OptionT.mk, OptionT.run, ReaderT.run,
    map_eq_pure_bind] at ok
  simp only [Option.elim_some, rBind, rPure, rIte, rElim, pure_bind, bind_assoc] at ok
  apply Triple.of_ok ok
  vcgen
  · subst_vars
    rename_i start x₁ hNow1 x _ hMeasure _ _ hp
    obtain ⟨rfl, rfl⟩ := eioPureEq hp
    rcases x with _ | ⟨rows, actual₀, bytes₀⟩
    · cases out
    have hBytes : bytes₀ = bytes := Option.some.inj out
    subst hBytes
    simp only [Option.elim_some] at hMeasure
    obtain ⟨expected, u1, hClos, hRest1⟩ := eioBindOk hMeasure
    by_cases hAcc : accept expected = true
    · simp only [hAcc, ↓reduceIte, Option.elim_some, pure_bind] at hRest1
      obtain ⟨actual, u2, hQry, hRest2⟩ := eioBindOk hRest1
      by_cases hClosed :
          (actual.toList.all fun row => row.2.references.all fun ref => actual.contains ref) = true
      · simp only [hClosed, ↓reduceIte, Option.elim_some, pure_bind] at hRest2
        cases hMiss : missing actual expected.toList with
        | none =>
          simp only [hMiss, rPure] at hRest2
          obtain ⟨hNo, _⟩ := eioPureEq hRest2
          cases hNo
        | some b =>
          simp only [hMiss] at hRest2
          obtain ⟨rawFin, u3, hNow2, hRest3⟩ := eioBindOk hRest2
          obtain ⟨finish, u2', hNow2', hSome⟩ := eioBindOk hNow2
          obtain ⟨rfl, rfl⟩ := eioPureEq hSome
          have hStep : ∀ (x : OptionT (ReaderT EstimateEnv IO) PUnit)
              (f : PUnit → OptionT (ReaderT EstimateEnv IO) (List (String × Metadata) × Table × Nat))
              (r : EstimateEnv) (u : Token)
              {res : EST.Out IO.Error IO.RealWorld (Option (List (String × Metadata) × Table × Nat))},
              (x >>= f) r u = res →
              (OptionT.run x r >>= fun o => o.elim (pure none) (fun a => OptionT.run (f a) r)) u = res := by
            intro x f r u res h
            change (OptionT.run (x >>= f) r) u = res at h
            rw [OptionT.run_bind, Option.elimM, rBind] at h
            simpa [OptionT.run, rElim, rPure] using h
          replace hRest3 := hStep _ _ _ _ hRest3
          by_cases hLim : (decide (b < UInt64.size) && decide (finish < start + 2000)) = true
          · simp only [hLim, ↓reduceIte, OptionT.run, rPure, pure_bind, Option.elim_some] at hRest3
            obtain ⟨hEq, rfl⟩ := eioPureEq hRest3
            cases hEq
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hLim
            exact ⟨start, x₁, expected, actual₀, u2, finish, hNow1, ⟨u1, hClos, hQry⟩,
              fun row hRow ref hRef => by
                simp only [List.all_eq_true, Array.all_eq_true] at hClosed
                obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hRef
                exact hClosed row hRow i hi,
              hMiss, hLim.1, hNow2', hLim.2, hAcc⟩
          · simp only [hLim, Bool.false_eq_true, ↓reduceIte, OptionT.run, rPure, pure_bind,
              Option.elim_none] at hRest3
            obtain ⟨hNo, _⟩ := eioPureEq hRest3
            cases hNo
      · simp only [hClosed, Bool.false_eq_true, ↓reduceIte, Option.elim_none,
          pure_bind] at hRest2
        obtain ⟨hNo, _⟩ := eioPureEq hRest2
        cases hNo
    · simp only [hAcc, Bool.false_eq_true, ↓reduceIte, Option.elim_none,
        pure_bind] at hRest1
      obtain ⟨hNo, _⟩ := eioPureEq hRest1
      cases hNo
  · subst_vars
    have ⟨_, _, hBad⟩ :
        ∃ s₁ s₂, (pure none : IO (Option (List (String × Metadata) × Table × Nat))) s₁ = .ok x s₂ := by
      simp only [Option.elim_none, rPure] at *
      exact ⟨_, _, by assumption⟩
    obtain ⟨rfl, _⟩ := eioPureEq hBad
    rename_i hp
    obtain ⟨rfl, _⟩ := eioPureEq hp
    cases out

end

/-- Recover the exact closure lookup and target query from a returned count.
Both observations share the worker's own two-second budget. -/
public theorem estimateGroup_trace {nix dir : System.FilePath} {source target : Nix.Client}
    {drvs : Array String} {s t : Token} {bytes : Nat}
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
    {source target : Nix.Client} {drvs : Array String} {s t : Token} {bytes : Nat}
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
    {root : Artifact} {s t : Token} {bytes : Nat}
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
