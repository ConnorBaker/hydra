module

public import HydraStore.DerivationFootprint
import all HydraStore.DerivationFootprint
import HydraFoundation.EST
import Std.Data.TreeMap.Lemmas
import all Init.System.IO
import all Init.System.ST

/-! Relate a worker's grouped estimate to the two metadata tables it compared.
No observation here reads the contents or proves a stable store snapshot. -/

namespace Hydra.Store.DerivationFootprint

open PublicationEvidence

local notation "Token" => ST.Internal.Void IO.RealWorld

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

private theorem caught {x : Trial (Option Nat)} {s t : Token} {n : Nat}
    (ok : ((tryCatchThe IO.Error x fun _ => EarlyReturnT.return none) >>= fun e =>
      EarlyReturn.runK e pure pure : IO (Option Nat)) s = .ok (some n) t) :
    ∃ v, x s = .ok v t ∧ EarlyReturn.runK v id id = some n := by
  obtain ⟨r, u, h, out⟩ := Hydra.EST.bind_ok.mp ok
  change EST.tryCatch x (fun _ => pure (.error none)) s = _ at h
  unfold EST.tryCatch at h
  cases e : x s with
  | error => rw [e] at h; cases h; cases out
  | ok v =>
    rw [e] at h
    cases h
    cases r <;> cases out <;> exact ⟨_, rfl, rfl⟩

/-- Source closure traversal followed by the target query on those addresses
with missing registrations permitted only at the target. -/
public def Queried (nix : System.FilePath) (source target : Nix.Client)
    (dir : System.FilePath) (drvs : Array String) (deadline : Nat)
    (expected actual : Table) (a c : Token) : Prop :=
  ∃ b, closure nix source dir drvs deadline a = .ok expected b ∧
    query nix target dir (expected.toList.map Prod.fst).toArray true deadline b = .ok actual c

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
  obtain ⟨start, a, first, rest⟩ := EST.bind_ok.mp ok
  split at rest
  case isFalse => cases rest; cases out
  obtain ⟨expected, b, src, rest⟩ := EST.bind_ok.mp rest
  split at rest
  case isFalse => cases rest; cases out
  rename_i accepted
  obtain ⟨actual, c, dst, rest⟩ := EST.bind_ok.mp rest
  split at rest
  case isFalse => cases rest; cases out
  rename_i closed
  cases measured : missing actual expected.toList with
  | none => rw [measured] at rest; cases rest; cases out
  | some n =>
    rw [measured] at rest
    obtain ⟨finish, z, last, ret⟩ := EST.bind_ok.mp rest
    split at ret
    · rename_i limits
      cases ret
      cases out
      simp only [Bool.and_eq_true, decide_eq_true_eq] at limits
      exact ⟨start, a, expected, actual, c, finish, first, ⟨b, src, dst⟩,
        by
          intro row hr ref hf
          obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hf
          exact Array.all_eq_true.mp (List.all_eq_true.mp closed row hr) i hi, measured,
        limits.1, last, limits.2, accepted⟩
    · cases ret; cases out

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
