module

public import HydraNix.Nix.Path
public import HydraStore.ArtifactTransfer
public import HydraStoreLaws.PublicationEvidence.Capture
import all HydraStore.ArtifactTransfer
import all HydraNix.Nix
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! Relate the receipt for an independently identified artifact to the
two Nix observations and the copy request between them. -/

namespace Hydra.Store.VerifiedTransfer

open PublicationEvidence

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {nix : System.FilePath} {origin destination : Nix.Client}
    {originScope destinationScope : Scope} {root : Artifact}
    {receipt : ArtifactReceipt root} {s t : Token}

/-- Both captures returned the observations in the receipt. The receiver
checked the table from the same origin capture that preceded the copy. -/
public theorem copyArtifact_trace
    (ok : copyArtifact nix origin originScope destination destinationScope root s = .ok receipt t) :
    originScope.storeDir = destinationScope.storeDir ∧
    ∃ a b, capture nix origin originScope #[root] none s = .ok receipt.origin a ∧
      origin.copyTo nix destination root.path a = .ok () b ∧
      capture nix destination destinationScope #[root] (some receipt.origin.table) b =
        .ok receipt.destination t := by
  unfold copyArtifact at ok
  split at ok
  case isFalse => cases ok
  rename_i same
  obtain ⟨_, a, first, rest⟩ := EST.bind_ok.mp ok
  unfold transferCaptured at rest
  obtain ⟨_, b, copy, rest⟩ := EST.bind_ok.mp rest
  obtain ⟨_, _, last, done⟩ := EST.bind_ok.mp rest
  split at done <;> cases done
  exact ⟨eq_of_beq same, a, b, first, copy, last⟩

/-- The receipt records caller-supplied scopes and the store selectors used
by the clients. A successful copy command need not move any bytes. -/
public theorem copyArtifact_checks
    (ok : copyArtifact nix origin originScope destination destinationScope root s = .ok receipt t) :
    receipt.origin.scope = originScope ∧ receipt.origin.selector = origin.store ∧
    receipt.destination.scope = destinationScope ∧ receipt.destination.selector = destination.store ∧
    receipt.destination.table.toList = receipt.origin.table.toList ∧
    ∃ a b result, capture nix origin originScope #[root] none s = .ok receipt.origin a ∧
      IO.Process.output {
        cmd := nix.toString
        args := #["--extra-experimental-features", "nix-command", "copy", "--from", origin.store,
          "--to", destination.store, "--", root.path]
      } none a = .ok result b ∧ result.exitCode = 0 ∧
      capture nix destination destinationScope #[root] (some receipt.origin.table) b =
        .ok receipt.destination t := by
  obtain ⟨_, a, b, first, copy, last⟩ := copyArtifact_trace ok
  obtain ⟨source, fromStore, _⟩ := capture_result first
  obtain ⟨target, toStore, _, same, _⟩ := capture_calls last
  unfold Nix.Client.copyTo Nix.Client.copy at copy
  obtain ⟨result, _, run, done⟩ := EST.bind_ok.mp copy
  split at done
  · cases done
  · rename_i success
    cases done
    exact ⟨source, fromStore, target, toStore, same _ rfl, a, b, result, first, run,
      by simpa using success, last⟩

/-- Even if the recipient already has the closure, a failed copy ends the
operation with the same error and state. This gives no rollback guarantee. -/
public theorem copyArtifact_copy_error {captured : PublicationEvidence.Receipt} {a : Token}
    {error : IO.Error} (same : originScope.storeDir = destinationScope.storeDir)
    (first : capture nix origin originScope #[root] none s = .ok captured a)
    (failed : origin.copyTo nix destination root.path a = .error error t) :
    copyArtifact nix origin originScope destination destinationScope root s = .error error t := by
  unfold copyArtifact
  split
  · refine EST.bind_error.mpr (.inr ⟨captured, a, first, ?_⟩)
    unfold transferCaptured
    exact EST.bind_error.mpr (.inl failed)
  · simp_all

end Hydra.Store.VerifiedTransfer

namespace Hydra.Store.Nix

open Availability

local notation "World" => ST.Internal.Void IO.RealWorld

/-- The exact successful stock Nix invocation and the nonempty lines that
the adapter returns. A query failure cannot supply even an empty answer. -/
public def Query (client : Client) (operation path : String)
    (paths : Array String) (s t : World) : Prop :=
  ∃ result, IO.Process.output {
    cmd := client.executable.toString
    args := #["--store", client.store, "--query", operation, "--", path]
  } none s = .ok result t ∧ result.exitCode = 0 ∧
    paths = ((result.stdout.splitOn "\n").filter (fun line => !line.isEmpty)).toArray

variable {client : Client} {path : String} {paths : Array String} {s t : World}

private theorem query_iff (operation : String) :
    client.query operation path s = .ok paths t ↔ Query client operation path paths s t := by
  unfold Client.query
  constructor
  · intro success
    obtain ⟨result, _, run, returned⟩ := EST.bind_ok.mp success
    split at returned
    · cases returned
    · rename_i ok
      cases returned
      exact ⟨result, run, by simpa using ok, rfl⟩
  · rintro ⟨result, run, exitCode, rfl⟩
    refine EST.bind_ok.mpr ⟨result, _, run, ?_⟩
    rw [exitCode]
    rfl

public theorem references_iff :
    client.references path s = .ok paths t ↔ Query client "--references" path paths s t :=
  query_iff _

public theorem requisites_iff :
    client.requisites path s = .ok paths t ↔ Query client "--requisites" path paths s t :=
  query_iff _

/-- Comparing all recursive answers tests mutual reachability of the
direct edges. It cannot distinguish an extra edge to a dependency already
reachable through another object. -/
public theorem closures_eq_iff {α : Type*} (left right : α → α → Prop) :
    (∀ roots, referenceClosure left roots = referenceClosure right roots) ↔
      left ≤ Relation.ReflTransGen right ∧ right ≤ Relation.ReflTransGen left := by
  have forward {r p : α → α → Prop} (h : ∀ roots, referenceClosure r roots = referenceClosure p roots) :
      r ≤ Relation.ReflTransGen p := by
    intro x y step
    have reaches : y ∈ referenceClosure r {x} :=
      (mem_referenceClosure ..).mpr ⟨x, rfl, .single step⟩
    rw [h] at reaches
    obtain ⟨z, same, path⟩ := (mem_referenceClosure ..).mp reaches
    exact (Set.mem_singleton_iff.mp same) ▸ path
  have back {r p : α → α → Prop} (h : r ≤ Relation.ReflTransGen p) (roots : Set α) :
      referenceClosure r roots ⊆ referenceClosure p roots := by
    intro y reaches
    obtain ⟨x, root, path⟩ := (mem_referenceClosure ..).mp reaches
    exact (mem_referenceClosure ..).mpr
      ⟨x, root, Relation.ReflTransGen.lift' (p := p) id h x y path⟩
  exact ⟨fun h => ⟨forward h, forward (fun roots => (h roots).symm)⟩,
    fun h roots => Set.Subset.antisymm (back h.1 roots) (back h.2 roots)⟩

/-- An assembled graph need only agree with the store on the objects it
reaches. Complete outgoing rows there exclude every omitted dependency. -/
public theorem closure_of_rows {α : Type*} {rows edge : α → α → Prop} {roots : Set α}
    (checked : ∀ x ∈ referenceClosure rows roots, ∀ y, rows x y ↔ edge x y) :
    referenceClosure rows roots = referenceClosure edge roots := by
  apply Set.Subset.antisymm
  · intro y member
    obtain ⟨x, included, path⟩ := (mem_referenceClosure ..).mp member
    apply (mem_referenceClosure ..).mpr
    refine ⟨x, included, ?_⟩
    clear member
    induction path with
    | refl => exact .refl
    | @tail parent child prior step ih =>
      exact ih.tail ((checked parent ((mem_referenceClosure ..).mpr ⟨x, included, prior⟩) child).mp step)
  · apply (usable_iff ..).mp
    apply (usable_iff_exists_closed_subset ..).mpr
    refine ⟨_, ?_, Set.Subset.rfl, ?_⟩
    · exact fun x hx => (mem_referenceClosure ..).mpr ⟨x, hx, .refl⟩
    · intro x y hx step
      obtain ⟨root, member, path⟩ := (mem_referenceClosure ..).mp hx
      exact (mem_referenceClosure ..).mpr ⟨root, member, path.tail ((checked x hx y).mpr step)⟩

/-- The direct answers on a single store view. Restrict calls to the
lexical store roots accepted by the path parser. The deployment identifies
the canonical directory and the actual objects in that store. -/
public structure DirectObservation (client : Client) (dir : System.FilePath)
    (edge : String → String → Prop) (within : World → World → Prop) : Prop where
  /-- A successful direct query returns all and only immediate references. -/
  direct : ∀ {root rows a b}, (pathName? dir root).isSome → within a b →
    Query client "--references" root rows a b → ∀ next, next ∈ rows ↔ edge root next

variable {dir : System.FilePath} {edge : String → String → Prop} {within : World → World → Prop}

/-- The selected closure follows from direct calls alone. Every reachable
object, including each leaf, needs an actual successful query. No recursive
query, graph order or assumption about unrelated objects is required. -/
public theorem DirectObservation.assemble (view : DirectObservation client dir edge within)
    (roots : Set String) (rows : String → Array String)
    (checked : ∀ x ∈ referenceClosure (fun x y => y ∈ rows x) roots,
      (pathName? dir x).isSome ∧ ∃ a b, within a b ∧ client.references x a = .ok (rows x) b) :
    referenceClosure (fun x y => y ∈ rows x) roots = referenceClosure edge roots := by
  apply closure_of_rows
  intro x hx
  obtain ⟨valid, _, _, during, answer⟩ := checked x hx
  exact view.direct valid during (references_iff.mp answer)

/-- Operational premises for one fixed store view. Every discovered path is
expanded. Every non-root discovery has a predecessor at a smaller rank.
The ranks constrain discovery, not reference edges, which may form cycles. -/
public structure Observation (client : Client) (dir : System.FilePath) (edge : String → String → Prop)
    (within : World → World → Prop) : Prop extends DirectObservation client dir edge within where
  /-- A recursive query returns a closed set whose members are grounded at the root. -/
  recursive : ∀ {root rows a b}, (pathName? dir root).isSome → within a b → Query client "--requisites" root rows a b →
    root ∈ rows ∧ (∀ x ∈ rows, ∀ y, edge x y → y ∈ rows) ∧
      ∃ rank : String → Nat, ∀ y ∈ rows, y ≠ root →
        ∃ x ∈ rows, edge x y ∧ rank x < rank y

/-- A single direct query supplies precisely the outgoing reference set. -/
public theorem Observation.references (view : Observation client dir edge within)
    (valid : (pathName? dir path).isSome) (here : within s t)
    (read : client.references path s = .ok paths t) :
    {x | x ∈ paths} = {x | edge path x} :=
  Set.ext (view.direct valid here (references_iff.mp read))

/-- The recursive query includes the root, misses no reachable path and
contains no disconnected components, even when there are reference cycles. -/
public theorem Observation.requisites (view : Observation client dir edge within)
    (valid : (pathName? dir path).isSome) (here : within s t)
    (read : client.requisites path s = .ok paths t) :
    {x | x ∈ paths} = referenceClosure edge {path} := by
  obtain ⟨root, closed, rank, prior⟩ := view.recursive valid here (requisites_iff.mp read)
  apply Set.Subset.antisymm
  · intro y hy
    change y ∈ paths at hy
    suffices reaches : Relation.ReflTransGen edge path y from
      (mem_referenceClosure ..).mpr ⟨path, rfl, reaches⟩
    induction y using WellFounded.induction (measure rank).wf with
    | h y ih =>
      by_cases first : y = path
      · subst y
        exact .refl
      obtain ⟨x, hx, step, smaller⟩ := prior y hy first
      exact (ih x smaller hx).tail step
  · apply (usable_iff ..).mp
    exact (usable_iff_exists_closed_subset edge {x | x ∈ paths} {path}).mpr
      ⟨_, Set.singleton_subset_iff.mpr root, Set.Subset.rfl, fun x y hx => closed x hx y⟩

/-- Every dependency of a reported path must also occur in a successful
recursive answer in the same view. -/
public theorem Observation.no_omission (view : Observation client dir edge within)
    (valid : (pathName? dir path).isSome) (here : within s t) (read : client.requisites path s = .ok paths t)
    {x y : String} (reported : x ∈ paths) (step : edge x y) : y ∈ paths :=
  (view.recursive valid here (requisites_iff.mp read)).2.1 x reported y step

/-- Direct queries need only cover paths actually returned by the recursive
query. Arbitrary answers outside that set cannot enlarge the closure. -/
public theorem Observation.compare (view : Observation client dir edge within)
    (valid : (pathName? dir path).isSome) (here : within s t) (read : client.requisites path s = .ok paths t)
    (rows : String → Array String)
    (checked : ∀ x ∈ paths, (pathName? dir x).isSome ∧
      ∃ a b, within a b ∧ client.references x a = .ok (rows x) b) :
    {x | x ∈ paths} = referenceClosure (fun x y => y ∈ rows x) {path} := by
  have equal := view.requisites valid here read
  rw [equal]
  apply closure_of_rows
  intro x hx y
  rw [← equal] at hx
  obtain ⟨named, _, _, during, answer⟩ := checked x hx
  exact (view.direct named during (references_iff.mp answer) y).symm

/-- Merely asking that every extra row has an incoming edge permits an
unreachable self-cycle, even in a finite closed answer. -/
public theorem disconnected_requisites :
    ∃ (edge : Bool → Bool → Prop) (rows : Set Bool),
      false ∈ rows ∧ (∀ x ∈ rows, ∀ y, edge x y → y ∈ rows) ∧
      (∀ y ∈ rows, y ≠ false → ∃ x ∈ rows, edge x y) ∧
      rows ≠ referenceClosure edge {false} := by
  refine ⟨Eq, Set.univ, trivial, fun _ _ _ _ => trivial, fun y hy _ => ⟨y, hy, rfl⟩, ?_⟩
  intro equal
  have subset : usable Eq {false} {false} :=
    (usable_iff_exists_closed_subset ..).mpr
      ⟨{false}, Set.Subset.rfl, Set.Subset.rfl, fun _ _ h e => e ▸ h⟩
  have : true ∈ ({false} : Set Bool) := (usable_iff ..).mp subset (equal ▸ Set.mem_univ true)
  simp at this

end Hydra.Store.Nix
