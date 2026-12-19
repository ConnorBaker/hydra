module

public import HydraNixApi.Nix.Path
public import HydraStore.ArtifactTransfer
public import HydraStoreLaws.Availability
public import HydraStoreNixLaws.Closure
public import HydraStoreNixLaws.PublicationEvidence.Capture
import all HydraStore.ArtifactTransfer
import all HydraNix.Nix
import HydraFoundationProof.WP

/-! Relate the receipt for an independently identified artifact to the
two Nix observations and the copy request between them. -/

namespace Hydra.Store.VerifiedTransfer

open PublicationEvidence
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {nix : System.FilePath} {origin destination : Nix.Client}
    {originScope destinationScope : Scope} {root : Artifact}
    {expected : Option String} {receipt : ArtifactReceipt root} {s t : Token}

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

private theorem eioPureSelf {ε α : Type} (a : α) (s : Token) :
    (pure a : EIO ε α) s = .ok a s :=
  Triple.ok_of (Triple.pure a fun _ hu => ⟨rfl, hu⟩)

private theorem eioThrowAbsurd {ε α : Type} {e : ε} {a : α} {s t : Token} {P : Prop}
    (ok : (throw e : EIO ε α) s = .ok a t) : P := by
  apply Triple.of_ok ok
  vcgen

private theorem eioThrowSelf {ε α : Type} (e : ε) (s : Token) :
    (throw e : EIO ε α) s = .error e s := by
  apply Triple.error_of
  vcgen

end

/-- Every address has the same metadata in both observations. -/
public theorem ArtifactReceipt.metadata_eq {root : Artifact} (receipt : ArtifactReceipt root)
    (address : String) :
    receipt.origin.table[address]? = receipt.destination.table[address]? :=
  sameMetadata_lookup receipt.exactMetadata

/-- A coherent interpretation of the receiving observation makes the exact
artifact usable there. Later use requires a separate lifetime guarantee. -/
public theorem ArtifactReceipt.usable {root : Artifact} (receipt : ArtifactReceipt root)
    {declared : Artifact → Set String} {resolution : String → Option Artifact}
    {accepted : Set Artifact} (coherent : Coherent receipt.destination.table declared resolution accepted) :
    AddressedClosure.usable declared resolution accepted {root} := by
  have sameRoots : {artifact | artifact ∈ receipt.destination.roots} = ({root} : Set Artifact) := by
    apply Set.ext
    intro artifact
    change artifact ∈ receipt.destination.roots ↔ artifact ∈ ({root} : Set Artifact)
    simp only [receipt.destinationRoots, Array.mem_singleton, Set.mem_singleton_iff]
  exact sameRoots ▸ receipt.destination.usable coherent

section
set_option experimental.vcgen true

/-- Both captures returned the observations in the receipt. The receiver
checked the table from the same origin capture that preceded the copy. -/
public theorem copyArtifact_trace
    (ok : copyArtifact nix origin originScope destination destinationScope root expected s = .ok receipt t) :
    originScope.storeDir = destinationScope.storeDir ∧
    expected.all (· == closureSha256 receipt.origin.table) = true ∧
    ∃ a b, capture nix origin originScope #[root] none s = .ok receipt.origin a ∧
      origin.copyTo nix destination root.path a = .ok () b ∧
      capture nix destination destinationScope #[root] (some receipt.origin.table) b =
        .ok receipt.destination t := by
  apply Triple.of_ok ok
  unfold copyArtifact transferCaptured
  vcgen
  all_goals subst_vars
  all_goals grind

/-- The receipt records caller-supplied scopes and the store selectors used
by the clients. A successful copy command need not move any bytes. -/
public theorem copyArtifact_checks
    (ok : copyArtifact nix origin originScope destination destinationScope root expected s = .ok receipt t) :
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
  obtain ⟨_, _, a, b, first, copy, last⟩ := copyArtifact_trace ok
  obtain ⟨source, fromStore, _⟩ := capture_result first
  obtain ⟨target, toStore, _, same, _⟩ := capture_calls last
  apply Triple.of_ok copy
  unfold Nix.Client.copyTo Nix.Client.copy
  vcgen
  all_goals grind

end

/-- A different dependency can leave the root unchanged. A digest mismatch
returns immediately in the source capture's final state, before copying. -/
public theorem copyArtifact_changed_closure {captured : PublicationEvidence.Receipt}
    {digest : String} (same : originScope.storeDir = destinationScope.storeDir)
    (first : capture nix origin originScope #[root] none s = .ok captured t)
    (changed : digest ≠ closureSha256 captured.table) :
    copyArtifact nix origin originScope destination destinationScope root (some digest) s =
      .error (IO.userError "source closure differs from the worker receipt") t := by
  unfold copyArtifact
  rw [ite_eq_left (beq_iff_eq.mpr same)]
  dsimp only
  rw [EIO.bind_of_ok _ first]
  simp only [Option.all_some, beq_iff_eq, changed, ↓reduceIte]
  exact EIO.bind_of_error _ (eioThrowSelf _ t)

/-- Even if the recipient already has the closure, a failed copy ends the
operation with the same error and state. This gives no rollback guarantee. -/
public theorem copyArtifact_copy_error {captured : PublicationEvidence.Receipt} {a : Token}
    {error : IO.Error} (same : originScope.storeDir = destinationScope.storeDir)
    (first : capture nix origin originScope #[root] none s = .ok captured a)
    (matched : expected.all (· == closureSha256 captured.table) = true)
    (failed : origin.copyTo nix destination root.path a = .error error t) :
    copyArtifact nix origin originScope destination destinationScope root expected s = .error error t := by
  unfold copyArtifact
  rw [ite_eq_left (beq_iff_eq.mpr same)]
  dsimp only
  rw [EIO.bind_of_ok _ first]
  simp only [matched, ↓reduceIte]
  unfold transferCaptured
  exact EIO.bind_of_error _ failed

end Hydra.Store.VerifiedTransfer

namespace Hydra.Store.Nix

open Availability Hydra.WP Std.WP

local notation "World" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true

private theorem eioBindOk {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {s t : World} (ok : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok ok
  vcgen
  subst_vars
  rename_i a u hx _ _ hf
  exact ⟨a, u, hx, hf⟩

private theorem eioPureEq {ε α : Type} {a b : α} {s t : World}
    (ok : (pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t :=
  Triple.of_ok ok (Triple.pure a fun _ hu ha ht => ⟨ha, hu.symm.trans ht⟩)

private theorem eioPureSelf {ε α : Type} (a : α) (s : World) :
    (pure a : EIO ε α) s = .ok a s :=
  Triple.ok_of (Triple.pure a fun _ hu => ⟨rfl, hu⟩)

private theorem eioThrowAbsurd {ε α : Type} {e : ε} {a : α} {s t : World} {P : Prop}
    (ok : (throw e : EIO ε α) s = .ok a t) : P := by
  apply Triple.of_ok ok
  vcgen

end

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

section
set_option experimental.vcgen true

private theorem query_iff (operation : String) :
    client.query operation path s = .ok paths t ↔ Query client operation path paths s t := by
  unfold Client.query
  constructor
  · intro success
    apply Triple.of_ok success
    vcgen
    subst_vars
    rename_i hrun hzero
    exact ⟨_, hrun, by simpa using hzero, rfl⟩
  · rintro ⟨result, run, exitCode, rfl⟩
    rw [EIO.bind_of_ok _ run, exitCode]
    simpa using eioPureSelf _ t

end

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

/-- Operator-level equivalence for `closures_eq_iff`. -/
public theorem closures_eq_iff_op {α : Type*} (left right : α → α → Prop) :
    Closure.referenceClosureOp left = Closure.referenceClosureOp right ↔
      left ≤ Relation.ReflTransGen right ∧ right ≤ Relation.ReflTransGen left := by
  rw [← closures_eq_iff left right]
  exact ⟨fun h roots => DFunLike.congr_fun h roots, fun h => ClosureOperator.ext _ _ h⟩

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

open PublicationEvidence

variable {table : Table} {root : Artifact} {receipt : Receipt}

/-- One successful direct command per reported path in order. The final
argument marks exactly the world pairs of those commands. -/
public def DirectCalls (client : Client) (table : Table) :
    List String → World → World → (World → World → Prop) → Prop
  | [], s, t, during => s = t ∧ ∀ a b, ¬during a b
  | x :: xs, s, t, during => ∃ u direct rest,
    Query client "--references" x direct s u ∧
    (∀ y, y ∈ direct ↔ y ∈ referencesAt table x) ∧
    DirectCalls client table xs u t rest ∧
    ∀ a b, during a b ↔ (a = s ∧ b = u) ∨ rest a b

section
set_option experimental.vcgen true

private theorem checked_direct {xs : List String}
    (ok : checkReferences client table xs s = .ok () t) :
    ∃ during, DirectCalls client table xs s t during := by
  induction xs generalizing s with
  | nil =>
    rw [checkReferences] at ok
    obtain ⟨_, rfl⟩ := eioPureEq ok
    exact ⟨fun _ _ => False, rfl, fun _ _ => id⟩
  | cons x xs ih =>
    apply Triple.of_ok ok
    rw [checkReferences]
    vcgen
    subst_vars
    rename_i row direct b hquery hsame _ rest
    obtain ⟨laterCalls, subsequent⟩ := ih rest
    have entry : table[x]? = some row := by assumption
    refine ⟨fun u v => (u = s ∧ v = b) ∨ laterCalls u v, b, direct, laterCalls,
      references_iff.mp hquery, ?_, subsequent, fun _ _ => Iff.rfl⟩
    simpa [referencesAt, entry] using ((Metadata.normalized_eq_iff ..).mp hsame).2.2

end

/-- Every recorded row in this sequence agrees with its observed direct
answer. Interpret those calls in one view to recover the physical edges. -/
public theorem DirectCalls.references {xs : List String}
    (calls : DirectCalls client table xs s t within)
    (view : DirectObservation client dir edge within)
    (canonical : ∀ x ∈ xs, (pathName? dir x).isSome) :
    ∀ x ∈ xs, ∀ y, y ∈ referencesAt table x ↔ edge x y := by
  induction xs generalizing s within with
  | nil => simp
  | cons x xs ih =>
    rw [DirectCalls] at calls
    obtain ⟨u, direct, rest, read, agree, later, during⟩ := calls
    intro z hz y
    rcases List.mem_cons.mp hz with rfl | tail
    · have here := (during s u).mpr (.inl ⟨rfl, rfl⟩)
      exact (agree y).symm.trans (view.direct (canonical z (by simp)) here read y)
    · have next : DirectObservation client dir edge rest :=
        ⟨fun valid here => view.direct valid ((during _ _).mpr (.inr here))⟩
      exact ih later next (fun w hw => canonical w (List.mem_cons_of_mem _ hw)) z tail y

section
set_option experimental.vcgen true

/-- The actual recursive command and all outgoing rows for its answer
use the receipt's store selector. -/
public theorem auditQueries_calls
    (ok : receipt.auditQueries client root s = .ok paths t) :
    receipt.selector = client.store ∧ root ∈ receipt.roots ∧
    {x | x ∈ paths} = referenceClosure (fun x y => y ∈ referencesAt receipt.table x) {root.path} ∧
    ∃ u during, Query client "--requisites" root.path paths s u ∧
      DirectCalls client receipt.table paths.toList u t during := by
  apply Triple.of_ok ok
  unfold Receipt.auditQueries
  vcgen
  all_goals subst_vars
  · rename_i hstart _ _ _ _ _ _
    simp only [Bool.and_eq_true, beq_iff_eq] at hstart
    exact hstart.1
  · rename_i hstart _ _ _ _ _ _
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq,
      Array.mem_toList_iff] at hstart
    obtain ⟨_, hmem, rfl⟩ := hstart.2
    exact hmem
  · rename_i _ _ _ hchk _ _ _
    exact checkRequisites_sound hchk
  · rename_i _ u hrec _ _ _ hdir
    obtain ⟨during, calls⟩ := checked_direct hdir
    exact ⟨u, during, requisites_iff.mp hrec, calls⟩

end

/-- If the direct commands in this audit have one faithful store view,
the recursive command returns exactly its reachable addresses. The
recursive command needs no separate provider or discovery-order law. -/
public theorem auditQueries_closure
    (ok : receipt.auditQueries client root s = .ok paths t)
    (canonical : ∀ x ∈ paths, (pathName? receipt.scope.storeDir x).isSome) :
    ∃ u during, Query client "--requisites" root.path paths s u ∧
      DirectCalls client receipt.table paths.toList u t during ∧
      ∀ actual, DirectObservation client receipt.scope.storeDir actual during →
        {x | x ∈ paths} = referenceClosure actual {root.path} := by
  obtain ⟨_, _, exactRows, u, during, query, calls⟩ := auditQueries_calls ok
  refine ⟨u, during, query, calls, ?_⟩
  intro actual faithful
  rw [exactRows]
  apply closure_of_rows
  intro x reached y
  rw [← exactRows] at reached
  exact calls.references faithful (by simpa using canonical) x (by simpa using reached) y

/-- Collection or even replacement between checks cannot change a
successful answer against the same receipt. The conclusion concerns
reports at the endpoints, with no intervening availability guarantee. -/
public theorem auditQueries_replay {later : Array String} {u v : World}
    (first : receipt.auditQueries client root s = .ok paths t)
    (second : receipt.auditQueries client root u = .ok later v) :
    {x | x ∈ paths} = {x | x ∈ later} :=
  (auditQueries_calls first).2.2.1.trans (auditQueries_calls second).2.2.1.symm

/-- One checked recursive answer per selected position, in order. -/
public def RequisiteCalls (client : Client) (table : Table) : List Artifact → World → World → Prop
  | [], s, t => s = t
  | root :: rest, s, t => ∃ u answer,
    Query client "--requisites" root.path answer s u ∧
    {x | x ∈ answer} =
      referenceClosure (fun x y => y ∈ referencesAt table x) {root.path} ∧
    RequisiteCalls client table rest u t

section
set_option experimental.vcgen true

private theorem requisitesFor_calls {roots : List Artifact} {xs : List String}
    (ok : requisitesFor client table roots s = .ok xs t) :
    RequisiteCalls client table roots s t ∧
    {x | x ∈ xs} = referenceClosure (fun x y => y ∈ referencesAt table x)
      {x | x ∈ roots.map Artifact.path} := by
  induction roots generalizing s xs with
  | nil =>
    rw [requisitesFor] at ok
    obtain ⟨rfl, rfl⟩ := eioPureEq ok
    refine ⟨rfl, ?_⟩
    ext x
    simp [mem_referenceClosure]
  | cons root rest ih =>
    apply Triple.of_ok ok
    rw [requisitesFor]
    vcgen
    all_goals subst_vars
    · obtain ⟨calls, _⟩ := ih _ (by assumption)
      exact ⟨_, _, requisites_iff.mp (by assumption), checkRequisites_sound (by assumption), calls⟩
    · obtain ⟨_, exactTail⟩ := ih _ (by assumption)
      have exactHead := checkRequisites_sound (by assumption)
      have union : {x | x ∈ (root :: rest).map Artifact.path} =
          {root.path} ∪ {x | x ∈ rest.map Artifact.path} := by ext; simp
      rw [union, referenceClosure_union, ← exactHead, ← exactTail]
      ext
      simp

/-- The complete table is precisely the union of the checked closures.
The direct calls follow its unique keys, irrespective of sharing. -/
public theorem auditSelection_calls
    (ok : receipt.auditSelection client s = .ok () t) :
    receipt.selector = client.store ∧ receipt.table.keys.Nodup ∧
    {x | x ∈ receipt.table.keys} = referenceClosure (fun x y => y ∈ referencesAt receipt.table x)
      {x | x ∈ receipt.roots.toList.map Artifact.path} ∧
    ∃ u during, RequisiteCalls client receipt.table receipt.roots.toList s u ∧
      DirectCalls client receipt.table receipt.table.keys u t during := by
  apply Triple.of_ok ok
  unfold Receipt.auditSelection
  vcgen
  all_goals subst_vars
  · exact beq_iff_eq.mp (by assumption)
  · exact (exactCoverage_sound (by assumption)).1
  · exact (exactCoverage_sound (by assumption)).2.trans (requisitesFor_calls (by assumption)).2
  · obtain ⟨calls, _⟩ := requisitesFor_calls (by assumption)
    obtain ⟨during, direct⟩ := checked_direct (by assumption)
    exact ⟨_, during, calls, direct⟩

end

/-- Interpret the direct calls at one common cut. No assumptions on
recursive discovery or rows outside this selection are needed. -/
public theorem auditSelection_closure
    (ok : receipt.auditSelection client s = .ok () t)
    (canonical : ∀ x ∈ receipt.table.keys, (pathName? receipt.scope.storeDir x).isSome) :
    ∃ u during, RequisiteCalls client receipt.table receipt.roots.toList s u ∧
      DirectCalls client receipt.table receipt.table.keys u t during ∧
      ∀ actual, DirectObservation client receipt.scope.storeDir actual during →
        {x | x ∈ receipt.table.keys} = referenceClosure actual
          {x | x ∈ receipt.roots.toList.map Artifact.path} := by
  obtain ⟨_, _, exactRows, u, during, recursive, direct⟩ := auditSelection_calls ok
  refine ⟨u, during, recursive, direct, ?_⟩
  intro actual faithful
  rw [exactRows]
  apply closure_of_rows
  rw [← exactRows]
  exact direct.references faithful canonical

/-- Operator-level formulation of `auditSelection_closure`: the audited table's
key set is closed under `tableClosureOp`, equals the operator closure of the
selected root paths, and agrees with any faithful direct observation. -/
public theorem auditSelection_closureOp
    (ok : receipt.auditSelection client s = .ok () t)
    (canonical : ∀ x ∈ receipt.table.keys, (pathName? receipt.scope.storeDir x).isSome) :
    ∃ u during, RequisiteCalls client receipt.table receipt.roots.toList s u ∧
      DirectCalls client receipt.table receipt.table.keys u t during ∧
      let rootPaths : Set String := {x | x ∈ receipt.roots.toList.map Artifact.path}
      (Closure.tableClosureOp receipt.table).IsClosed {x | x ∈ receipt.table.keys} ∧
      Closure.tableClosureOp receipt.table rootPaths = {x | x ∈ receipt.table.keys} ∧
      ∀ actual, DirectObservation client receipt.scope.storeDir actual during →
        Closure.tableClosureOp receipt.table rootPaths =
          Closure.referenceClosureOp actual rootPaths := by
  obtain ⟨_, _, exactRows, _, _, _, _⟩ := auditSelection_calls ok
  obtain ⟨u, during, recursive, direct, hobs⟩ := auditSelection_closure ok canonical
  refine ⟨u, during, recursive, direct, ?_, exactRows.symm,
    fun actual faith => exactRows.symm.trans (hobs actual faith)⟩
  rw [exactRows]
  exact (Closure.tableClosureOp receipt.table).isClosed_closure _

end Hydra.Store.Nix
