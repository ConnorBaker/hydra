module

public import Lean.Data.Json
public import HydraEvaluationShards.ShardAuthority.Types
import Init.Data.Array.QSort
import Init.Data.List.Sort

/-!
# Evaluation scope authority

The provider must serialize each frontier change with its receipt and retain
the first accepted citation across retries. Callers supply worker identity,
interpret scopes and establish the coverage of a partition. The callback
types alone do not enforce these obligations.
-/

namespace Hydra.Controller.ShardAuthority.Ledger

open Lean

/-- Stable identity and caller-defined scope that an evaluator must account for. -/
public structure Obligation where
  /-- Stable key within the parent. Retired keys remain assigned to their scopes. -/
  id : String
  /-- Scope in the interpreter's chosen representation. -/
  scope : String
  deriving DecidableEq, Repr, FromJson, ToJson

/-- One accepted evaluation and the exact binding in which its scope is read. -/
public structure Parent where
  /-- Stable identity supplied by the request authority. -/
  id : String
  /-- Exact encoding of the accepted input and evaluation context. -/
  input : String
  /-- The whole request scope. Dynamic registration makes this one outstanding
  obligation. A static partition installs its submitted peer scopes. -/
  root : Obligation
  deriving DecidableEq, Repr, FromJson, ToJson

/-- A nonempty initial inventory indexed by distinct obligation identifiers.
Sort by identifier so that the durable descriptor ignores presentation order. -/
public def initialPartition (scopes : Array Obligation) : Option (List Obligation) :=
  let original := scopes.toList
  if original ≠ [] ∧ (original.map Obligation.id).Nodup then
    some (original.mergeSort fun left right => decide (left.id ≤ right.id))
  else none

/-- Every accepted descriptor contains exactly the requested nonempty inventory
with distinct keys. Reordering does not change which obligations are installed. -/
public theorem initialPartition_exact {scopes : Array Obligation} {canonical : List Obligation}
    (normalized : initialPartition scopes = some canonical) :
    canonical.Perm scopes.toList ∧ (canonical.map Obligation.id).Nodup ∧ canonical ≠ [] := by
  simp only [initialPartition] at normalized
  split at normalized
  · rename_i valid
    cases normalized
    have permuted := List.mergeSort_perm scopes.toList (fun left right => decide (left.id ≤ right.id))
    refine ⟨permuted, (permuted.map Obligation.id).nodup_iff.mpr valid.2, ?_⟩
    intro empty
    rw [empty] at permuted
    exact valid.1 permuted.symm.eq_nil
  · simp at normalized

private theorem eq_of_obligation_key {scopes : List Obligation}
    (distinct : (scopes.map Obligation.id).Nodup) (a b : Obligation)
    (aMem : a ∈ scopes) (bMem : b ∈ scopes) (sameKey : a.id = b.id) : a = b := by
  induction scopes with
  | nil => simp at aMem
  | cons head tail ih =>
    have ⟨fresh, uniqueTail⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp aMem with rfl | aTail <;> rcases List.mem_cons.mp bMem with rfl | bTail
    · rfl
    · exact (fresh (sameKey.symm ▸ List.mem_map_of_mem bTail)).elim
    · exact (fresh (sameKey ▸ List.mem_map_of_mem aTail)).elim
    · exact ih uniqueTail aTail bTail

/-- A permutation of the submitted peer inventory produces exactly the same
descriptor, including for invalid inputs. -/
public theorem initialPartition_perm {left right : Array Obligation}
    (permuted : left.toList.Perm right.toList) : initialPartition left = initialPartition right := by
  have sameShape : (left.toList ≠ [] ∧ (left.toList.map Obligation.id).Nodup) ↔
      (right.toList ≠ [] ∧ (right.toList.map Obligation.id).Nodup) := by
    refine and_congr (not_congr ?_) (permuted.map Obligation.id).nodup_iff
    rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, permuted.length_eq]
  by_cases valid : left.toList ≠ [] ∧ (left.toList.map Obligation.id).Nodup
  · simp only [initialPartition, ite_eq_left valid, ite_eq_left (sameShape.mp valid)]
    let leKey (a b : Obligation) := decide (a.id ≤ b.id)
    have sorted (scopes : List Obligation) : List.Pairwise (fun a b => leKey a b = true)
        (scopes.mergeSort leKey) := by
      apply List.pairwise_mergeSort
      · exact fun _ _ _ ab bc => decide_eq_true (Std.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc))
      · intro a b
        simpa only [leKey, Bool.or_eq_true, decide_eq_true_eq] using (Std.le_total (a := a.id) (b := b.id))
    have leftPerm := List.mergeSort_perm left.toList leKey
    have rightPerm := List.mergeSort_perm right.toList leKey
    apply congrArg some
    refine List.Perm.eq_of_pairwise ?_ (sorted _) (sorted _) (leftPerm.trans (permuted.trans rightPerm.symm))
    intro a b aMem bMem ab ba
    exact eq_of_obligation_key valid.2 a b (leftPerm.mem_iff.mp aMem)
      (permuted.mem_iff.mpr (rightPerm.mem_iff.mp bMem))
      (Std.le_antisymm (of_decide_eq_true ab) (of_decide_eq_true ba))
  · simp only [initialPartition, ite_eq_right valid, ite_eq_right ((not_congr sameShape).mp valid)]

/-- Current execution authority for one scope. Epoch zero means unassigned. -/
public abbrev Assignment := Hydra.Evaluation.ShardAuthority.Assignment String

deriving instance FromJson, ToJson for Hydra.Evaluation.ShardAuthority.Assignment

/-- Mutations compare one current scope. A settlement carries its certified
part and the exact description of every deferred successor. -/
public abbrev Command :=
  Hydra.Evaluation.ShardAuthority.CommandOf String String String String (Array Obligation)

deriving instance FromJson, ToJson for Hydra.Evaluation.ShardAuthority.CommandOf

-- Compatibility aliases so downstream `export Ledger (Command.claim ...)` stays intact.
public abbrev Command.claim :=
  @Hydra.Evaluation.ShardAuthority.CommandOf.claim String String String String (Array Obligation)
public abbrev Command.settle :=
  @Hydra.Evaluation.ShardAuthority.CommandOf.settle String String String String (Array Obligation)
public abbrev Command.abandon :=
  @Hydra.Evaluation.ShardAuthority.CommandOf.abandon String String String String (Array Obligation)
public abbrev Command.settle.inj :=
  @Hydra.Evaluation.ShardAuthority.CommandOf.settle.inj String String String String (Array Obligation)

/-- Classification retained for one command identity under a known parent. -/
public abbrev Receipt := Hydra.Evaluation.ShardAuthority.Receipt String

public abbrev Receipt.assigned := @Hydra.Evaluation.ShardAuthority.Receipt.assigned String
public abbrev Receipt.settled := @Hydra.Evaluation.ShardAuthority.Receipt.settled String
public abbrev Receipt.abandoned := @Hydra.Evaluation.ShardAuthority.Receipt.abandoned String
public abbrev Receipt.refused := @Hydra.Evaluation.ShardAuthority.Receipt.refused String

/-- An exact retry recovers the historical receipt even after assignment changes. -/
public inductive Result where
  | recorded (receipt : Receipt)
  | replayed (receipt : Receipt)
  | conflict
  | unknownParent
  deriving DecidableEq, Repr

/-- A parent permanently binds its input and initial obligation inventory. -/
public inductive Registration where
  | created
  | existing
  | conflict
  deriving DecidableEq, Repr

/-- One retained scope. A terminal command preserves its historical assignment
and the evidence and successors supplied with settlement. -/
public structure Entry where
  obligation : Obligation
  predecessor : Option String
  epoch : Nat
  worker : Option String
  terminal : Option Command
  deriving DecidableEq, Repr, FromJson

/-- A committed observation of one parent's complete retained inventory. -/
public structure Snapshot where
  parent : Parent
  entries : Array Entry
  deriving DecidableEq, Repr, FromJson

/-- The original peers remain present after retirement. Later successors
carry a predecessor and do not change the initial partition. -/
public def Snapshot.peers (view : Snapshot) : Array Obligation :=
  (view.entries.filter (·.predecessor.isNone)).map (·.obligation)

/-- Compare a retained snapshot to the accepted parent and normalized descriptor. -/
public def Snapshot.matchesInitial (view : Snapshot) (parent : Parent) (canonical : List Obligation) : Bool :=
  decide (view.parent = parent ∧ initialPartition view.peers = some canonical)

/-- Checking a normalized descriptor recovers exactly the submitted peers,
regardless of their order or any later assignments. -/
public theorem Snapshot.matchesInitial_iff {view : Snapshot} {parent : Parent}
    {scopes : Array Obligation} {canonical : List Obligation}
    (normalized : initialPartition scopes = some canonical) :
    view.matchesInitial parent canonical = true ↔
      view.parent = parent ∧ view.peers.toList.Perm scopes.toList := by
  simp only [matchesInitial, decide_eq_true_eq]
  refine and_congr_right fun _ => ⟨fun retained => ?_, fun same => ?_⟩
  · exact (initialPartition_exact retained).1.symm.trans (initialPartition_exact normalized).1
  · exact (initialPartition_perm same).trans normalized

/-- One positive observation from the exact journal bound to a child assignment.
The worker identity in the assignment names that journal within the scope. -/
public structure Report where
  /-- The immutable parent and evaluation input cited by the report. -/
  parent : Parent
  /-- The original obligation owned by the producing child. -/
  shard : String
  /-- The assignment to which the immutable producer journal belongs. -/
  assignment : Assignment
  /-- The committed position in the producer's journal. -/
  ordinal : Nat
  /-- The segmented logical job name within the parent. -/
  name : List String
  /-- The positive answer normalized under the parent's policy. -/
  fact : String
  deriving DecidableEq, Repr, FromJson, ToJson

/-- A finite authority for a newly provisioned dynamic root. The policy
identifier names one stable scope and certificate interpretation. The
ordered roster binds exact worker journal identities to obligation IDs.
An empty roster deliberately admits no claims. -/
public structure Roster where
  /-- Exact input and dynamic root. -/
  parent : Parent
  /-- Stable identifier for the scope and certificate interpretation. -/
  policy : String
  /-- Eligible obligation and journal identity pairs, in provisioned order. -/
  members : List (String × String)
  deriving DecidableEq, Repr, FromJson, ToJson

/-- A replacement must be eligible for the specific target obligation.
Settlement and abandonment still compare the current assignment. -/
public def Roster.admits (roster : Roster) : Command → Bool
  | .claim id _ worker => decide ((id, worker) ∈ roster.members)
  | _ => true

/-- The first durable receipt at one position of the parent history.
Command refusals consume their operation. Replays and report refusals
create no entry. A physical report keeps the first logical citation. -/
public inductive Committed where
  /-- A first normalized frontier command and its durable response. -/
  | command (operation : String) (request : Command) (reply : Receipt)
  /-- An accepted physical publication and its immutable first citation. -/
  | report (submitted canonical : Report)
  deriving DecidableEq, Repr

/-- An accepted compatible answer always recovers the first citation. -/
public inductive ReportResult where
  | recorded (canonical : Report)
  | replayed (canonical : Report)
  | conflict
  | unauthorized
  deriving DecidableEq, Repr

/-- Verify that the exact journal committed this answer at the cited ordinal,
under the parent's bound input, and that the name belongs to the obligation.
Bind the producer's effective input context and artifact origin and use the
policy's canonical encoding of the positive answer. A failed read raises an
I/O error. The transaction independently checks the assignment. -/
public abbrev CheckReport := (original : Obligation) → Report → IO Bool

/-- For policies enumerating finite names, check exact coverage without
repetition within or between successors and the certified part. Empty
obligations can coexist. The caller checks scope decoding and certificate
evidence separately. Other policies may use symbolic scopes. -/
@[expose] public def partitionsNames {Name : Type} [DecidableEq Name] (names : String → List Name)
    (original : Obligation) (covered : String) (children : Array Obligation) : Bool :=
  let delivered := names covered ++ children.toList.flatMap (fun child => names child.scope)
  decide (delivered.Nodup ∧ delivered.Perm (names original.scope))

/-- Check the proposed certificate and scope conservation in the immutable
input and original scope under the stated assignment. This observation can
be computed before the write. The transaction compares that assignment with
the live record. A definitive rejection can become a durable refusal. An
unavailable verification should raise an I/O error. -/
public abbrev CheckSettlement :=
  (parent : Parent) → (original : Obligation) → (assignment : Assignment) → (covered evidence : String) →
    (successors : Array Obligation) → IO Bool

/-- Callable authority for one persistent ledger. Effects can commit even when
an I/O error leaves their acknowledgement unobserved. Recover using the exact
original operation and command. -/
public structure Registry where
  /-- Bind the parent and install its root obligation in one commit. -/
  ensure : Parent → IO Registration
  /-- Bind the parent and install a nonempty, distinct-key initial partition
  in one commit. The caller establishes that the scopes partition the whole
  request. Exact retries recover the binding even after the frontier changes. -/
  ensurePartition : Parent → Array Obligation → IO Registration
  /-- Submit or recover the command at this parent-scoped operation identity. -/
  submit : (parent operation : String) → Command → IO Result
  /-- Observe all retained obligations and their outcomes in one consistent observation. -/
  snapshot : (parent : String) → IO (Option Snapshot)
  /-- Accept a fresh report under its exact current assignment, or read its historical receipt. -/
  acceptReport : Report → IO ReportResult
  /-- Observe the immutable first citation for each accepted positive name. -/
  reports : (parent : String) → IO (Option (Array Report))

end Hydra.Controller.ShardAuthority.Ledger
