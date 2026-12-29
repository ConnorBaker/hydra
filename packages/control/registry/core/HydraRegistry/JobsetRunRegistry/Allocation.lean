module

public import Lean.Data.Json
public import HydraAuthority.InvocationNamespace
public import HydraFoundation.Config
public import HydraFoundation.Distinct
import HydraFoundation.Hex

/-! A deployment distributes the same finite range assignment to every
independent registry sharing one journal key space. Each registry exclusively
owns one authority and retains its selected assignment across restarts. -/

namespace Hydra.Controller.JobsetRunRegistry

open Lean (FromJson ToJson toJson)

/-- An inclusive interval of positive invocation identifiers. -/
public structure InvocationRange where
  /-- Stable logical identity of the registry owning this interval. -/
  authority : String
  /-- Smallest invocation this registry may issue. -/
  first : Nat
  /-- Largest invocation this registry may issue. -/
  last : Nat
  deriving BEq, DecidableEq, FromJson, ToJson

/-- Distinct owners and disjoint closed intervals, within a plan or across selected assignments. -/
@[expose] public def InvocationRange.Apart (a b : InvocationRange) : Prop :=
  a.authority ≠ b.authority ∧ (a.last < b.first ∨ b.last < a.first)

public instance (a b : InvocationRange) : Decidable (a.Apart b) := by
  unfold InvocationRange.Apart; infer_instance

public theorem InvocationRange.Apart.disjoint {a b : InvocationRange} (h : a.Apart b) :
    Disjoint (Set.Icc a.first a.last) (Set.Icc b.first b.last) := by
  have := h.2
  simp only [Set.disjoint_left, Set.mem_Icc]; omega

/-- Every pair of distinct entries must be apart. -/
@[expose] public def Separate (ranges : Array InvocationRange) : Prop :=
  ∀ i j : Fin ranges.size, i ≠ j → ranges[i].Apart ranges[j]

public instance (ranges : Array InvocationRange) : Decidable (Separate ranges) := by
  unfold Separate
  infer_instance

/-- Signed 64-bit positive invocation ceiling shared across registry allocations and queues. -/
@[expose] public def maxSignedInvocation : Nat := Hydra.Config.maxSignedInt64

/-- Sort once for both checking and the canonical binding. -/
private def ordered (xs : Array InvocationRange) := xs.mergeSort (fun a b => a.first ≤ b.first)

private def before (a b : InvocationRange) := a.first ≤ b.first ∧ a.last < b.first

private instance (a b : InvocationRange) : Decidable (before a b) := by unfold before; infer_instance

/-- Sort for checking and encoding. Even inverted intervals participate in
error precedence, so keep the general test for malformed bounds only. This
checks separation, not positivity, an owner selection or SQL bounds. -/
public def Allocation.canonical? (xs : Array InvocationRange) : Option (Array InvocationRange) :=
  let sorted := ordered xs
  let apart := if xs.all (fun x => x.first ≤ x.last) then
    xs.allDistinctBy (·.authority) && sorted.toList.adjacent before
  else decide (Separate xs)
  if apart then some sorted else none

/-- The hash and ordered passes decide exactly distinct owners and pairwise
separation of the original closed intervals, including ill-formed input. -/
public theorem Allocation.separated_iff (xs : Array InvocationRange) : (canonical? xs).isSome ↔ Separate xs := by
  unfold canonical?
  simp only [apply_ite Option.isSome, Option.isSome_some, Option.isSome_none,
    show ∀ b : Bool, (if b then true else false) = b by decide]
  split
  · rename_i bounds
    have sorted : (ordered xs).toList.Pairwise (fun a b => a.first ≤ b.first) := by
      unfold ordered
      simpa only [decide_eq_true_eq] using
        (Array.pairwise_mergeSort (xs := xs) (le := fun a b => decide (a.first ≤ b.first))
          (by simp; omega) (by simp; omega))
    have perm : (ordered xs).toList.Perm xs.toList := Array.perm_iff_toList_perm.mp Array.mergeSort_perm
    let split (a b : InvocationRange) := a.last < b.first ∨ b.last < a.first
    have exactOrder : (ordered xs).toList.Pairwise before ↔ xs.toList.Pairwise split := by
      rw [← perm.pairwise_iff (R := split) (fun h => Or.symm h)]
      refine ⟨fun p => p.imp fun h => Or.inl h.2, fun p => (sorted.and p).imp_of_mem ?_⟩
      intro a b _ hb h
      have hb := of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp bounds b
        (Array.mem_toList_iff.mp (perm.mem_iff.mp hb)))
      exact ⟨h.1, h.2.resolve_right (Nat.not_lt.mpr (h.1.trans hb))⟩
    rw [Bool.and_eq_true, Array.allDistinctBy_iff_injective, List.adjacent_iff before
      (fun ab bc => ⟨ab.1.trans bc.1, Nat.lt_of_lt_of_le ab.2 bc.1⟩), exactOrder,
      List.pairwise_iff_getElem]
    simp only [Array.length_toList, Array.getElem_toList, Separate, InvocationRange.Apart, split]
    constructor
    · rintro ⟨unique, disjoint⟩ i j ne
      refine ⟨fun eq => ne (unique i j eq), ?_⟩
      rcases Nat.lt_or_gt_of_ne (show i.val ≠ j.val from fun e => ne (Fin.ext e)) with h | h
      · exact disjoint i j i.isLt j.isLt h
      · exact (disjoint j i j.isLt i.isLt h).symm
    · intro h
      exact ⟨fun i j eq => Decidable.byContradiction fun ne => (h i j ne).1 eq,
        fun i j hi hj lt => (h ⟨i, hi⟩ ⟨j, hj⟩ (by simp; omega)).2⟩
  · exact decide_eq_true_iff

private def checkedFields (authority : String) (ranges : Array InvocationRange) :
    Except String (Nat × Nat × ByteArray) :=
  match Allocation.canonical? ranges with
  | none => .error "duplicate registry authorities or overlapping invocation ranges"
  | some sorted =>
    if !ranges.all (fun entry => !entry.authority.trimAscii.isEmpty && entry.authority.utf8ByteSize ≤ 1024 &&
        0 < entry.first && entry.first ≤ entry.last && entry.last ≤ maxSignedInvocation) then
      .error "expected a registry authority and positive ordered signed 64-bit invocation bounds"
    else match ranges.find? (·.authority == authority) with
      | none => .error "no invocation range assigned to this registry authority"
      | some selected => .ok ⟨selected.first, selected.last, (toJson (authority, sorted)).compress.toUTF8⟩

/-- An owner's checked interval and the canonical assignment of all owners. -/
public structure Allocation where
  private mk ::
  /-- Smallest invocation this registry may issue. -/
  first : Nat
  /-- Largest invocation this registry may issue. -/
  last : Nat
  /-- Canonical bytes identifying the selected owner and all assigned intervals. -/
  binding : ByteArray
  private checked : ∃ authority ranges, checkedFields authority ranges = .ok (first, last, binding)

/-- Check the whole deployment assignment before selecting this registry.
Sort by first invocation so an irrelevant reordering keeps the same binding.
All SQL adapters and the queue reserve the positive signed 64-bit space. -/
public def Allocation.reserve (authority : String) (ranges : Array InvocationRange) : Except String Allocation :=
  match h : checkedFields authority ranges with
  | .error message => .error message
  | .ok (first, last, binding) => .ok ⟨first, last, binding, ⟨authority, ranges, h⟩⟩

/-- Both adapters receive only allocations produced by checking a complete
assignment. In particular, the bounds and binding come from the same check. -/
public theorem Allocation.exists_reserve (allocation : Allocation) :
    ∃ authority ranges, Allocation.reserve authority ranges = .ok allocation := by
  obtain ⟨authority, ranges, h⟩ := allocation.checked
  refine ⟨authority, ranges, ?_⟩
  unfold Allocation.reserve
  split <;> simp_all

private theorem fields_of_reserve {authority : String} {ranges : Array InvocationRange}
    {allocation : Allocation} (checked : Allocation.reserve authority ranges = .ok allocation) :
    checkedFields authority ranges = .ok (allocation.first, allocation.last, allocation.binding) := by
  unfold Allocation.reserve at checked
  split at checked
  · contradiction
  cases checked
  assumption

/-- The returned interval is the one listed for this owner. -/
public theorem Allocation.reserve_owner {authority : String} {ranges : Array InvocationRange}
    {allocation : Allocation} (checked : Allocation.reserve authority ranges = .ok allocation) :
    ∃ i : Fin ranges.size, ranges[i].authority = authority ∧
      allocation.first = ranges[i].first ∧ allocation.last = ranges[i].last := by
  have checked := fields_of_reserve checked
  unfold checkedFields at checked
  iterate 3 split at checked <;> try contradiction
  rename_i selected found
  obtain ⟨i, bound, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_of_find?_eq_some found)
  simp only [Except.ok.injEq, Prod.mk.injEq] at checked
  have identified := Array.find?_some found
  exact ⟨⟨i, bound⟩, eq_of_beq identified, checked.1.symm, checked.2.1.symm⟩

private theorem Allocation.accepted {owner ranges a} (ok : reserve owner ranges = .ok a) :
    Separate ranges ∧ (∀ x ∈ ranges, x.first ≤ x.last) ∧
    a.binding = (toJson (owner, ordered ranges)).compress.toUTF8 := by
  have checked := fields_of_reserve ok
  unfold checkedFields at checked
  iterate 3 split at checked <;> try contradiction
  rename_i sorted hs valid _ selected found
  refine ⟨(separated_iff ranges).mp (by simp [hs]), ?_, ?_⟩
  · simp at valid
    intro x hx
    obtain ⟨i, h, rfl⟩ := Array.mem_iff_getElem.mp hx
    exact (valid i h).2.2.2.1
  · unfold canonical? at hs
    dsimp only at hs
    split at hs <;> split at hs <;> cases hs
    all_goals exact (congrArg Prod.snd (congrArg Prod.snd (Except.ok.inj checked))).symm

/-- Reordering a valid plan cannot change a successful owner's entire
binding. Group preflight separately compares the supplied order. -/
public theorem Allocation.binding_perm {owner xs ys a b} (left : reserve owner xs = .ok a)
    (right : reserve owner ys = .ok b) (perm : xs.toList.Perm ys.toList) : a.binding = b.binding := by
  obtain ⟨apart, bounds, bytes⟩ := accepted left
  rw [bytes, (accepted right).2.2]
  suffices ordered xs = ordered ys by rw [this]
  rw [← Array.toList_inj, ordered, ordered, Array.toList_mergeSort, Array.toList_mergeSort]
  refine perm.mergeSort_by InvocationRange.first ?_
  intro u hu v hv same
  have lo := bounds u (Array.mem_toList_iff.mp hu)
  have hi := bounds v (Array.mem_toList_iff.mp hv)
  obtain ⟨i, h, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hu)
  obtain ⟨j, g, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hv)
  by_cases ne : i = j
  · subst j; rfl
  have := (apart ⟨i,h⟩ ⟨j,g⟩ (by simpa)).2
  change xs[i].last < xs[j].first ∨ xs[j].last < xs[i].first at this
  omega

/-- With any accepted selection, name membership suffices to select a
second owner under that very same manifest. -/
public theorem Allocation.also_reserve {owner xs a} (left : reserve owner xs = .ok a) (peer : String)
    (known : (xs.find? (·.authority == peer)).isSome) : ∃ b, reserve peer xs = .ok b := by
  obtain ⟨r, hit⟩ := Option.isSome_iff_exists.mp known
  have fields := fields_of_reserve left
  unfold checkedFields at fields
  unfold reserve
  split
  · rename_i err e
    simp only [checkedFields, hit] at e
    split at fields <;> try contradiction
    rename_i sorted hs
    simp only [hs] at e
    split at fields <;> split at e <;> contradiction
  · exact ⟨_, rfl⟩

/-- Under the same checked manifest, erasing the registry index from
a key in the owner's inclusive range never conflates two distinct qualified keys.
Different manifests and writable copies of one owner require deployment
coordination. -/
public theorem Allocation.reserve_key_injective {authority : String} {ranges : Array InvocationRange}
    {allocation : Allocation} (checked : Allocation.reserve authority ranges = .ok allocation) :
    Function.Injective (Hydra.Evaluation.InvocationNamespace.key (ranges := fun i : Fin ranges.size =>
      Set.Ico ranges[i].first (ranges[i].last + 1))) := by
  have separated := (accepted checked).1
  apply (Hydra.Evaluation.InvocationNamespace.key_injective_iff _).mpr
  intro i _ j _ different
  simpa only [Set.disjoint_left, Set.mem_Ico, Set.mem_Icc, Nat.lt_succ_iff] using
    (separated i j different).disjoint

/-- Two different owners cannot issue a common invocation from their
returned intervals when both opened under the same manifest. -/
public theorem Allocation.reserve_disjoint {ranges : Array InvocationRange} {a b : String}
    {left right : Allocation} (one : Allocation.reserve a ranges = .ok left)
    (two : Allocation.reserve b ranges = .ok right) (different : a ≠ b) :
    Disjoint (Set.Icc left.first left.last) (Set.Icc right.first right.last) := by
  obtain ⟨i, hi, l, h⟩ := Allocation.reserve_owner one
  obtain ⟨j, hj, m, n⟩ := Allocation.reserve_owner two
  have ne : i ≠ j := by rintro rfl; exact different (hi.symm.trans hj)
  have disjoint := (Hydra.Evaluation.InvocationNamespace.key_injective_iff _).mp (reserve_key_injective one)
  rw [l, h, m, n]
  simpa only [Set.disjoint_left, Set.mem_Ico, Set.mem_Icc, Nat.lt_succ_iff] using
    disjoint (Set.mem_univ i) (Set.mem_univ j) ne

/-- A gateway scope has one registration owner. The evaluator authority is
separate and can be shared across owners. -/
public structure ScopeOwner where
  project : String
  jobset : String
  authority : String
  deriving FromJson, ToJson

/-- Canonical wire key and the owner authorized to answer for it. -/
public def ScopeOwner.route (entry : ScopeOwner) : ByteArray × String :=
  ((toJson (entry.project, entry.jobset)).compress.toUTF8, entry.authority)

/-- Every listener selects a name from one canonical typed plan. Cache
the exact route keys once at startup without introducing another policy. -/
public structure ScopeOwners where
  private mk ::
  authority : String
  plan : Array ScopeOwner
  /-- First scope for the startup probe, not a guessed default. -/
  probe : ByteArray
  private selectedProbe : (plan.map ScopeOwner.route).find? (·.2 == authority) = some (probe, authority)
  private byScope : Std.HashMap ByteArray (ByteArray × String)
  private indexed : byScope = (plan.map ScopeOwner.route).firstByKey Prod.fst

/-- The complete protected map, independent of the selected registry name. -/
public def ScopeOwners.manifest (owners : ScopeOwners) : Lean.Json := toJson owners.plan

/-- Select by exact encoded scope. Never normalize an incoming byte string. -/
public def ScopeOwners.allows (owners : ScopeOwners) (scope : ByteArray) : Bool :=
  owners.byScope[scope]?.map Prod.snd == some owners.authority

/-- Index the raw bytes once; even an encoding collision selects the same first row. -/
public theorem ScopeOwners.allows_eq (owners : ScopeOwners) (scope : ByteArray) :
    owners.allows scope =
      (((owners.plan.map ScopeOwner.route).find? (·.1 == scope)).map Prod.snd == some owners.authority) := by
  rw [allows, owners.indexed, Array.getElem?_firstByKey]

/-- Every allowed key is the encoding of a listed scope for this registry. -/
public theorem ScopeOwners.bound {owners : ScopeOwners} {scope : ByteArray}
    (allowed : owners.allows scope) :
    ∃ entry ∈ owners.plan, (toJson (entry.project, entry.jobset)).compress.toUTF8 = scope ∧
      entry.authority = owners.authority := by
  rw [allows_eq] at allowed
  have selected := eq_of_beq allowed
  cases hit : (owners.plan.map ScopeOwner.route).find? (·.1 == scope) with
  | none => rw [hit] at selected; contradiction
  | some route =>
    rw [hit] at selected
    obtain ⟨entry, listed, rfl⟩ := Array.mem_map.mp (Array.mem_of_find?_eq_some hit)
    have key := Array.find?_some hit
    exact ⟨entry, listed, eq_of_beq key, Option.some.inj selected⟩

/-- The selected name is single-valued even before assuming any property
of the scope encoder. In particular this holds for every encoded jobset. -/
public theorem ScopeOwners.unique {left right : ScopeOwners} {scope : ByteArray}
    (common : left.plan = right.plan) (a : left.allows scope) (b : right.allows scope) :
    left.authority = right.authority := by
  rw [allows_eq, common] at a
  rw [allows_eq] at b
  exact Option.some.inj ((eq_of_beq a).symm.trans (eq_of_beq b))

private def checkedPlan (ranges : Array InvocationRange) (json : Lean.Json) : Except String (Array ScopeOwner) := do
  let owners : Array ScopeOwner ← (Lean.fromJson? json).mapError (s!"invalid scopeOwners: {·}")
  unless toJson owners == json && !owners.isEmpty do
    throw "expected a nonempty scopeOwners array of project, jobset and authority entries"
  let ordered := owners.qsort fun a b =>
    a.project < b.project || (a.project == b.project && a.jobset < b.jobset)
  let known := ranges.lookupByKey (·.authority) ordered.size
  let mut previous := none
  for entry in ordered do
    unless !entry.project.trimAscii.isEmpty && !entry.jobset.trimAscii.isEmpty &&
        (known.get entry.authority).isSome do
      throw "expected nonempty jobset scope and known registry authority in scopeOwners"
    let scope := (entry.project, entry.jobset)
    if previous == some scope then throw "duplicate jobset scope in scopeOwners"
    previous := some scope
  return ordered

public def ScopeOwners.check (authority : String) (ranges : Array InvocationRange)
    (json : Lean.Json) : Except String ScopeOwners :=
  match checkedPlan ranges json with
  | .error message => .error message
  | .ok plan =>
    let routes := plan.map ScopeOwner.route
    match h : routes.find? (·.2 == authority) with
    | none => .error "no scope assigned to this registry authority"
    | some (probe, name) =>
      have hit := Array.find?_some h
      have selected : name = authority := eq_of_beq hit
      .ok ⟨authority, plan, probe, selected ▸ h, routes.firstByKey Prod.fst, rfl⟩

/-- Checking a configured listener preserves its selected registry name. -/
public theorem ScopeOwners.selected {authority ranges json owners}
    (checked : ScopeOwners.check authority ranges json = .ok owners) : owners.authority = authority := by
  unfold check at checked
  split at checked
  · contradiction
  dsimp only at checked
  split at checked
  · contradiction
  cases checked
  rfl

/-- Distinct configured names cannot both admit a given jobset under
one protected plan. The listeners can receive differently ordered inputs. -/
public theorem ScopeOwners.exclusive {a b ra rb ja jb left right}
    (first : ScopeOwners.check a ra ja = .ok left) (second : ScopeOwners.check b rb jb = .ok right)
    (common : left.plan = right.plan) (different : a ≠ b) (scope : String × String) :
    ¬ (left.allows (toJson scope).compress.toUTF8 ∧ right.allows (toJson scope).compress.toUTF8) := by
  rintro ⟨one, two⟩
  exact different ((selected first).symm.trans ((unique common one two).trans (selected second)))

/-- Add the same full plan to every owner's quota. The legacy encoding
has no owner field. -/
public def ScopeOwners.bind (plan : Option ScopeOwners) (quota : Lean.Json) : Lean.Json :=
  match plan with
  | none => quota
  | some owners => quota.setObjVal! "scopeOwners" owners.manifest

/-- The operator supplies the admission ledger identity and the complete
canonical quota object to each listener. Gateways derive both from the
successfully opened pool. -/
public structure AdmissionPolicy where
  ledger : String
  quota : Lean.Json
  deriving FromJson, ToJson

/-- Opaque to storage. Use the same policy bytes for initial provisioning,
RPC correlation and every subsequent registration transaction. -/
public def AdmissionPolicy.encode (policy : AdmissionPolicy) : Except String ByteArray := do
  unless Hydra.Hex.isLowerHex 64 policy.ledger do
    throw "expected a lowercase 32-byte evaluation ledger identity"
  let fields ← policy.quota.getObj?
  unless !fields.isEmpty do throw "expected a nonempty evaluation quota object"
  let bytes := (toJson policy).compress.toUTF8
  -- Older listeners treat quota fields as opaque. They must never serve a
  -- partitioned assignment without enforcing it, even with the same JSON.
  return if fields.contains "scopeOwners" then ⟨#[254] ++ bytes.data⟩ else bytes

/-- Keep the existing encoding for standalone ranges. A qualified manifest
starts with a non-UTF-8 octet to exclude ordinary owner names and manifests.
The allocation is a complete JSON array followed by the policy object,
with an additional tag before the object for scope ownership. -/
public structure Assignment where
  allocation : Allocation
  policy : Option ByteArray

@[expose] public def Assignment.binding (assignment : Assignment) : ByteArray :=
  match assignment.policy with
  | none => assignment.allocation.binding
  | some bytes => ⟨#[255] ++ assignment.allocation.binding.data ++ bytes.data⟩

/-- Reserve at least half the 64 KiB request envelope for the scoped
command. A large candidate must still pass the transport size check. -/
public def Assignment.qualified (allocation : Allocation) (policy : AdmissionPolicy) :
    Except String Assignment := do
  let assignment : Assignment := ⟨allocation, some (← policy.encode)⟩
  unless assignment.binding.size ≤ 32 * 1024 do
    throw "combined registry assignment and admission policy exceeds 32 KiB"
  return assignment

/-- For one checked assignment a qualified registry cannot silently change
the policy, including the identity of its charge history. -/
public theorem Assignment.policy_eq {a : Allocation} {p q : ByteArray}
    (same : (Assignment.mk a (some p)).binding = (Assignment.mk a (some q)).binding) : p = q := by
  cases p
  cases q
  simp [Assignment.binding] at same
  have h := congrArg Array.toList same
  simp at h
  exact congrArg ByteArray.mk h

end Hydra.Controller.JobsetRunRegistry
