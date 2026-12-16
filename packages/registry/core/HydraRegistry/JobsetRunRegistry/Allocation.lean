module

public import Lean.Data.Json
public import HydraAuthority.InvocationNamespace
import all HydraAuthority.InvocationNamespace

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
  deriving FromJson, ToJson

/-- Different entries have distinct authorities and disjoint closed intervals. -/
@[expose] public def Separate (ranges : Array InvocationRange) : Prop :=
  ∀ i j : Fin ranges.size, i ≠ j →
    ranges[i].authority ≠ ranges[j].authority ∧
      (ranges[i].last < ranges[j].first ∨ ranges[j].last < ranges[i].first)

public instance (ranges : Array InvocationRange) : Decidable (Separate ranges) := by
  unfold Separate
  infer_instance

private def checkedFields (authority : String) (ranges : Array InvocationRange) :
    Except String (Nat × Nat × ByteArray) :=
  if ¬ Separate ranges then .error "duplicate registry authorities or overlapping invocation ranges"
  else if !ranges.all (fun entry => !entry.authority.trimAscii.isEmpty && entry.authority.utf8ByteSize ≤ 1024 &&
      0 < entry.first && entry.first ≤ entry.last && entry.last ≤ 9223372036854775807) then
    .error "expected a registry authority and positive ordered signed 64-bit invocation bounds"
  else match ranges.find? (·.authority == authority) with
    | none => .error "no invocation range assigned to this registry authority"
    | some selected =>
      let ordered := ranges.qsort (fun a b => a.first < b.first)
      .ok ⟨selected.first, selected.last, (toJson (authority, ordered)).compress.toUTF8⟩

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
Sort only for encoding so an irrelevant reordering keeps the same binding.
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
  split at checked
  · contradiction
  split at checked
  · contradiction
  split at checked
  · contradiction
  rename_i selected found
  obtain ⟨i, bound, same⟩ := Array.mem_iff_getElem.mp (Array.mem_of_find?_eq_some found)
  have fields := Except.ok.inj checked
  simp only [Prod.mk.injEq] at fields
  subst selected
  have identified := Array.find?_some found
  exact ⟨⟨i, bound⟩, eq_of_beq identified, fields.1.symm, fields.2.1.symm⟩

/-- Under the same checked manifest, erasing the registry index from
a key in the owner's inclusive range never conflates two distinct qualified keys.
Different manifests and writable copies of one owner require deployment
coordination. -/
public theorem Allocation.reserve_key_injective {authority : String} {ranges : Array InvocationRange}
    {allocation : Allocation} (checked : Allocation.reserve authority ranges = .ok allocation) :
    Function.Injective (Hydra.Evaluation.InvocationNamespace.key (ranges := fun i : Fin ranges.size =>
      Set.Ico ranges[i].first (ranges[i].last + 1))) := by
  have separated : Separate ranges := by
    by_contra denied
    have checked := fields_of_reserve checked
    simp [checkedFields, denied] at checked
  apply (Hydra.Evaluation.InvocationNamespace.key_injective_iff _).mpr
  intro i _ j _ different
  apply Set.disjoint_left.mpr
  intro key left right
  obtain ⟨a, b⟩ := Set.mem_Ico.mp left
  obtain ⟨c, d⟩ := Set.mem_Ico.mp right
  have apart := (separated i j different).2
  omega

/-- Two different owners cannot issue a common invocation from their
returned intervals when both opened under the same manifest. -/
public theorem Allocation.reserve_disjoint {ranges : Array InvocationRange} {a b : String}
    {left right : Allocation} (one : Allocation.reserve a ranges = .ok left)
    (two : Allocation.reserve b ranges = .ok right) (different : a ≠ b) :
    Disjoint (Set.Icc left.first left.last) (Set.Icc right.first right.last) := by
  obtain ⟨i, leftOwner, l, h⟩ := Allocation.reserve_owner one
  obtain ⟨j, rightOwner, m, n⟩ := Allocation.reserve_owner two
  apply Set.disjoint_left.mpr
  intro id inLeft inRight
  obtain ⟨a, b⟩ := Set.mem_Icc.mp inLeft
  obtain ⟨c, d⟩ := Set.mem_Icc.mp inRight
  have equal := Allocation.reserve_key_injective one
    (a₁ := ⟨i, ⟨id, Set.mem_Ico.mpr ⟨by omega, by omega⟩⟩⟩)
    (a₂ := ⟨j, ⟨id, Set.mem_Ico.mpr ⟨by omega, by omega⟩⟩⟩) rfl
  have same : i = j := congrArg Sigma.fst equal
  subst j
  exact different (leftOwner.symm.trans rightOwner)

/-- A gateway scope has one registration owner. The evaluator authority is
separate and can be shared across owners. -/
public structure ScopeOwner where
  project : String
  jobset : String
  authority : String
  deriving FromJson, ToJson

/-- Keep the complete canonical policy and the exact scope bytes selected
for one listener together. No normalization of caller-supplied bytes. -/
public structure ScopeOwners where
  private mk ::
  manifest : Lean.Json
  scopes : Array ByteArray

public def ScopeOwners.check (authority : String) (ranges : Array InvocationRange)
    (json : Lean.Json) : Except String ScopeOwners := do
  let owners : Array ScopeOwner ← (Lean.fromJson? json).mapError (s!"invalid scopeOwners: {·}")
  unless toJson owners == json && !owners.isEmpty do
    throw "expected a nonempty scopeOwners array of project, jobset and authority entries"
  let ordered := owners.qsort fun a b =>
    a.project < b.project || (a.project == b.project && a.jobset < b.jobset)
  let mut previous := none
  let mut scopes := #[]
  for entry in ordered do
    unless !entry.project.trimAscii.isEmpty && !entry.jobset.trimAscii.isEmpty &&
        ranges.any (·.authority == entry.authority) do
      throw "expected nonempty jobset scope and known registry authority in scopeOwners"
    let scope := (entry.project, entry.jobset)
    if previous == some scope then throw "duplicate jobset scope in scopeOwners"
    previous := some scope
    if entry.authority == authority then scopes := scopes.push (toJson scope).compress.toUTF8
  if scopes.isEmpty then throw "no scope assigned to this registry authority"
  return ⟨toJson ordered, scopes⟩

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
  unless policy.ledger.length == 64 &&
      policy.ledger.toList.all ("0123456789abcdef".contains ·) do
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
