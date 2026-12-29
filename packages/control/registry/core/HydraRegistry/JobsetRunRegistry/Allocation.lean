module

public import Lean.Data.Json
public import HydraAuthority.InvocationNamespace
public import HydraFoundation.Config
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

private def checkedFields (authority : String) (ranges : Array InvocationRange) :
    Except String (Nat × Nat × ByteArray) :=
  if ¬ Separate ranges then .error "duplicate registry authorities or overlapping invocation ranges"
  else if !ranges.all (fun entry => !entry.authority.trimAscii.isEmpty && entry.authority.utf8ByteSize ≤ 1024 &&
      0 < entry.first && entry.first ≤ entry.last && entry.last ≤ maxSignedInvocation) then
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
  iterate 3 split at checked <;> try contradiction
  rename_i selected found
  obtain ⟨i, bound, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_of_find?_eq_some found)
  simp only [Except.ok.injEq, Prod.mk.injEq] at checked
  have identified := Array.find?_some found
  exact ⟨⟨i, bound⟩, eq_of_beq identified, checked.1.symm, checked.2.1.symm⟩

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
    have fields := fields_of_reserve checked
    simp only [checkedFields, denied, not_false_eq_true, ↓reduceIte] at fields
    contradiction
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

private def ScopeOwner.route (entry : ScopeOwner) : ByteArray × String :=
  ((toJson (entry.project, entry.jobset)).compress.toUTF8, entry.authority)

/-- Every listener selects a name from one canonical typed plan. Cache
the exact route keys once at startup without introducing another policy. -/
public structure ScopeOwners where
  private mk ::
  authority : String
  plan : Array ScopeOwner
  private routes : Array (ByteArray × String)
  private exactRoutes : routes = plan.map ScopeOwner.route

/-- The complete protected map, independent of the selected registry name. -/
public def ScopeOwners.manifest (owners : ScopeOwners) : Lean.Json := toJson owners.plan

/-- Candidate keys for the startup probe. -/
public def ScopeOwners.scopes (owners : ScopeOwners) : Array ByteArray :=
  owners.routes.filterMap fun (scope, name) => if name == owners.authority then some scope else none

/-- Select by exact encoded scope. Never normalize an incoming byte string. -/
public def ScopeOwners.allows (owners : ScopeOwners) (scope : ByteArray) : Bool :=
  (owners.routes.find? (·.1 == scope)).map Prod.snd == some owners.authority

/-- Every allowed key is the encoding of a listed scope for this registry. -/
public theorem ScopeOwners.bound {owners : ScopeOwners} {scope : ByteArray}
    (allowed : owners.allows scope) :
    ∃ entry ∈ owners.plan, (toJson (entry.project, entry.jobset)).compress.toUTF8 = scope ∧
      entry.authority = owners.authority := by
  unfold allows at allowed
  rw [owners.exactRoutes] at allowed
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
  unfold allows at a b
  rw [left.exactRoutes, common, ← right.exactRoutes] at a
  exact Option.some.inj ((eq_of_beq a).symm.trans (eq_of_beq b))

private def checkedPlan (ranges : Array InvocationRange) (json : Lean.Json) : Except String (Array ScopeOwner) := do
  let owners : Array ScopeOwner ← (Lean.fromJson? json).mapError (s!"invalid scopeOwners: {·}")
  unless toJson owners == json && !owners.isEmpty do
    throw "expected a nonempty scopeOwners array of project, jobset and authority entries"
  let ordered := owners.qsort fun a b =>
    a.project < b.project || (a.project == b.project && a.jobset < b.jobset)
  let mut previous := none
  for entry in ordered do
    unless !entry.project.trimAscii.isEmpty && !entry.jobset.trimAscii.isEmpty &&
        ranges.any (·.authority == entry.authority) do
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
    let owners : ScopeOwners := ⟨authority, plan, plan.map ScopeOwner.route, rfl⟩
    if owners.scopes.isEmpty then .error "no scope assigned to this registry authority" else .ok owners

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
