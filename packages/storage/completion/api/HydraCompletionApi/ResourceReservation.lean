module

public import HydraCompletionApi.Reserved
public import HydraFoundation.Distinct

/-! A named-capacity authority binds each grant to its exact demand and work.
The current capacity observation informs planning. Every fresh grant still
checks all dimensions at its committing authority. -/

namespace Hydra.Completion.ResourceReservation

/-- A limit on one named resource in this scope. -/
public structure Limit where
  /-- The stable resource identifier. -/
  name : String
  /-- The maximum simultaneous charge. -/
  maximum : Nat
  deriving DecidableEq

/-- An allocation's demand in one named resource. -/
public structure Charge where
  /-- The resource that receives this demand. -/
  name : String
  /-- The exact nonnegative number of units requested. -/
  units : Nat
  deriving DecidableEq

private theorem string_lt_trans {a b c : String} (hab : a < b) (hbc : b < c) : a < c :=
  List.lt_trans hab hbc

private theorem string_lt_irrefl (a : String) : ¬ (a < a) :=
  List.lt_irrefl _

private theorem string_ne_of_lt {a b : String} (h : a < b) : a ≠ b := by
  intro heq; subst heq; exact string_lt_irrefl _ h

private theorem string_ne_of_gt {a b : String} (h : a < b) : b ≠ a :=
  Ne.symm (string_ne_of_lt h)

private def checkNonblank {α : Type} (key : α → String) (xs : Array α) :
    Option (PLift (∀ x ∈ xs, (!((key x).trimAscii.isEmpty)) = true)) :=
  if h : ∀ x ∈ xs, (!((key x).trimAscii.isEmpty)) = true then some ⟨h⟩ else none

/-- Canonical, strictly name-sorted, nonblank resource limits. -/
public structure CanonicalLimits where
  private mk ::
  /-- Strictly name-sorted resource limit entries. -/
  inner : StrictSortedBy (fun l : Limit => l.name)
  /-- Every resource name is nonblank after ASCII trimming. -/
  nonblank : ∀ l ∈ inner.entries, (!l.name.trimAscii.isEmpty) = true
  deriving DecidableEq

/-- Resource limits in strictly ascending resource-name order. -/
@[expose] public def CanonicalLimits.entries (limits : CanonicalLimits) : Array Limit :=
  limits.inner.entries

/-- Strict ascending order of resource names (implies uniqueness). -/
public theorem CanonicalLimits.sorted (limits : CanonicalLimits) :
    limits.entries.toList.Pairwise (fun a b => a.name < b.name) :=
  limits.inner.sorted

/-- Canonical, strictly name-sorted, nonblank resource charges. -/
public structure CanonicalCharges where
  private mk ::
  /-- Strictly name-sorted resource charge entries. -/
  inner : StrictSortedBy (fun c : Charge => c.name)
  /-- Every resource name is nonblank after ASCII trimming. -/
  nonblank : ∀ c ∈ inner.entries, (!c.name.trimAscii.isEmpty) = true
  deriving DecidableEq

/-- Resource charges in strictly ascending resource-name order. -/
@[expose] public def CanonicalCharges.entries (charges : CanonicalCharges) : Array Charge :=
  charges.inner.entries

/-- Strict ascending order of resource names (implies uniqueness). -/
public theorem CanonicalCharges.sorted (charges : CanonicalCharges) :
    charges.entries.toList.Pairwise (fun a b => a.name < b.name) :=
  charges.inner.sorted

/-- Sort and validate resource limits into canonical form. Rejects blank or
duplicate resource names. -/
public def CanonicalLimits.ofArray (raw : Array Limit) : Except String CanonicalLimits := do
  let inner ← StrictSortedBy.ofArray (fun l : Limit => l.name) string_lt_trans string_lt_irrefl
    "resource limits require distinct names" raw
  match checkNonblank (·.name) inner.entries with
  | none => .error "resource limits require nonblank names"
  | some ⟨hnonblank⟩ => .ok ⟨inner, hnonblank⟩

/-- Sort and validate resource charges into canonical form. Rejects blank or
duplicate resource names. -/
public def CanonicalCharges.ofArray (raw : Array Charge) : Except String CanonicalCharges := do
  let inner ← StrictSortedBy.ofArray (fun c : Charge => c.name) string_lt_trans string_lt_irrefl
    "resource demand requires distinct names" raw
  match checkNonblank (·.name) inner.entries with
  | none => .error "resource demand requires nonblank names"
  | some ⟨hnonblank⟩ => .ok ⟨inner, hnonblank⟩

/-- Strict sorting implies all resource limits have distinct names. -/
public theorem CanonicalLimits.names_nodup (limits : CanonicalLimits) :
    (limits.entries.toList.map (·.name)).Nodup :=
  limits.inner.keys_nodup string_lt_irrefl

/-- Strict sorting implies all resource limit entries are distinct. -/
public theorem CanonicalLimits.nodup (limits : CanonicalLimits) :
    limits.entries.toList.Nodup :=
  limits.inner.nodup string_lt_irrefl

/-- Strict sorting implies all resource charges have distinct names. -/
public theorem CanonicalCharges.names_nodup (charges : CanonicalCharges) :
    (charges.entries.toList.map (·.name)).Nodup :=
  charges.inner.keys_nodup string_lt_irrefl

/-- Strict sorting implies all resource charge entries are distinct. -/
public theorem CanonicalCharges.nodup (charges : CanonicalCharges) :
    charges.entries.toList.Nodup :=
  charges.inner.nodup string_lt_irrefl

private def alignGo : List Limit → List Charge → Array (Option Nat) →
    Except String (Array (Option Nat))
  | [], [], acc => .ok acc
  | [], _ :: _, _ => .error "resource demand references unconfigured resource"
  | _ :: ls, [], acc => alignGo ls [] (acc.push none)
  | l :: ls, c :: cs, acc =>
    if l.name < c.name then alignGo ls (c :: cs) (acc.push none)
    else if l.name == c.name then alignGo ls cs (acc.push (some c.units))
    else .error "resource demand references unconfigured resource"

private theorem alignGo_size (ls : List Limit) (cs : List Charge) (acc : Array (Option Nat))
    {out : Array (Option Nat)} (h : alignGo ls cs acc = .ok out) :
    out.size = acc.size + ls.length := by
  induction ls generalizing cs acc with
  | nil =>
    cases cs with
    | nil =>
      simp [alignGo] at h
      subst h
      simp
    | cons _ _ => simp [alignGo] at h
  | cons l ls ih =>
    cases cs with
    | nil =>
      simp only [alignGo] at h
      have := ih [] (acc.push none) h
      simp only [Array.size_push, List.length_cons] at this ⊢
      omega
    | cons c cs =>
      simp only [alignGo] at h
      split at h
      · have := ih (c :: cs) (acc.push none) h
        simp only [Array.size_push, List.length_cons] at this ⊢
        omega
      · split at h
        · have := ih cs (acc.push (some c.units)) h
          simp only [Array.size_push, List.length_cons] at this ⊢
          omega
        · simp at h

/-- Linear-time `O(|limits| + |charges|)` merge-walk aligning canonical charges
to canonical limits. Missing resources produce `none` (distinct from `some 0`).
Returns an error if any charge references a resource absent from `limits`. -/
public def CanonicalCharges.alignTo (charges : CanonicalCharges) (limits : CanonicalLimits) :
    Except String { out : Array (Option Nat) // out.size = limits.entries.size } :=
  match h : alignGo limits.entries.toList charges.entries.toList
      (Array.emptyWithCapacity limits.entries.size) with
  | .error msg => .error msg
  | .ok out =>
    .ok ⟨out, by
      have hsz := alignGo_size limits.entries.toList charges.entries.toList
        (Array.emptyWithCapacity limits.entries.size) h
      simpa using hsz⟩

/-- `alignTo` always produces one slot per configured limit. -/
public theorem CanonicalCharges.alignTo_size (charges : CanonicalCharges) (limits : CanonicalLimits)
    {out : { arr : Array (Option Nat) // arr.size = limits.entries.size }}
    (_h : charges.alignTo limits = .ok out) :
    out.val.size = limits.entries.size :=
  out.property

private theorem find?_eq_none_of_lt {l : Limit} {cs : List Charge}
    (hsorted : cs.Pairwise (fun a b => a.name < b.name))
    (hlt : ∀ c ∈ cs, l.name < c.name) :
    cs.find? (fun c => c.name == l.name) = none := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hlc : l.name < c.name := hlt c (List.mem_cons_self ..)
    have hne : (c.name == l.name) = false := beq_false_of_ne (string_ne_of_gt hlc)
    simp only [List.find?_cons, hne]
    exact ih (List.pairwise_cons.mp hsorted).2 (fun x hx => hlt x (List.mem_cons_of_mem c hx))

private theorem alignGo_spec (ls : List Limit) (cs : List Charge) (acc : Array (Option Nat))
    (hls : ls.Pairwise (fun a b => a.name < b.name))
    (hcs : cs.Pairwise (fun a b => a.name < b.name))
    {out : Array (Option Nat)} (h : alignGo ls cs acc = .ok out) :
    out.toList = acc.toList ++ ls.map (fun l => (cs.find? (fun c => c.name == l.name)).map (·.units)) ∧
      ∀ c ∈ cs, ∃ l ∈ ls, l.name = c.name := by
  induction ls generalizing cs acc with
  | nil =>
    cases cs with
    | nil =>
      simp [alignGo] at h
      subst h
      simp
    | cons _ _ => simp [alignGo] at h
  | cons l ls ih =>
    have hls_head := (List.pairwise_cons.mp hls).1
    have hls_tail := (List.pairwise_cons.mp hls).2
    cases cs with
    | nil =>
      simp only [alignGo] at h
      obtain ⟨hlist, hmem⟩ := ih [] (acc.push none) hls_tail .nil h
      refine ⟨?_, fun _ hc => nomatch hc⟩
      simpa [Array.toList_push, List.append_assoc] using hlist
    | cons c cs =>
      have hcs_head := (List.pairwise_cons.mp hcs).1
      have hcs_tail := (List.pairwise_cons.mp hcs).2
      simp only [alignGo] at h
      by_cases hlt : l.name < c.name
      · rw [ite_eq_left hlt] at h
        obtain ⟨hlist, hmem⟩ := ih (c :: cs) (acc.push none) hls_tail hcs h
        have hfind : (c :: cs).find? (fun x => x.name == l.name) = none :=
          find?_eq_none_of_lt hcs fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hxt
            · exact hlt
            · exact string_lt_trans hlt (hcs_head x hxt)
        refine ⟨?_, fun x hx => ?_⟩
        · simp only [Array.toList_push, List.append_assoc, List.singleton_append] at hlist
          simp only [List.map_cons, hfind, Option.map_none, hlist]
        · obtain ⟨l', hl', heq⟩ := hmem x hx
          exact ⟨l', List.mem_cons_of_mem l hl', heq⟩
      · rw [ite_eq_right hlt] at h
        by_cases heq : l.name == c.name
        · rw [ite_eq_left heq] at h
          have hname : l.name = c.name := eq_of_beq heq
          obtain ⟨hlist, hmem⟩ := ih cs (acc.push (some c.units)) hls_tail hcs_tail h
          have htail_none : ∀ l' ∈ ls,
              (c :: cs).find? (fun x => x.name == l'.name) =
                cs.find? (fun x => x.name == l'.name) := by
            intro l' hl'
            have hlt' : c.name < l'.name := hname ▸ hls_head l' hl'
            have hne' : (c.name == l'.name) = false := beq_false_of_ne (string_ne_of_lt hlt')
            simp only [List.find?_cons, hne']
          refine ⟨?_, fun x hx => ?_⟩
          · simp only [Array.toList_push, List.append_assoc, List.singleton_append] at hlist
            rw [List.map_cons]
            have hhead : ((c :: cs).find? (fun x => x.name == l.name)).map (·.units) = some c.units := by
              simp [beq_iff_eq.mpr hname.symm]
            rw [hhead]
            have hmap : ls.map (fun l' => ((c :: cs).find? (fun x => x.name == l'.name)).map (·.units)) =
                ls.map (fun l' => (cs.find? (fun x => x.name == l'.name)).map (·.units)) :=
              List.map_congr_left fun l' hl' => by rw [htail_none l' hl']
            rw [hmap, hlist]
          · rcases List.mem_cons.mp hx with rfl | hxt
            · exact ⟨l, List.mem_cons_self .., hname⟩
            · obtain ⟨l', hl', heq'⟩ := hmem x hxt
              exact ⟨l', List.mem_cons_of_mem l hl', heq'⟩
        · rw [ite_eq_right heq] at h
          simp at h

/-- Soundness specification for `CanonicalCharges.alignTo`: the returned array
matches a name-keyed lookup over `charges` for every limit in `limits`, and
every charge names a configured limit. -/
public theorem CanonicalCharges.alignTo_spec (charges : CanonicalCharges) (limits : CanonicalLimits)
    {out : { arr : Array (Option Nat) // arr.size = limits.entries.size }}
    (h : charges.alignTo limits = .ok out) :
    out.val.toList = limits.entries.toList.map
        (fun l => (charges.entries.toList.find? (fun c => c.name == l.name)).map (·.units)) ∧
      ∀ c ∈ charges.entries.toList, ∃ l ∈ limits.entries.toList, l.name = c.name := by
  unfold CanonicalCharges.alignTo at h
  split at h
  · simp at h
  · rename_i arr hgo
    simp only [Except.ok.injEq] at h
    subst h
    have := alignGo_spec limits.entries.toList charges.entries.toList
      (Array.emptyWithCapacity limits.entries.size) limits.sorted charges.sorted hgo
    simpa using this

/-- The named capacity and currently charged load in an authority observation. -/
public structure Load where
  /-- The resource observed by the writer. -/
  name : String
  /-- Its configured capacity. -/
  limit : Nat
  /-- The combined charge from all its unsettled allocations. -/
  held : Nat
  deriving DecidableEq, Repr

/-- The exact work and named resource demands bound by one grant operation. -/
public structure Binding where
  /-- The original work descriptor consumed by the dispatch adapter. -/
  work : String
  /-- The resource demand, independent of the supplied row order. -/
  demand : Array Charge
  deriving DecidableEq

/-- One authority for a shared set of named capacities, parameterized over the
effect monad `m` and the five type parameters of `ReservedStoreM`. -/
public structure StoreM (m : Type → Type) (OperationId : Type := UInt64)
    (Claimant : Type := UInt64) (Descriptor : Type := String)
    (Decision : Type := Outcome) (Read : Type := Observation) where
  /-- Exact grant, dispatch, and settlement operations. Grant descriptors
  bind the work and demand. Each fresh grant checks all limits at commit. -/
  authority : ReservedStoreM m OperationId Claimant Descriptor Decision Read
  /-- Every configured resource and its charged load from one committed read. -/
  capacity : m (Array Load)
  /-- Observe the generation's winning assignment and original work only
  while the supplied exact grant is still charged. This single snapshot
  includes a winner that has already resolved or settled. A missing result
  conveys no evidence of replacement or permission to act. -/
  winnerWhileHeld : Key → GrantRecovery.Dispatch OperationId Claimant Descriptor →
    m (Option (GrantRecovery.Dispatch OperationId Claimant Descriptor))

/-- IO-specialized named-capacity store over any `ReservedStore` decision/read pair. -/
public abbrev StoreWith (OperationId : Type := UInt64) (Claimant : Type := UInt64)
    (Descriptor : Type := String) (Decision : Type := Outcome) (Read : Type := Observation) :=
  StoreM IO OperationId Claimant Descriptor Decision Read

/-- Default status-only named-capacity store. -/
public abbrev Store := StoreWith

/-- Named-capacity store retaining exact success evidence references. -/
public abbrev EvidenceStore (OperationId : Type := UInt64) (Claimant : Type := UInt64)
    (Descriptor : Type := String) (Reference : Type := ByteArray) :=
  StoreWith OperationId Claimant Descriptor (Evidenced.Decision Reference)
    (Evidenced.Observation Reference)

end Hydra.Completion.ResourceReservation
