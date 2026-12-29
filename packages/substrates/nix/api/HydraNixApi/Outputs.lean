module

-- Consumers compare terminal rows positionally with Batteries `List.all₂`.
public import Batteries.Data.List.Basic
import Batteries.Data.List.Lemmas
public import Std.Data.HashMap.Basic
import Std.Data.HashMap.Lemmas

/-! A typed evaluator report can carry repeated declarations. Selection is
local to a name and requires exactly one entry, even for a floating output. -/

namespace Hydra.Evaluator.Outputs

/-- Joint selections are nonempty and already strictly increasing. -/
public def ordered (names : List String) : Bool :=
  !names.isEmpty && decide (names.IsChain (· < ·))

public theorem ordered_iff (names : List String) :
    ordered names = true ↔ names ≠ [] ∧ names.Pairwise (· < ·) := by
  simp [ordered, List.isChain_iff_pairwise]

/-- All declarations at one name, preserving repetitions. -/
@[expose] public def named (entries : Array (String × α)) (name : String) : List α :=
  (entries.filter (·.1 == name)).toList.map Prod.snd

/-- One prepared interpretation of a table keyed by name. Retain the data,
not just a lookup function (which can be eta-expanded inside a loop). -/
public inductive Table (entries : Array (String × α)) where
  | scan
  | index (groups : Std.HashMap String (List (String × α)))
      (exactRows : ∀ name, groups[name]?.getD [] = entries.toList.filter (·.1 == name))

/-- Preserve order and multiplicity, including identical repetitions. For
few probes or tiny inputs avoid the table altogether. An open-ended reader
does not know the number of later probes. -/
public def prepare (entries : Array (String × α)) (queries : Option Nat) : Table entries :=
  if queries.any (· ≤ 4) || entries.size ≤ 8 then .scan else
  .index (entries.foldr (fun row groups => groups.alter row.1 (some <| row :: ·.getD []))
    (.emptyWithCapacity entries.size)) (by
      intro name
      rw [← Array.foldr_toList]
      induction entries.toList with
      | nil => simp
      | cons row _ ih => by_cases eq : row.1 = name <;> simp [Std.HashMap.getElem?_alter, eq, ih])

variable {entries : Array (String × α)}

@[inline] public def Table.get (t : Table entries) (name : String) : List (String × α) :=
  match t with
  | .scan => (entries.filter (·.1 == name)).toList
  | .index groups _ => groups[name]?.getD []

public theorem Table.get_eq (t : Table entries) :
    t.get = fun name => entries.toList.filter (·.1 == name) := by
  funext name; cases t with
  | scan => exact Array.toList_filter
  | index _ h => exact h name

@[inline] public def Table.named (t : Table entries) (name : String) :
    { paths // paths = named entries name } :=
  ⟨(t.get name).map Prod.snd, by rw [t.get_eq, Outputs.named, Array.toList_filter]⟩

/-- The CLI asks only for the first declaration. Stop early on a scan. -/
@[inline] public def Table.first? (t : Table entries) (name : String) : Option (String × α) :=
  match t with
  | .scan => entries.find? (·.1 == name)
  | .index groups _ => (groups[name]?.getD []).head?

public theorem Table.first?_eq (t : Table entries) :
    t.first? = fun name => entries.find? (·.1 == name) := by
  funext name; cases t with
  | scan => rfl
  | index _ h => rw [first?, h, List.head?_filter, Array.find?_toList]

/-- One declaration of the requested output, with agreement on any literal path.
The optional prepared lookup must agree with the original report at every name. -/
@[expose] public def agrees (outputs : Array (String × Option String)) (name path : String)
    (reported : { paths // paths = named outputs name } := ⟨_, rfl⟩) : Bool :=
  match reported.val with
  | [expected] => expected.all (· == path)
  | _ => false

/-- The literal, if present, must be the realized path. -/
public theorem agrees_iff (outputs : Array (String × Option String)) (name path : String)
    (reported : { paths // paths = named outputs name } := ⟨_, rfl⟩) :
    agrees outputs name path reported = true ↔
      ∃ expected, named outputs name = [expected] ∧ ∀ literal ∈ expected, literal = path := by
  simp only [agrees, reported.property]
  generalize named outputs name = paths
  cases paths with
  | nil => simp
  | cons expected rest => cases rest <;> cases expected <;> simp

end Hydra.Evaluator.Outputs
