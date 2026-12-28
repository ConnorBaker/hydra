module

public import HydraFoundation.Distinct
public import HydraFoundation.WorkKind
public import Std.Data.HashSet.Basic

/-! Plan both evaluation and realization requests from one supplied observation.
The caller supplies ordered eligible alternatives and the load still charged
to each declared resource. The snapshot identity correlates the reply with
that observation. Its coherence and the continued eligibility of the work
belong to the caller. A plan must be rechecked by the reservation authority
before dispatch. -/

namespace Hydra.Scheduler
namespace Snapshot

/-- One dimension of the shared resource accounting in this snapshot. -/
public structure Resource where
  /-- The identifier of this resource dimension in the snapshot. -/
  name : String
  /-- The maximum aggregate charge on this resource. -/
  limit : Nat
  /-- All load counted by the policy, including unsettled superseded work. -/
  held : Nat
  deriving DecidableEq, Repr

/-- Evaluation and realization use the same placement rule. -/
public abbrev Kind := Hydra.WorkKind

/-- An eligible option offered by the caller for one request. -/
public structure Alternative where
  /-- This alternative's identity within its request. -/
  id : String
  /-- The machine named by the offered placement. -/
  machine : String
  /-- The charges in the snapshot's resource order, including explicit zeroes. -/
  charges : Array Nat
  deriving DecidableEq, Repr

/-- An identified request and its ordered eligible alternatives. -/
public structure Request where
  /-- The logical work identity within this snapshot. -/
  id : String
  /-- The kind of work to place. -/
  kind : Kind
  /-- The caller's ranked, compatible placements for this work. -/
  alternatives : Array Alternative
  deriving DecidableEq, Repr

end Snapshot

/-- The caller's finite observation and candidate order. -/
public structure Snapshot where
  /-- An opaque correlation identity supplied by the caller. -/
  id : String
  /-- Resource dimensions in charge-vector order. -/
  resources : Array Snapshot.Resource
  /-- Offered requests in the order chosen by the caller. -/
  requests : Array Snapshot.Request
  deriving DecidableEq, Repr

namespace Snapshot

/-- A selection preserves the complete offer and its request attribution. -/
public structure Selection where
  /-- The offered request receiving this placement. -/
  requestId : String
  /-- The offered kind of the selected request. -/
  kind : Kind
  /-- The exact alternative selected from that request. -/
  alternative : Alternative
  deriving DecidableEq, Repr

/-- The ordered selections made against the named observation. -/
public structure Plan where
  /-- The correlation identity of the input snapshot. -/
  snapshotId : String
  /-- The selections in the order checked against accumulated capacity. -/
  selected : Array Selection
  deriving DecidableEq, Repr

/-- Look up the original requests of a selected batch without assuming the
planner preserved request order. Reuse this value across all reply pages. -/
@[inline, expose] public def requestLookup (s : Snapshot) (count : Nat) : Array.KeyLookup String Request :=
  s.requests.lookupByKey Request.id count

@[expose] public def requireNames (kind : String) (values : Array String) : Except String Unit := do
  let mut seen : Std.HashSet String := ∅
  for value in values do
    if value.trimAscii.isEmpty then throw s!"{kind} has a blank identifier"
    let (present, next) := seen.containsThenInsert value
    if present then throw s!"duplicate {kind} identifier {repr value}"
    seen := next

@[expose] public def check (snapshot : Snapshot) : Except String Unit := do
  if snapshot.id.trimAscii.isEmpty then throw "snapshot identifier is blank"
  requireNames "resource" (snapshot.resources.map (·.name))
  requireNames "request" (snapshot.requests.map (·.id))
  for resource in snapshot.resources do
    if resource.limit < resource.held then
      throw s!"resource {repr resource.name} already holds {resource.held}, above limit {resource.limit}"
  for request in snapshot.requests do
    requireNames s!"alternative for request {repr request.id}" (request.alternatives.map (·.id))
    for alternative in request.alternatives do
      let label := s!"alternative {repr alternative.id} for request {repr request.id}"
      if alternative.machine.trimAscii.isEmpty then throw s!"{label} has a blank machine"
      if alternative.charges.size != snapshot.resources.size then
        throw s!"{label} supplies {alternative.charges.size} charges for {snapshot.resources.size} resources"

-- One initial allocation represents the observed baseline vector.
public abbrev Allocation := Option Selection

@[expose] public def limit (snapshot : Snapshot) (_ : Unit) (dimension : Fin snapshot.resources.size) : Nat :=
  snapshot.resources[dimension.val].limit

@[expose] public def charge (snapshot : Snapshot) (_ : Unit) (allocation : Allocation)
    (dimension : Fin snapshot.resources.size) : Nat :=
  let resource := snapshot.resources[dimension.val]
  match allocation with
  | none => resource.held
  | some selection => selection.alternative.charges[dimension.val]?.getD (resource.limit + 1)

-- Exact equality includes kind, machine and charges. The two identifiers
-- select a bucket, and a hash collision cannot certify membership.
public instance : Hashable Selection := ⟨fun s => hash (s.requestId, s.alternative.id)⟩

@[expose] public def offers (s : Snapshot) : Std.HashSet Selection :=
  Std.HashSet.ofList (s.requests.toList.flatMap fun r =>
    r.alternatives.toList.map fun a => ⟨r.id, r.kind, a⟩)

@[expose] public def bounded (s : Snapshot) (xs : List Selection) : Bool :=
  (List.finRange s.resources.size).all fun i =>
    decide (s.resources[i.val].held +
      (xs.map fun x => charge s () (some x) i).sum ≤ s.resources[i.val].limit)

@[expose] public def fits (s : Snapshot) (p : Plan) : Bool :=
  let xs := p.selected.toList
  (xs.map Selection.requestId).allDistinct &&
    (xs.isEmpty || xs.all (offers s).contains) && bounded s xs

/-- Validate with an index of exact offers and one total per resource.
Every selected charge is nonnegative, so bounding the entire list also
bounds every prefix in the supplied order. -/
@[expose] public def validateFast (s : Snapshot) (p : Plan) : Except String Unit := do
  check s
  if p.snapshotId != s.id then
    throw s!"plan snapshot {repr p.snapshotId} differs from {repr s.id}"
  unless fits s p do
    throw "plan must select exact offered alternatives at most once per request and fit the resource limits"

-- Plan from the same ordered offers as Placement.planFrom. Retain the
-- dimension totals after each success instead of summing all prior charges
-- for every candidate. A rejected offer leaves both indices untouched.
public abbrev Loads (s : Snapshot) := Vector Nat s.resources.size

@[expose] public def addLoad (s : Snapshot) (loads : Loads s) (x : Selection) : Loads s :=
  Vector.ofFn fun i => loads[i.val] + charge s () (some x) i

@[expose] public def canPlace (s : Snapshot) (loads : Loads s) (x : Selection) : Bool :=
  decide (∀ i : Fin s.resources.size, loads[i.val] + charge s () (some x) i ≤ limit s () i)

@[expose] public def pick (s : Snapshot) (loads : Loads s) (r : Request) : Option Alternative :=
  r.alternatives.toList.find? fun a => canPlace s loads ⟨r.id, r.kind, a⟩

@[expose] public def scan (s : Snapshot) (loads : Loads s) (seen : Std.HashSet String)
    (out : Array Selection) : List Request → Array Selection
  | [] => out
  | r :: rs =>
    if r.id ∈ seen then scan s loads seen out rs
    else
      match pick s loads r with
      | none => scan s loads seen out rs
      | some a =>
        let x : Selection := ⟨r.id, r.kind, a⟩
        scan s (addLoad s loads x) (seen.insert r.id) (out.push x) rs

/-- Greedy planner with a running total per resource and an index of selected
request identifiers. Both requests and alternatives retain the caller's order. -/
@[expose] public def planFast (s : Snapshot) : Except String Plan := do
  check s
  let loads : Loads s := Vector.ofFn fun i => s.resources[i.val].held
  return ⟨s.id, scan s loads ∅ #[] s.requests.toList⟩

end Snapshot
end Hydra.Scheduler
