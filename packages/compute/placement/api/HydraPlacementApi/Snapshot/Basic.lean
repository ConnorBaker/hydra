module

public import HydraFoundation.Distinct
public import HydraFoundation.WorkKind
public import Std.Data.HashMap.Basic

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

/-- Check keys in encounter order. Store the requested projection for each
unique, nonblank key; use unit when only the keys matter. -/
@[inline, expose] public def requireNames {α β : Type} (kind : String) (rows : Array α)
    (key : α → String) (value : α → β) : Except String (Std.HashMap String β) :=
  -- Preserve Std’s default capacity for small rosters; avoid growth on larger ones.
  rows.foldlM (init := .emptyWithCapacity (max 8 rows.size)) fun seen row => do
    let name := key row
    if name.trimAscii.isEmpty then throw s!"{kind} has a blank identifier"
    let (present, next) := seen.containsThenInsertIfNew name (value row)
    if present then throw s!"duplicate {kind} identifier {repr name}"
    return next

/-- Retain the request index from schema validation for the selected batch. -/
@[expose] public def checkIndex (snapshot : Snapshot) : Except String (Std.HashMap String Request) := do
  if snapshot.id.trimAscii.isEmpty then throw "snapshot identifier is blank"
  let _ ← requireNames "resource" snapshot.resources Resource.name (fun _ => ())
  let requests ← requireNames "request" snapshot.requests Request.id _root_.id
  if let some resource := snapshot.resources.find? (fun r => r.limit < r.held) then
    throw s!"resource {repr resource.name} already holds {resource.held}, above limit {resource.limit}"
  for request in snapshot.requests do
    let _ ← requireNames s!"alternative for request {repr request.id}"
      request.alternatives Alternative.id (fun _ => ())
    for alternative in request.alternatives do
      let label := s!"alternative {repr alternative.id} for request {repr request.id}"
      if alternative.machine.trimAscii.isEmpty then throw s!"{label} has a blank machine"
      if alternative.charges.size != snapshot.resources.size then
        throw s!"{label} supplies {alternative.charges.size} charges for {snapshot.resources.size} resources"
  return requests

@[expose] public def check (snapshot : Snapshot) : Except String Unit :=
  (fun _ => ()) <$> checkIndex snapshot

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

@[expose] public def bounded (s : Snapshot) (xs : Array Selection) : Bool :=
  decide (∀ i : Fin s.resources.size,
    s.resources[i.val].held + xs.foldl (fun n x => n + charge s () (some x) i) 0 ≤ s.resources[i.val].limit)

/-- The schema identifies each request uniquely; still check the complete
alternative, not just its name. The reply need not be in request order. -/
@[expose] public def fitsChecked (s : Snapshot) (p : Plan) {requests : Std.HashMap String Request}
    (_ : s.checkIndex = .ok requests) : Bool :=
  p.selected.allDistinctBy Selection.requestId &&
    (p.selected.all fun x => requests[x.requestId]?.any fun r =>
      r.kind == x.kind && r.alternatives.contains x.alternative) &&
    bounded s p.selected

/-- Validate against the original requests, inspecting each selected request's
alternatives at most once during offer matching. Nonnegative charges make a bound on the total
sufficient for every prefix in the supplied order. -/
@[expose] public def validateFast (s : Snapshot) (p : Plan) : Except String Unit := do
  match schema : checkIndex s with
  | .error e => throw e
  | .ok _ =>
    if p.snapshotId != s.id then
      throw s!"plan snapshot {repr p.snapshotId} differs from {repr s.id}"
    unless fitsChecked s p schema do
      throw "plan must select exact offered alternatives at most once per request and fit the resource limits"

-- Plan from the same ordered offers as Placement.planFrom. Retain the
-- dimension totals after each success instead of summing all prior charges
-- for every candidate. The schema has already ruled out duplicate requests.
public abbrev Loads (s : Snapshot) := Vector Nat s.resources.size

@[expose] public def addLoad (s : Snapshot) (loads : Loads s) (x : Selection) : Loads s :=
  Vector.ofFn fun i => loads[i.val] + charge s () (some x) i

@[expose] public def canPlace (s : Snapshot) (loads : Loads s) (x : Selection) : Bool :=
  decide (∀ i : Fin s.resources.size, loads[i.val] + charge s () (some x) i ≤ limit s () i)

@[expose] public def pick (s : Snapshot) (loads : Loads s) (r : Request) : Option Alternative :=
  r.alternatives.find? fun a => canPlace s loads ⟨r.id, r.kind, a⟩

/-- Process one checked request, retaining the previous totals and choices on a miss. -/
@[inline, expose] public def place (s : Snapshot) (acc : Loads s × Array Selection) (r : Request) :
    Loads s × Array Selection :=
  match pick s acc.1 r with
  | none => acc
  | some a =>
    let x : Selection := ⟨r.id, r.kind, a⟩
    (addLoad s acc.1 x, acc.2.push x)

/-- Greedy planner with a running total per resource. Both requests and
alternatives retain the caller's order. -/
@[expose] public def planFast (s : Snapshot) : Except String Plan := do
  check s
  let loads : Loads s := Vector.ofFn fun i => s.resources[i.val].held
  return ⟨s.id, (s.requests.foldl (place s) (loads, #[])).2⟩

end Snapshot
end Hydra.Scheduler
