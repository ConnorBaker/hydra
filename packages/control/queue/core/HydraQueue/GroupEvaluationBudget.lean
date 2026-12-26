module

public import HydraCompletionApi.ResourceReservation
public import HydraCompletionApi.ResourceReservation.Json
public import Lean.Data.Json

/-! Pure durable group-evaluation admission budget shared across independent
jobset lanes. Keeps per-source ledger attribution and invocation ranges
disjoint while enforcing one group-wide resource bound and optional per-lane
fairness cap.

An atomic takeover (`beginSwap` → local single-tx exchange → `completeSwap`)
charges `max(demand(predecessor), demand(successor))` once across the swapping
pair so an exchange can proceed even at full saturation without exceeding the
configured group bound. Ordinary concurrent predecessor + successor holds
(`swappingFrom = none`) both count toward `effectiveDemand`. -/

public section

namespace Hydra.Controller.GroupEvaluationBudget

open Lean (FromJson ToJson)
open Hydra.Completion.ResourceReservation (Charge Limit)

/-- Opt-in shared evaluation capacity policy persisted on the managed DB. -/
structure Policy where
  /-- Logical pool identifier shared by every enrolled lane. -/
  pool : String
  /-- Global simultaneous limits across all enrolled jobset lanes. -/
  resourceLimits : Array Limit
  /-- Optional cap on simultaneous held grants from any single lane. -/
  maxPerLane : Option Nat := none
  deriving BEq, DecidableEq, FromJson, ToJson

/-- Canonicalize resource limits by sorting by resource name. -/
def Policy.canonicalLimits (p : Policy) : Array Limit :=
  p.resourceLimits.qsort (fun a b => a.name < b.name)

/-- Compare two policies up to limit ordering. -/
def Policy.equiv (a b : Policy) : Bool :=
  a.pool == b.pool && a.maxPerLane == b.maxPerLane && a.canonicalLimits == b.canonicalLimits

/-- Globally unique grant identity attributed to its source ledger history. -/
structure GrantId where
  /-- Hex-encoded ledger lineage UUID owning this grant. -/
  ledgerHistory : String
  /-- Request ID on that ledger. -/
  request : UInt64
  /-- Generation on that ledger. -/
  generation : UInt64
  /-- Operation ID on that ledger. -/
  operation : UInt64
  deriving BEq, DecidableEq, Hashable, FromJson, ToJson

/-- Source attribution and disjoint invocation range for one enrolled lane. -/
structure LaneSpec where
  /-- Project owning this lane. -/
  project : String
  /-- Jobset name owning this lane. -/
  jobset : String
  /-- Distinct evaluator ledger history UUID (hex). -/
  ledgerHistory : String
  /-- Distinct evaluator evaluation origin identifier (hex). -/
  evaluationOrigin : String
  /-- Inclusive lower bound of this lane's invocation range. -/
  firstInvocation : UInt64
  /-- Inclusive upper bound of this lane's invocation range. -/
  lastInvocation : UInt64
  deriving BEq, DecidableEq, FromJson, ToJson

/-- One charged (or recently released) grant tracked by the group budget. -/
structure HoldEntry where
  /-- Source-attributed grant identity. -/
  id : GrantId
  /-- Assignment number (`0` for primary, `1` for successor). -/
  assignment : Nat
  /-- Evaluator claimant charged on the source ledger. -/
  claimant : UInt64
  /-- Resource units charged for this grant. -/
  demand : Array Charge
  /-- Whether this hold is currently charged against the group budget. -/
  held : Bool
  /-- When `some predOp`, this entry is staged for an atomic takeover swap
  replacing the held grant `(id.ledgerHistory, id.request, id.generation, predOp)`. -/
  swappingFrom : Option UInt64 := none
  /-- Caller-scoped lease tokens keeping a staged takeover swap protected while
  multiple concurrent callers share it. Empty once settled or released. -/
  stageTokens : Array String := #[]
  deriving BEq, DecidableEq

instance : ToJson HoldEntry where
  toJson e :=
    let base := [
      ("id", Lean.toJson e.id),
      ("assignment", Lean.toJson e.assignment),
      ("claimant", Lean.toJson e.claimant),
      ("demand", Lean.toJson e.demand),
      ("held", Lean.toJson e.held),
      ("swappingFrom", Lean.toJson e.swappingFrom)
    ]
    let fields := if e.stageTokens.isEmpty then base else base ++ [("stageTokens", Lean.toJson e.stageTokens)]
    Lean.Json.mkObj fields

instance : FromJson HoldEntry where
  fromJson? j := do
    let id ← j.getObjValAs? GrantId "id"
    let assignment ← j.getObjValAs? Nat "assignment"
    let claimant ← j.getObjValAs? UInt64 "claimant"
    let demand ← j.getObjValAs? (Array Charge) "demand"
    let held ← j.getObjValAs? Bool "held"
    let swappingFrom ← match j.getObjVal? "swappingFrom" with
      | .error _ | .ok .null => pure none
      | .ok v => some <$> Lean.fromJson? (α := UInt64) v
    let stageTokens ← match j.getObjVal? "stageTokens" with
      | .error _ | .ok .null => pure #[]
      | .ok v => Lean.fromJson? (α := Array String) v
    pure ⟨id, assignment, claimant, demand, held, swappingFrom, stageTokens⟩

/-- Pure group-budget state across all enrolled lanes. -/
structure State where
  /-- Immutable pool name, global limits, and optional fairness cap. -/
  policy : Policy
  /-- Enrolled jobset lanes sharing this budget. -/
  lanes : Array LaneSpec
  /-- Tracked grant holds across all enrolled lanes. -/
  grants : Array HoldEntry
  deriving BEq, DecidableEq, FromJson, ToJson

/-- Per-lane summary exposed by operator inspection. -/
structure LaneObservation where
  project : String
  jobset : String
  ledgerHistory : String
  heldCount : Nat
  usedUnits : Array Charge
  queuedRegistrations : Option Nat
  deriving BEq, DecidableEq

instance : ToJson LaneObservation where
  toJson o := Lean.Json.mkObj [
    ("project", Lean.toJson o.project),
    ("jobset", Lean.toJson o.jobset),
    ("ledgerHistory", Lean.toJson o.ledgerHistory),
    ("heldCount", Lean.toJson o.heldCount),
    ("usedUnits", Lean.toJson o.usedUnits),
    ("queuedRegistrations", match o.queuedRegistrations with
      | some n => Lean.toJson n
      | none => Lean.Json.null)
  ]

instance : FromJson LaneObservation where
  fromJson? j := do
    let project ← j.getObjValAs? String "project"
    let jobset ← j.getObjValAs? String "jobset"
    let ledgerHistory ← j.getObjValAs? String "ledgerHistory"
    let heldCount ← j.getObjValAs? Nat "heldCount"
    let usedUnits ← j.getObjValAs? (Array Charge) "usedUnits"
    let queuedVal ← j.getObjVal? "queuedRegistrations"
    let queuedRegistrations ← match queuedVal with
      | .null => pure none
      | v => some <$> Lean.fromJson? (α := Nat) v
    pure ⟨project, jobset, ledgerHistory, heldCount, usedUnits, queuedRegistrations⟩

/-- Complete operator inspection snapshot of a shared evaluation budget. -/
structure Snapshot where
  pool : String
  resourceLimits : Array Limit
  maxPerLane : Option Nat
  usedUnits : Array Charge
  availableUnits : Array Charge
  enrolledLanes : Array LaneObservation
  heldGrants : Array HoldEntry
  deriving BEq, DecidableEq, FromJson, ToJson

/-- Lookup the units demanded for resource `name` in a charge vector. -/
def chargeFor (demand : Array Charge) (name : String) : Nat :=
  demand.foldl (fun acc c => if c.name == name then acc + c.units else acc) 0

/-- Find a tracked grant entry by `GrantId`. -/
def State.findGrant? (s : State) (id : GrantId) : Option HoldEntry :=
  s.grants.find? (·.id == id)

/-- Predecessor `GrantId` referenced by a staged takeover swap entry. -/
def HoldEntry.predId? (e : HoldEntry) : Option GrantId :=
  e.swappingFrom.map fun predOp => { e.id with operation := predOp }

/-- True iff `e` is actively held and currently staged as an atomic takeover
swap replacing a predecessor grant that is also currently held in `grants`. -/
def isActiveSwapPair (grants : Array HoldEntry) (e : HoldEntry) : Bool :=
  match e.predId? with
  | none => false
  | some pred => e.held && grants.any fun p => p.id == pred && p.held

/-- True iff `pred` is currently covered by some active held takeover swap entry
in `grants` (so its demand is folded into `max(pred, succ)` on the swap entry). -/
def isSupersededBySwap (grants : Array HoldEntry) (pred : HoldEntry) : Bool :=
  pred.held && grants.any fun s => s.held && s.predId? == some pred.id

/-- True iff `e` is actively held and not currently superseded by a takeover swap
entry in `grants`. -/
def isEffectiveHold (grants : Array HoldEntry) (e : HoldEntry) : Bool :=
  e.held && !isSupersededBySwap grants e

/-- Effective resource demand contributed by one hold entry `e` for resource `name`.
Entries that are not effective holds contribute `0`; an active swap pair `(pred, succ)`
contributes `max(pred, succ)` on the swap entry; every other effective hold contributes
its own demand. -/
def effectiveEntryDemand (grants : Array HoldEntry) (e : HoldEntry) (name : String) : Nat :=
  if isEffectiveHold grants e then
    match e.predId? with
    | some predId =>
      match grants.find? (fun p => p.id == predId && p.held) with
      | some pred => max (chargeFor pred.demand name) (chargeFor e.demand name)
      | none => chargeFor e.demand name
    | none => chargeFor e.demand name
  else 0

/-- Effective simultaneous demand for resource `name` across `grants`.
A held takeover-swap pair `(pred, succ)` contributes `max(pred, succ)` once;
every other held entry contributes its full demand. -/
def effectiveDemand (grants : Array HoldEntry) (name : String) : Nat :=
  grants.foldl (init := 0) fun acc e => acc + effectiveEntryDemand grants e name

/-- Total used units per configured resource limit. -/
def State.usedUnits (s : State) : Array Charge :=
  s.policy.canonicalLimits.map fun lim => ⟨lim.name, effectiveDemand s.grants lim.name⟩

/-- Remaining available units per configured resource limit (saturating at 0). -/
def State.availableUnits (s : State) : Array Charge :=
  s.policy.canonicalLimits.map fun lim =>
    ⟨lim.name, lim.maximum - effectiveDemand s.grants lim.name⟩

/-- Number of currently held grants attributed to `ledgerHistory`. -/
def laneHeldCount (grants : Array HoldEntry) (ledgerHistory : String) : Nat :=
  grants.foldl (fun acc e => if e.held && e.id.ledgerHistory == ledgerHistory then acc + 1 else acc) 0

/-- Number of currently held grants attributed to `ledgerHistory`, counting an
active takeover-swap pair `(pred, succ)` once. -/
def effectiveLaneHeldCount (grants : Array HoldEntry) (ledgerHistory : String) : Nat :=
  grants.foldl (init := 0) fun acc e =>
    if isEffectiveHold grants e && e.id.ledgerHistory == ledgerHistory then
      acc + 1
    else acc

/-- True iff every configured limit and the optional per-lane fairness cap are satisfied. -/
def State.fitsPolicy (s : State) : Bool :=
  s.policy.canonicalLimits.all (fun lim => effectiveDemand s.grants lim.name ≤ lim.maximum) &&
  s.policy.maxPerLane.all (fun cap =>
    s.grants.all fun e => !e.held || effectiveLaneHeldCount s.grants e.id.ledgerHistory ≤ cap)

/-- Check that `grants` satisfies the global resource bound for every limit in `policy`. -/
def withinLimits (policy : Policy) (grants : Array HoldEntry) : Prop :=
  ∀ lim ∈ policy.canonicalLimits.toList, effectiveDemand grants lim.name ≤ lim.maximum

/-- Check whether two closed invocation intervals are disjoint. -/
def rangesDisjoint (a b : LaneSpec) : Bool :=
  a.lastInvocation < b.firstInvocation || b.lastInvocation < a.firstInvocation

/-- Check whether `lane` can be safely enrolled alongside `existing` lanes. -/
def canEnrollLane (existing : Array LaneSpec) (lane : LaneSpec) : Except String Unit := do
  unless !lane.project.isEmpty && !lane.jobset.isEmpty &&
      !lane.ledgerHistory.isEmpty && !lane.evaluationOrigin.isEmpty &&
      lane.firstInvocation ≤ lane.lastInvocation do
    throw "invalid group evaluation lane specification"
  for other in existing do
    if other.project == lane.project && other.jobset == lane.jobset then
      throw "duplicate jobset lane in group evaluation budget"
    if other.ledgerHistory == lane.ledgerHistory then
      throw "duplicate evaluator ledger history in group evaluation budget"
    if other.evaluationOrigin == lane.evaluationOrigin then
      throw "duplicate evaluator origin in group evaluation budget"
    unless rangesDisjoint other lane do
      throw "overlapping invocation range in group evaluation budget"

/-- Enroll a new lane without changing `policy.resourceLimits` or `policy.maxPerLane`.
Idempotent if the exact same `LaneSpec` is already enrolled. -/
def State.enrollLane (s : State) (lane : LaneSpec) : Except String State := do
  if s.lanes.contains lane then
    return s
  canEnrollLane s.lanes lane
  return { s with lanes := s.lanes.push lane }

/-- Result of attempting to acquire a group evaluation hold. -/
inductive AcquireResult where
  | granted (state : State) (replayed : Bool)
  | saturated
  | unknownLane
  | conflicting
  deriving BEq, DecidableEq

/-- Insert or replace an entry in `grants` by `GrantId`. -/
def upsertEntry (grants : Array HoldEntry) (entry : HoldEntry) : Array HoldEntry :=
  match grants.findIdx? (·.id == entry.id) with
  | some idx => grants.setIfInBounds idx entry
  | none => grants.push entry

/-- Acquire a hold in the shared group budget. Replaying an already-held
identical `GrantId` is idempotent and does not double-charge. -/
def State.acquire (s : State) (entry : HoldEntry) : AcquireResult :=
  if !s.lanes.any (·.ledgerHistory == entry.id.ledgerHistory) then
    .unknownLane
  else
    match s.findGrant? entry.id with
    | some existing =>
      if existing.held then
        if existing.assignment == entry.assignment &&
            existing.claimant == entry.claimant &&
            existing.demand == entry.demand &&
            existing.swappingFrom == entry.swappingFrom then
          .granted s true
        else .conflicting
      else
        let candidate : State := { s with grants := upsertEntry s.grants { entry with held := true } }
        if candidate.fitsPolicy then .granted candidate false else .saturated
    | none =>
      let candidate : State := { s with grants := s.grants.push { entry with held := true } }
      if candidate.fitsPolicy then .granted candidate false else .saturated

/-- Result of staging an atomic takeover swap. -/
inductive SwapResult where
  | staged (state : State) (replayed : Bool)
  | missingPredecessor
  | saturated
  | conflicting
  deriving BEq, DecidableEq

/-- Append `token` to `tokens` if non-empty and not already present. -/
def addStageToken (tokens : Array String) (token : String) : Array String :=
  if token.isEmpty || tokens.contains token then tokens else tokens.push token

/-- Stage a successor grant `succ` with `swappingFrom = some predOp` replacing
the currently held `predOp` on the same `(ledgerHistory, request, generation)`.
Rejects swap chains (`pred.swappingFrom.isSome`) and multiple active swaps
targeting the same predecessor. Records caller `stageToken` (deduplicated)
when non-empty so concurrent callers cannot prematurely cancel each other's
staged swap. -/
def State.beginSwap (s : State) (succ : HoldEntry) (predOp : UInt64)
    (stageToken : String := "") : SwapResult :=
  let predId : GrantId := { succ.id with operation := predOp }
  let initialTokens : Array String := addStageToken #[] stageToken
  let stagedEntry : HoldEntry :=
    { succ with held := true, swappingFrom := some predOp, stageTokens := initialTokens }
  match s.findGrant? succ.id with
  | some existing =>
    if existing.held && existing.swappingFrom == some predOp &&
        existing.assignment == succ.assignment &&
        existing.claimant == succ.claimant &&
        existing.demand == succ.demand then
      let updatedTokens := addStageToken existing.stageTokens stageToken
      if updatedTokens == existing.stageTokens then
        .staged s true
      else
        let next := s.grants.map fun e =>
          if e.id == succ.id then { e with stageTokens := updatedTokens } else e
        .staged { s with grants := next } true
    else .conflicting
  | none =>
    match s.grants.find? (fun p => p.id == predId && p.held) with
    | none => .missingPredecessor
    | some pred =>
      if pred.swappingFrom.isSome ||
          s.grants.any (fun e => e.held && e.predId? == some predId) then
        .conflicting
      else
        let candidate : State := { s with grants := s.grants.push stagedEntry }
        if candidate.fitsPolicy then .staged candidate false else .saturated

/-- Finalize a staged takeover swap after the source ledger confirms `predOp` is
no longer held and `succId` is held: marks `predOp` unheld and clears
`swappingFrom` and `stageTokens`. -/
def State.completeSwap (s : State) (succId : GrantId) : State :=
  match s.findGrant? succId with
  | none => s
  | some succ =>
    match succ.predId? with
    | none => s
    | some predId =>
      let next := s.grants.map fun e =>
        if e.id == predId then { e with held := false, swappingFrom := none, stageTokens := #[] }
        else if e.id == succId then { e with swappingFrom := none, stageTokens := #[] }
        else e
      { s with grants := next }

/-- Cancel a caller's lease on a staged takeover swap when its local takeover
transaction did not commit. When `stageToken` is non-empty, removes only that
token and leaves `succId` held/protected while any other caller's token remains.
When `stageToken` is empty (or the last token is removed), marks `succId` unheld
and clears `swappingFrom` and `stageTokens`, leaving `predOp` held. -/
def State.cancelSwap (s : State) (succId : GrantId) (stageToken : String := "") : State :=
  let next := s.grants.map fun e =>
    if e.id == succId && e.swappingFrom.isSome then
      if stageToken.isEmpty then
        { e with held := false, swappingFrom := none, stageTokens := #[] }
      else
        let remaining := e.stageTokens.filter (· != stageToken)
        if remaining.isEmpty then
          { e with held := false, swappingFrom := none, stageTokens := #[] }
        else
          { e with stageTokens := remaining }
    else e
  { s with grants := next }

/-- Release a single grant hold after the source ledger confirms `NOT held`. -/
def State.release (s : State) (id : GrantId) : State :=
  let next := s.grants.map fun e =>
    if e.id == id then { e with held := false, swappingFrom := none, stageTokens := #[] }
    else e
  { s with grants := next }

end Hydra.Controller.GroupEvaluationBudget
