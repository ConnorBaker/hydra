module

public import HydraCompletionApi.ResourceReservation
public import HydraCompletionApi.ResourceReservation.Json
public import Lean.Data.Json
import Batteries.Data.Array.QSort

/-! Pure durable group-evaluation admission budget shared across independent
jobset lanes. Keeps per-source ledger attribution and invocation ranges
disjoint while enforcing one group-wide resource bound and optional per-lane
fairness cap.

An atomic takeover (`beginSwap` → local single-tx exchange → `completeSwap`)
charges `max(demand(predecessor), demand(successor))` once across the swapping
pair so an exchange can proceed even at full saturation without exceeding the
configured group bound. Ordinary concurrent predecessor + successor holds
(`swappingFrom = none`) both count toward simultaneous demand. -/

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

private theorem Policy.mem_canonicalLimits (p : Policy) (l : Limit) :
    l ∈ p.canonicalLimits.toList ↔ l ∈ p.resourceLimits := by simp [canonicalLimits]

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
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Hashable, FromJson, ToJson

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
    return ⟨← j.getObjValAs? GrantId "id", ← j.getObjValAs? Nat "assignment",
      ← j.getObjValAs? UInt64 "claimant", ← j.getObjValAs? (Array Charge) "demand",
      ← j.getObjValAs? Bool "held", ← j.getObjValAs? (Option UInt64) "swappingFrom",
      (← j.getObjValAs? (Option (Array String)) "stageTokens").getD #[]⟩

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
  deriving BEq, DecidableEq, ToJson

-- The queued count is nullable, but the field is required even when unknown.
instance : FromJson LaneObservation where
  fromJson? j := do
    return ⟨← j.getObjValAs? String "project", ← j.getObjValAs? String "jobset",
      ← j.getObjValAs? String "ledgerHistory", ← j.getObjValAs? Nat "heldCount",
      ← j.getObjValAs? (Array Charge) "usedUnits", ← Lean.fromJson? (← j.getObjVal? "queuedRegistrations")⟩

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

open Std (ExtTreeMap)

private local instance {α β} [Ord α] [Ord β] : Ord (α × β) := lexOrd
private def GrantId.key (g : GrantId) := (g.ledgerHistory, g.request, g.generation, g.operation)

/-- Index **all** held rows before excluding covered ones. Right-to-left insertion
retains the first held match, even on malformed histories with duplicate IDs. -/
private def firstHeld (grants : Array HoldEntry) (key : HoldEntry → Option GrantId) :
    ExtTreeMap GrantId HoldEntry (compareOn GrantId.key) :=
  grants.foldr (init := ∅) fun e m =>
    if e.held then (key e).elim m (fun k => m.insert k e) else m

/-- Pointwise combination with zero as identity. The map visits only the incoming
vector; right-biased union inserts the smaller tree into the larger one. -/
private def combine (op : Nat → Nat → Nat) (a b : ExtTreeMap String Nat) : ExtTreeMap String Nat :=
  a ∪ b.map (fun k n => op (a.getD k 0) n)

private def charges (demand : Array Charge) : ExtTreeMap String Nat :=
  demand.foldl (init := ∅) fun m c => m.alter c.name fun n => some (n.getD 0 + c.units)

/-- Raw holds for inspection, effective holds for fairness, and simultaneous
units. A covered predecessor is still held but not independently charged. -/
structure Usage where
  heldCount : Nat := 0
  effectiveCount : Nat := 0
  units : ExtTreeMap String Nat := ∅

-- A covered hold (`none`) differs from an effective hold with zero demand (`some ∅`).
private def Usage.add (u : Usage) : Option (ExtTreeMap String Nat) → Usage
  | none => { u with heldCount := u.heldCount + 1 }
  | some delta => ⟨u.heldCount + 1, u.effectiveCount + 1, combine (· + ·) u.units delta⟩

/-- One accounting observation for admission and all rows of the operator report. -/
structure Accounting where
  global : Usage := {}
  lanes : ExtTreeMap String Usage := ∅

def Accounting.lane (a : Accounting) (history : String) : Usage := a.lanes.getD history {}

/-- Charge each effective row once, adding duplicate dimensions *before* taking
per-name swap maxima. A swap cannot cross ledger, request, or generation. -/
def accounting (grants : Array HoldEntry) : Accounting :=
  -- No predecessor table is needed until an effective swap actually refers to one.
  let active := Thunk.mk fun _ => firstHeld grants (some ·.id)
  let replaced := firstHeld grants HoldEntry.predId?
  grants.foldl (init := {}) fun a e =>
    if !e.held then a else
    let delta := if replaced[e.id]?.isSome then none else
      let own := charges e.demand
      some <| match e.predId?.bind (active.get[·]?) with
        | none => own
        | some p => combine max (charges p.demand) own
    ⟨a.global.add delta, a.lanes.alter e.id.ledgerHistory fun row => some ((row.getD {}).add delta)⟩

/-- Preserve the supplied inventory order and multiplicity, including missing names. -/
def Usage.usedUnits (u : Usage) (limits : Array Limit) : Array Charge :=
  limits.map fun l => ⟨l.name, u.units.getD l.name 0⟩

def Usage.availableUnits (u : Usage) (limits : Array Limit) : Array Charge :=
  limits.map fun l => ⟨l.name, l.maximum - u.units.getD l.name 0⟩

/-- Check every configured limit and every held lane, even if not enrolled. -/
def State.fitsPolicy (s : State) : Bool :=
  if s.policy.resourceLimits.isEmpty && s.policy.maxPerLane.isNone then true else
  let a := accounting s.grants
  s.policy.resourceLimits.all (fun l => a.global.units.getD l.name 0 ≤ l.maximum) &&
  s.policy.maxPerLane.all (fun cap => a.lanes.toList.all (fun row => row.2.effectiveCount ≤ cap))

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
  match grants.findFinIdx? (·.id == entry.id) with
  | some i => grants.set i entry
  | none => grants.push entry

private def HoldEntry.sameAssignment (a b : HoldEntry) : Bool :=
  a.assignment == b.assignment && a.claimant == b.claimant && a.demand == b.demand

/-- Acquire a hold in the shared group budget. Replaying an already-held
identical `GrantId` is idempotent and does not double-charge. -/
def State.acquire (s : State) (entry : HoldEntry) : AcquireResult := Id.run do
  unless s.lanes.any (·.ledgerHistory == entry.id.ledgerHistory) do return .unknownLane
  let grant := { entry with held := true }
  let grants ← match s.grants.findFinIdx? (·.id == entry.id) with
    | none => pure (s.grants.push grant)
    | some i =>
      let existing := s.grants[i]
      if existing.held then
        return if existing.sameAssignment entry && existing.swappingFrom == entry.swappingFrom then
          .granted s true else .conflicting
      pure (s.grants.set i grant)
  let candidate := { s with grants }
  return if candidate.fitsPolicy then .granted candidate false else .saturated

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
  match s.findGrant? succ.id with
  | some existing =>
    if existing.held && existing.swappingFrom == some predOp &&
        existing.sameAssignment succ then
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
        let staged := { succ with
          held := true, swappingFrom := some predOp, stageTokens := addStageToken #[] stageToken }
        let candidate := { s with grants := s.grants.push staged }
        if candidate.fitsPolicy then .staged candidate false else .saturated

private def HoldEntry.settle (e : HoldEntry) (held := false) : HoldEntry :=
  { e with held, swappingFrom := none, stageTokens := #[] }

/-- Finalize a staged takeover swap after the source ledger confirms `predOp` is
no longer held and `succId` is held: release `predOp` and clear the staged swap. -/
def State.completeSwap (s : State) (succId : GrantId) : State :=
  match (s.findGrant? succId).bind HoldEntry.predId? with
  | none => s
  | some predId =>
    let next := s.grants.map fun e =>
      if e.id == predId then e.settle
      else if e.id == succId then e.settle e.held else e
    { s with grants := next }

/-- Cancel a caller's lease on a staged takeover swap when its local takeover
transaction did not commit. When `stageToken` is non-empty, removes only that
token and leaves `succId` held/protected while any other caller's token remains.
When `stageToken` is empty (or the last token is removed), marks `succId` unheld
and clears `swappingFrom` and `stageTokens`, leaving `predOp` held. -/
def State.cancelSwap (s : State) (succId : GrantId) (stageToken : String := "") : State :=
  let next := s.grants.map fun e =>
    if e.id == succId && e.swappingFrom.isSome then
      let remaining := if stageToken.isEmpty then #[] else e.stageTokens.filter (· != stageToken)
      if remaining.isEmpty then e.settle else { e with stageTokens := remaining }
    else e
  { s with grants := next }

/-- Release a single grant hold after the source ledger confirms `NOT held`. -/
def State.release (s : State) (id : GrantId) : State :=
  { s with grants := s.grants.map fun e => if e.id == id then e.settle else e }

end Hydra.Controller.GroupEvaluationBudget
