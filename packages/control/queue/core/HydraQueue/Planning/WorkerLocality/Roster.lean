module

public import HydraAuthority.GrantProposal
public import HydraPlacementApi.Snapshot.Basic
import Std.Data.ExtTreeMap
import Std.Data.ExtTreeSet

/-! Read the missing registrations of a captured set of alternatives.
The caller supplies a fresh invocation for this exact hard snapshot and
a pin for one common observation of the sources and receiving stores.
Only the provider can attest to that common state and to completeness. -/

public section

namespace Hydra.Controller.Planning.WorkerLocality.Roster

/-- One comparison across every participating store. -/
structure Scope where
  /-- Hard observation being priced. -/
  snapshot : Scheduler.Snapshot
  /-- Fresh identity of this particular read. -/
  invocation : String
  /-- Provider commitment to one common registration state. -/
  cut : String
  deriving DecidableEq

/-- One alternative of a captured realization. -/
structure Item where
  /-- Original placement alternative ID. -/
  alternative : String
  /-- Exact generation, operation and named grant request. -/
  grant : GrantProposal.Call UInt64 UInt64 String
  /-- Operator pin for the claimant's receiving store. -/
  store : String
  /-- Provisioned launch profile at that store. -/
  profile : String
  /-- Derivation selected by the named descriptor. -/
  root : String
  deriving DecidableEq

/-- Every alternative of the selected work in capture order. -/
structure Request where
  /-- Common read identity. -/
  scope : Scope
  /-- Ordered proposals, including repeated derivations. -/
  items : Array Item
  deriving DecidableEq

/-- One complete missing set. An empty set reports a measured zero. -/
structure Reply where
  /-- Must match the original read, including its invocation. -/
  scope : Scope
  /-- Must match the corresponding proposal exactly. -/
  item : Item
  /-- Distinct paths in strictly increasing order, with positive NAR sizes. -/
  missing : Array (String × Nat)

/-- The adapter resolves pinned routes and respects the caller's absolute
monotonic deadline in milliseconds. No response means no measurement. -/
abbrev Provider := Request → Nat → IO (Option (Array Reply))

private local instance {α β} [Ord α] [Ord β] : Ord (α × β) := lexOrd

private def names (row : Reply) := row.missing.toList.map Prod.fst

/-- Necessary for common root requirements and stable receiver inventories.
If a path is needed by a root at any receiver and missing at this receiver
for any root, it must appear in the observed row for this root and receiver.
Only compare reported pairs. -/
def compatible (rows : Array Reply) : Bool :=
  let absent := rows.toList.foldl (init := ({} : Std.ExtTreeSet (UInt64 × String) lexOrd.compare)) fun acc row =>
    (names row).foldl (fun s p => s.insert (row.item.grant.request.claimant, p)) acc
  rows.all fun row =>
    let here := (names row).foldl (init := ({} : Std.ExtTreeSet String compare)) (·.insert ·)
    rows.all fun source =>
      if source.item.root = row.item.root then
        (names source).all fun path =>
          if absent.contains (row.item.grant.request.claimant, path) then here.contains path
          else true
      else true

/-- Opt into the common-source check inside the timed read. A contradiction
withholds the whole response. Ordinary request validation still applies. -/
def commonSource (provider : Provider) : Provider := fun q deadline => do
  let some rows ← provider q deadline | return none
  return if rows.size == q.items.size && compatible rows then some rows else none

private def named (s : String) := !s.trimAscii.isEmpty && !s.contains '\x00'

/-- Distinct alternatives may repeat the same request generation. Require
one profile per receiver and distinct pins for distinct claimants. -/
def Request.valid (q : Request) : Bool := Id.run do
  unless named q.scope.snapshot.id && named q.scope.invocation && named q.scope.cut &&
      !q.items.isEmpty && q.items.size ≤ 256 do return false
  let mut seen : Std.ExtTreeSet (UInt64 × UInt64 × String) lexOrd.compare := {}
  for x in q.items do
    let key := (x.grant.key.request, x.grant.key.generation, x.alternative)
    unless named x.alternative && named x.store && named x.profile && named x.root &&
        !seen.contains key do return false
    seen := seen.insert key
    unless q.items.all (fun y =>
        if x.grant.request.claimant == y.grant.request.claimant then
          x.store == y.store && x.profile == y.profile
        else x.store != y.store) do return false
  return true

-- Repeated roots at one receiver must name the same missing set. Sizes
-- must agree across stores even though a missing path is paid per store.
private def consistent (rows : Array Reply) : Bool := Id.run do
  let mut roots : Std.ExtTreeMap (UInt64 × String) (Array (String × Nat)) lexOrd.compare := {}
  let mut sizes : Std.ExtTreeMap String Nat compare := {}
  for row in rows do
    -- In a reference-closed receiving store a resident root cannot
    -- have a missing dependency.
    unless row.missing.isEmpty || row.missing.any (·.1 == row.item.root) do return false
    let key := (row.item.grant.request.claimant, row.item.root)
    if let some prior := roots[key]? then
      unless prior == row.missing do return false
    else roots := roots.insert key row.missing
    let mut last := ""
    for (path, bytes) in row.missing do
      unless named path && last < path && bytes > 0 do return false
      last := path
      if let some prior := sizes[path]? then
        unless prior == bytes do return false
      else sizes := sizes.insert path bytes
  -- If a missing path is itself an observed root, the larger missing
  -- set must include everything missing under that root at this store.
  for row in rows do
    let here := row.missing.foldl (init := ({} : Std.ExtTreeMap String Nat compare)) fun m (p, b) => m.insert p b
    for (path, _) in row.missing do
      if let some deps := roots[(row.item.grant.request.claimant, path)]? then
        unless !deps.isEmpty && deps.all (here.contains ·.1) do return false
  return true

/-- A complete, positionally matched response for this request. -/
def matchesRequest (q : Request) (rows : Array Reply) : Bool :=
  q.valid && decide (rows.map Reply.item = q.items) &&
  rows.all (fun r => decide (r.scope = q.scope)) && consistent rows

/-- Retain the exact request as an index of the accepted observation. -/
abbrev Accepted (q : Request) := {rows : Array Reply // matchesRequest q rows = true}

/-- Validate the whole roster or withhold the comparison. -/
def check (q : Request) (reply : Option (Array Reply)) : Option (Accepted q) := do
  let rows ← reply
  if h : matchesRequest q rows then some ⟨rows, h⟩ else none

/-- Reject errors, backward clock movement and deadline expiry, including
time spent checking the reply. The caller must recheck time after pricing. -/
def readTimed (clock : IO Nat) (provider : Provider) (q : Request)
    (start deadline : Nat) : IO (Option (Accepted q × Nat)) :=
  tryCatch (do
    unless q.valid do return none
    let before ← clock
    unless start ≤ before && before < deadline do return none
    let some rows := check q (← provider q deadline) | return none
    let after ← clock
    return if before ≤ after && after < deadline then some (rows, after) else none)
    (fun _ => pure none)

/-- Return the checked rows when no further pricing step needs the last clock reading. -/
def read (clock : IO Nat) (provider : Provider) (q : Request)
    (start deadline : Nat) : IO (Option (Accepted q)) := do
  return (← readTimed clock provider q start deadline).map Prod.fst

end Hydra.Controller.Planning.WorkerLocality.Roster
