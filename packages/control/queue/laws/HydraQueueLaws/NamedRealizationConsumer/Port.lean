module

public import HydraQueue.NamedRealizationConsumer
public import HydraQueue.NamedRealizationConsumer.Route
public import HydraQueueLaws.WorkerDispatch.Projected
public import HydraWorker.ReservationScope.Core
public import HydraFoundationProof.WP
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Finset.Basic
public import Std.Data.ExtTreeMap

/-! Backend-neutral named realization consumer ports (`VerifiedClient`,
`PreparedRowVisit`, and `ColdScan`). Concrete adapters (SQLite, PostgreSQL,
etc.) instantiate these structures in their own `*-laws` packages without
introducing backend or `cslib` dependencies into `HydraQueueLaws`. -/

namespace Hydra.Controller.WorkerDispatch.Projected

open Hydra.Controller.NamedRealizationConsumer (Identity Ledger)
open Hydra.WP

/-- Backend-neutral verified client projection over a pinned ledger and
activation verifier `verify`. Concrete adapters (SQLite, PostgreSQL, etc.)
instantiate this structure in their own `*-laws` packages. -/
public structure VerifiedClient {id : Identity} (ledger : Ledger id)
    (verify : Identity → IO Unit) (tr : ScopedTransport) (client : Client) where
  /-- Backend-specific pinned scope observation action. -/
  pinnedRead : IO (String × Option String)
  /-- Client wraps `tr` with `verify id` before each send. -/
  checked : client = ⟨fun handle command => do
    if let .error cause ← (verify id).toBaseIO then return .error (.unobserved cause)
    tr.send id.scope handle command⟩
  /-- Every successful `verify id` checks `ReservationScope.valid id.scope`
  and performs `pinnedRead`. -/
  route_ok : ∀ {s t}, verify id s = .ok () t →
    Hydra.Agent.ReservationScope.valid id.scope ∧
    pinnedRead s = .ok (id.history, some id.scope) t

end Hydra.Controller.WorkerDispatch.Projected

namespace Hydra.Controller.NamedRealizationConsumer

open Hydra.Agent Hydra.Completion WorkerDispatch

/-- Backend-neutral prepared held-row visit parameters replacing direct
SQLite `Config`, `Scan`, `Cold`, and `RecordedGrant` dependencies. -/
public structure PreparedRowVisit (K : Type) where
  /-- Backend grant row type. -/
  Row : Type
  /-- Full grant proposal call carried by a row. -/
  call : Row → Hydra.GrantProposal.Call UInt64 UInt64 String
  /-- Winning assignment number carried by a row. -/
  assignment : Row → Authorized.Assignment
  /-- Ordering key string carried by a row. -/
  anchor : Row → String
  /-- Backend configuration carrying realization worker routes. -/
  Config : Type
  /-- Configured worker routes. -/
  realizationWorkers : Config → Array Route
  /-- Open transport clients indexed by claimant. -/
  openClients : Config → (Route → ScopedTransport) → Except String (Std.ExtTreeMap UInt64 ScopedTransport compare)
  /-- Client map key completeness and uniqueness. -/
  client_keys : ∀ {config connect clients},
    openClients config connect = .ok clients →
    ((realizationWorkers config).toList.map Route.claimant).Nodup ∧
    ∀ k, k ∈ clients ↔ k ∈ (realizationWorkers config).map Route.claimant
  /-- Client lookup selects the route's own transport. -/
  client_at : ∀ {config connect clients route},
    openClients config connect = .ok clients →
    route ∈ realizationWorkers config →
    clients[route.claimant]? = some (connect route)
  /-- Backend scan handle. -/
  Scan : Type
  /-- Configuration of the scan. -/
  scanConfig : Scan → Config
  /-- Activation verifier for the scan. -/
  verify : Scan → Identity → IO Unit
  /-- Successful read predicate at scan step `i`. -/
  Read : Scan → Nat → Prop
  /-- Rows returned at scan step `i`. -/
  rows : Scan → Nat → Array Row
  /-- Delay bound for a winning window. -/
  delay : Scan → Row → Nat → Finset K → Nat
  /-- Winning window predicate. -/
  Wins : Scan → Row → Nat → Finset K → Prop
  /-- Ordering key projection on anchors. -/
  key : Scan → String → K
  /-- Matching windows predicate. -/
  Matching : Scan → Row → Nat → Nat → Finset K → Finset K → Prop
  /-- Authentic history witness for a scan and target row. -/
  Authentic : Scan → Row → Prop
  /-- Every winning window over an authentic scan hits the exact row. -/
  exact_row : ∀ {s : Scan} {target : Row} {start : Nat} {cut : Finset K},
    Wins s target start cut → Authentic s target →
    ∃ d ≤ delay s target start cut, Read s (start + d) ∧ target ∈ rows s (start + d)
  /-- Alternating service over recurring matching windows yields recurring contacts. -/
  recurring_pairs : ∀ {s : Scan} {target : Row}
    {connect : Route → ScopedTransport} {clients : Std.ExtTreeMap UInt64 ScopedTransport compare}
    {available : Nat → Bool},
    Authentic s target →
    openClients (scanConfig s) connect = .ok clients →
    (call target).request.claimant ∈ (realizationWorkers (scanConfig s)).map Route.claimant →
    (∀ t, available (t + 1) = !available t) →
    (∃ᶠ i in Filter.atTop, ∃ gap left right, gap % 2 = 1 ∧ Wins s target i left ∧
      Wins s target (i + gap) right ∧ Matching s target i gap left right) →
    ∃ᶠ t in Filter.atTop, Read s t ∧ target ∈ rows s t ∧ available t = true

end Hydra.Controller.NamedRealizationConsumer

namespace Hydra.Controller.NamedRealizationConsumer.Dispatch

/-- Backend-neutral cold first-pass scan contract for `Issued.first`. -/
public structure ColdScan {K : Type} (P : PreparedRowVisit K) where
  /-- Lower inclusive request bound. -/
  lo : UInt64
  /-- Upper inclusive request bound. -/
  hi : UInt64
  /-- Batch size. -/
  size : Nat
  /-- Ordered roster of held grant rows. -/
  roster : List P.Row
  /-- Rows observed at window `i`. -/
  windowRows : Nat → Array P.Row
  /-- Stability witness through window `n`. -/
  Stable : Nat → Prop
  /-- First-occurrence guarantee for an in-bounds roster index. -/
  first : ∀ {k : Nat} (hk : k < roster.length),
    Stable (k / size) →
    roster[k] ∈ windowRows (k / size) ∧ ∀ i < k / size, roster[k] ∉ windowRows i

end Hydra.Controller.NamedRealizationConsumer.Dispatch
