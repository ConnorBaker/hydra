module

public import HydraWorkerLaws.RemoteExecution
import all HydraAuthority.WorkerRecovery

/-!
# Remote executor correspondence

Compose remote-execution launch ordering, alias arbitration, distinct
capacity accounting, closed-route drains, supervised fence/join coverage,
and live reconnection adoption against one protected authority history.
-/

namespace Hydra.Agent.RemoteExecution.Correspondence

open Hydra
open Hydra.Agent.SupervisedExecution (Binding Fence Join check checked_quiet_at_effect)
open Hydra.ExecutionAuthority (Attempt Policy State Step Guard Safe)
open Hydra.WorkerRecovery (Inventory Observation)
open Relation (ReflTransGen)

variable {Operation Claimant Descriptor : Type}
  {Context Principal Worker Work Resource Physical : Type*}

/-- Every new physical start on a remote executor is preceded by an earlier
enrollment and `Issued` transition under the exact binding, rechecks `Guard`
for `.start` at the execution boundary, and consumes the launch right. -/
public theorem grant_and_enrollment_before_start
    (p : Policy Context Principal Worker Work Resource)
    (bind : Physical → Binding Operation Claimant Descriptor)
    (journal : Attempt → Option (Binding Operation Claimant Descriptor))
    (registered : Launch.Cut Context Physical → Binding Operation Claimant Descriptor → Prop)
    {s t u : Launch.Cut Context Physical} {r : Physical}
    (path : ReflTransGen (Launch.Move p bind journal registered) s t)
    (empty : s.actual.outstanding = ∅)
    (move : Launch.Move p bind journal registered t u)
    (started : r ∈ u.actual.live) (first : r ∉ t.actual.live) :
    (∃ a b,
      ReflTransGen (Launch.Move p bind journal registered) s a ∧
      Launch.Move p bind journal registered a b ∧
      Launch.Issued p bind journal registered a b r ∧
      ReflTransGen (Launch.Move p bind journal registered) b t) ∧
    Guard p t.ledger (attempt (bind r)) .start ∧
    r ∉ u.actual.permissions :=
  Launch.before_start path empty move started first

/-- Across any finite launch history from a safe empty cut, distinct
outstanding runs and permissions each carry their own charge within capacity,
and two alias adoptions sharing an attempt key identify the exact same
physical occurrence and protected journal binding. -/
public theorem aliases_and_distinct_charges
    {Name : Type*}
    (p : Policy Context Principal Worker Work Resource)
    (bind : Physical → Binding Operation Claimant Descriptor)
    (journal : Attempt → Option (Binding Operation Claimant Descriptor))
    (registered : Launch.Cut Context Physical → Binding Operation Claimant Descriptor → Prop)
    {s t : Launch.Cut Context Physical} {r q : Physical}
    (path : ReflTransGen (Launch.Move p bind journal registered) s t)
    (empty : s.actual.outstanding = ∅)
    (initial : Safe p s.ledger)
    (runs : Finset Physical)
    (included : (↑runs : Set Physical) ⊆ t.actual.outstanding)
    (resolve : Name → Option (Binding Operation Claimant Descriptor))
    (left right : Name)
    (a b : Observation (Binding Operation Claimant Descriptor) Physical)
    (epoch : Nat)
    (exactA : a.Interprets t.actual) (exactB : b.Interprets t.actual)
    (first : Adopts resolve left (bind r) a epoch r)
    (second : Adopts resolve right (bind q) b epoch q)
    (same : attempt (bind r) = attempt (bind q)) :
    Set.MapsTo (attempt ∘ bind) t.actual.outstanding (↑t.ledger.reservation.held) ∧
    Capacity.withinCapacity (p.limit t.ledger.reservation.context)
      (fun x => p.charge (attempt (bind x))) runs ∧
    r = q ∧ resolve left = resolve right ∧ journal (attempt (bind r)) = resolve left := by
  have cap := Launch.capacity path empty initial runs included
  have eqv := Launch.aliases path empty resolve left right a b epoch exactA exactB first second same
  exact ⟨cap.1, cap.2, eqv.1, eqv.2.1, eqv.2.2⟩

/-- Both a closed-route `History.Drain` covering all retained authorities by
`byCut` and a matched supervised `(closed, joined)` drain receipt guarantee
empty outstanding inventories at every subsequent settlement cut. -/
public theorem drain_covers_settlement
    {Route PWork : Type*}
    {h : History Route PWork} {byCut effect : Nat}
    (evidence : h.Drain byCut) (later : byCut ≤ effect)
    {expected : Binding Operation Claimant Descriptor}
    {closed : Fence Operation Claimant Descriptor}
    {joined : Join Operation Claimant Descriptor}
    {receipt : Hydra.Agent.Recovery.Quiescence}
    [DecidableEq Operation] [DecidableEq Claimant] [DecidableEq Descriptor]
    (accepted : check expected closed joined = some receipt)
    (supHistory : Nat → Inventory Physical) {observedAt supEffect : Nat}
    (fenced : closed.binding = expected →
      Hydra.WorkerRecovery.RoutedQuiescence.NoNewOutstanding supHistory Set.univ observedAt)
    (drained : joined.binding = expected → joined.fence = closed.reference →
      (supHistory observedAt).outstanding = ∅)
    (supLater : observedAt ≤ supEffect) :
    (h.actual effect).outstanding = ∅ ∧
    (supHistory supEffect).outstanding = ∅ :=
  ⟨h.quiet evidence effect later,
   checked_quiet_at_effect accepted supHistory fenced drained supLater⟩

/-- Reconnecting through an alias adopts a binding under an exact observation
iff the alias resolves to that binding and the sample matches its attempt,
epoch, scope, and physical liveness; when adopted at a reachable launch cut,
the protected journal matches that binding and its authority phase is live. -/
public theorem reconnection_adopts_live_work
    {Name : Type*}
    (p : Policy Context Principal Worker Work Resource)
    (bind : Physical → Binding Operation Claimant Descriptor)
    (journal : Attempt → Option (Binding Operation Claimant Descriptor))
    (registered : Launch.Cut Context Physical → Binding Operation Claimant Descriptor → Prop)
    {s t : Launch.Cut Context Physical} {r : Physical}
    (path : ReflTransGen (Launch.Move p bind journal registered) s t)
    (empty : s.actual.outstanding = ∅)
    (resolve : Name → Option (Binding Operation Claimant Descriptor))
    (name : Name)
    (sample : Observation (Binding Operation Claimant Descriptor) Physical)
    (epoch : Nat)
    (exactRead : sample.Interprets t.actual) :
    (Adopts resolve name (bind r) sample epoch r ↔
      resolve name = some (bind r) ∧ sample.attempt = bind r ∧ sample.epoch = epoch ∧
      r ∈ sample.scope ∧ r ∈ t.actual.live) ∧
    (Adopts resolve name (bind r) sample epoch r →
      journal (attempt (bind r)) = some (bind r) ∧
      (t.ledger.phase (attempt (bind r))).live) := by
  have iff := adopts_iff resolve name (bind r) sample epoch r exactRead
  refine ⟨iff, fun adopted => ?_⟩
  have live := (iff.mp adopted).2.2.2.2
  have ok := (Launch.aligned path empty).1
  exact ⟨ok.bound r (Or.inl live), ok.running r live⟩

end Hydra.Agent.RemoteExecution.Correspondence
