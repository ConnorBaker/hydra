module

public import HydraWorker.ExecutionAuthority.CompletionHistory
public import HydraWorkerServer.Grpc.Joint
public import HydraNixExecutionLaws.NixExecutionBoundary.NamedDemand
public import HydraWorkerLaws.RemoteExecution
import HydraWorkerServerLaws.Grpc
import HydraWorkerServerLaws.Grpc.Joint
import all HydraAuthority.WorkerRecovery
import all HydraAuthorityLaws.Execution.RoutedQuiescence

/-! Two listeners of one activated static worker, on one protected SQLite
writer and execution boundary. Count a successful claim at insertion, including
an unacknowledged launch right. The same occurrence covers the queued action,
its execution and its delegates until the whole action has stopped. The
terminal read fences new claims but does not discharge an earlier right.

The deployment must keep the activation, writer and execution directory
fixed across both addresses. An independent execution boundary, a writable
copy or an untracked delegate requires its own evidence. A joined file alone
cannot attest to the inventory. -/

namespace Hydra.Agent.Grpc.Joint

open Hydra.Completion Hydra.WorkerRecovery Hydra.WorkerRecovery.RoutedQuiescence
open Hydra.Agent.ExecutionAuthority.CompletionHistory
open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.NixExecutionBoundary.NamedDemand (Joined completed)

/-- Effect cuts of the two aliases. The inventory is for one exact dispatch.
A physical interpretation must include old processes and outstanding tasks.
Separate claim insertion from a later task start even if neither operation
delivers its reply. Other requests may proceed on this ledger. -/
public structure Aliases (Run : Type) (h : DispatchHandle) where
  /-- Original evidence ledger at each cut. -/
  ledger : Nat → Ledger
  /-- Between cuts the ledger takes a finite batch of steps or stutters. -/
  steps : ∀ i, Relation.ReflTransGen Step (ledger i) (ledger (i+1))
  /-- The writer inspected inside each alias's claim transaction. -/
  writer : Fin 2 → Nat → Ledger
  /-- A successful fresh insertion, including a commit with a lost reply. -/
  inserted : Fin 2 → Nat → Run → Prop
  /-- The evidenced SQLite claim requires this pending winner at insertion. -/
  pending : ∀ a i x, inserted a i x →
    (writer a i).authority.pendingDispatch h.key = some h.dispatch
  /-- Live occurrences and still exercisable permissions for this dispatch. -/
  actual : Nat → Inventory Run
  /-- No independent launch right is minted by a task post or an acknowledgement. -/
  issued : ∀ i x, x ∈ (actual (i+1)).permissions → x ∉ (actual i).permissions →
    ∃ a, inserted a i x
  /-- A first physical start exercises a previously counted permission. -/
  starts : ∀ i x, x ∈ (actual (i+1)).live → x ∉ (actual i).live →
    x ∈ (actual i).permissions

namespace Aliases

variable {Run : Type} {h : DispatchHandle} (p : Aliases Run h) {cut : Nat} {bytes : ByteArray}

/-- Only the transaction cut matters. A copied writer can present the same
activation identifiers while still offering the original pending dispatch. -/
public def Shared : Prop :=
  ∀ a i x, p.inserted a i x → p.writer a i = p.ledger i

/-- Exact evidence survives reserves, grants, competing resolutions and replay.
A fresh insertion by either listener would require a pending generation. -/
public theorem closed (same : p.Shared)
    (seen : (p.ledger cut).read h.key = .terminal (.succeeded bytes))
    (i : Nat) (later : cut ≤ i) :
    (p.ledger i).read h.key = .terminal (.succeeded bytes) ∧
    ∀ a x, ¬p.inserted a i x := by
  have path : Relation.ReflTransGen Step (p.ledger cut) (p.ledger i) := by
    induction i, later using Nat.le_induction with
    | base => exact .refl
    | succ k _ prior => exact prior.trans (p.steps k)
  have fixed := retained path seen
  refine ⟨fixed, ?_⟩
  intro a x inserted
  have dispatch := p.pending a i x inserted
  rw [same a i x inserted] at dispatch
  have pending := (p.ledger i).authority.pending_dispatch_authority h.key dispatch
  have status := (p.ledger i).read_status h.key
  rw [fixed] at status
  change Completion.Observation.terminal .succeeded =
    ((p.ledger i).authority.authority h.key).observe at status
  rw [pending] at status
  cases status

/-- A delayed acknowledgement can still precede a start. That action uses
an earlier permission and contributes no new independent occurrence. -/
public theorem fenced (same : p.Shared)
    (seen : (p.ledger cut).read h.key = .terminal (.succeeded bytes)) :
    NoNewOutstanding p.actual Set.univ cut := by
  rintro i later x ⟨_, live | right⟩
  · by_cases old : x ∈ (p.actual i).live
    · exact .inl old
    · exact .inr (p.starts i x live old)
  · by_cases old : x ∈ (p.actual i).permissions
    · exact .inr old
    obtain ⟨a, fresh⟩ := p.issued i x right old
    exact ((p.closed same seen i later).2 a x fresh).elim

/-- Inspect both scopes independently after the terminal read. They can
overlap and the observation times can differ. Cover every potentially
outstanding occurrence, including delegates and old permission holders. -/
public def Drained (cut effect : Nat) (scope : Fin 2 → Set Run) (atCut : Fin 2 → Nat) : Prop :=
    (∀ x, ∃ a, x ∈ scope a) ∧
    ∀ a, cut ≤ atCut a ∧ atCut a ≤ effect ∧
      scope a ∩ (p.actual (atCut a)).outstanding = ∅

/-- The terminal fence makes each scope's empty observation stable. -/
public theorem quiet {effect : Nat} {scope : Fin 2 → Set Run} {times : Fin 2 → Nat}
    (fence : NoNewOutstanding p.actual Set.univ cut)
    (drained : p.Drained cut effect scope times) : (p.actual effect).outstanding = ∅ := by
  obtain ⟨covers, samples⟩ := drained
  refine quiet_of_closed_routes p.actual scope times effect (fun a => (samples a).2.1)
    ?_ (fun a => (samples a).2.2) ?_
  · intro a i later x member
    exact fence i ((samples a).1.trans later) ⟨trivial, member.2⟩
  · intro x _
    exact Set.mem_iUnion.mpr (covers x)

end Aliases

/-- A real accepted commit supplies the exact read to place in the history.
The observations for settlement must independently establish the drain. -/
public theorem Installed.accepted_fence {w : Installed} {route h expected actual s t}
    (ok : w.perform ⟨route, h, .commit expected⟩ s = .ok (.accepted actual) t)
    {Run : Type} (p : Aliases Run h) (same : p.Shared) :
    route = w.route ∧ expected = actual ∧
    ∃ terminal a b, Joined w.session h terminal ∧ terminal.reference = actual ∧
      w.session.ledger.read h.key a = .ok (.terminal (.succeeded actual)) b ∧
      ∀ cut, (∀ reply, w.session.ledger.read h.key a = .ok reply b →
        (p.ledger cut).read h.key = reply) →
        NoNewOutstanding p.actual Set.univ cut ∧
        ∀ effect scope times, p.Drained cut effect scope times → (p.actual effect).outstanding = ∅ := by
  obtain ⟨routeEq, _, _, _, _, _, _, terminal, _, _, _, _, done, rfl⟩ := Installed.accepted ok
  obtain ⟨agrees, joined, _, _, _, _, _, _, a, b, _, _, _, _, _, _, _, read⟩ := completed done
  refine ⟨routeEq, agrees, terminal, a, b, joined, rfl, read, ?_⟩
  intro cut atRead
  have fence := p.fenced same (atRead _ read)
  exact ⟨fence, fun _ _ _ => p.quiet fence⟩

namespace Aliases

-- These are lower-level ledger histories. The synthetic writer below has
-- not established a joint worker commit or physical permission to settle.
private def first : DispatchHandle := ⟨⟨1, 0⟩, 0, 0, 0, "static"⟩
private def other : Key := ⟨2, 0⟩

private def pendingLedger : Ledger :=
  let issue := fun (s : Ledger) k => ((s.reserve k).grant k 0 ⟨0, none, "static"⟩).2
  issue (issue .empty first.key) other

private def successful : Ledger :=
  (pendingLedger.resolve first.key 0 0 (.succeeded .empty)).2

private def earlier : Aliases Bool first where
  ledger i := if i < 2 then pendingLedger else successful
  steps i := by
    match i with
    | 0 => exact .refl
    | 1 => exact .single (.resolve pendingLedger first.key 0 0 (.succeeded .empty))
    | _ + 2 => simp [show ∀ n : Nat, ¬n + 2 < 2 by omega]; exact .refl
  writer _ i := if i < 2 then pendingLedger else successful
  inserted a i x := a = 0 ∧ i = 0 ∧ x = true
  pending := by rintro _ _ _ ⟨rfl, rfl, rfl⟩; rfl
  actual i := ⟨{x | x = true ∧ i = 3}, {x | x = true ∧ (i = 1 ∨ i = 2)}⟩
  issued := by
    intro i x current prior
    change x = true ∧ (i + 1 = 1 ∨ i + 1 = 2) at current
    change ¬(x = true ∧ (i = 1 ∨ i = 2)) at prior
    obtain ⟨rfl, times⟩ := current
    have absent : ¬(i = 1 ∨ i = 2) := fun eq => prior ⟨rfl, eq⟩
    have zero : i = 0 := by omega
    exact ⟨0, rfl, zero, rfl⟩
  starts := by
    intro i x live _
    change x = true ∧ i + 1 = 3 at live
    exact ⟨live.1, Or.inr (by omega)⟩

/-- A claim is inserted before a synthetic terminal decision. The reply
may arrive late and the old permission can become live. A different key
still has its own pending dispatch. Only the later drain is empty. -/
public theorem delayed_permission :
    ∃ (h : DispatchHandle) (p : Aliases Bool h) (k : Key), p.Shared ∧
      p.inserted 0 0 true ∧ (p.ledger 2).read h.key = .terminal (.succeeded .empty) ∧
      k ≠ h.key ∧ (p.ledger 2).authority.pendingDispatch k = some h.dispatch ∧
      NoNewOutstanding p.actual Set.univ 2 ∧ true ∈ (p.actual 2).permissions ∧
      true ∈ (p.actual 3).live ∧ (p.actual 4).outstanding = ∅ := by
  have same : earlier.Shared := fun _ _ _ _ => rfl
  refine ⟨first, earlier, other, same, ⟨rfl, rfl, rfl⟩, rfl, by decide, rfl,
    earlier.fenced same (bytes := .empty) rfl, ⟨rfl, Or.inr rfl⟩, ⟨rfl, rfl⟩, ?_⟩
  simp [earlier, Inventory.outstanding]

/-- Two addresses can both observe the same quiet portion of the execution
boundary. Without coverage the omitted permission can still become active. -/
public theorem missed_scope :
    ∃ (h : DispatchHandle) (p : Aliases Bool h) (scope : Fin 2 → Set Bool),
      p.Shared ∧ (p.ledger 2).read h.key = .terminal (.succeeded .empty) ∧
      NoNewOutstanding p.actual Set.univ 2 ∧
      (∀ a, scope a ∩ (p.actual (2 + a.val)).outstanding = ∅) ∧
      true ∈ (p.actual 3).live := by
  have same : earlier.Shared := fun _ _ _ _ => rfl
  refine ⟨first, earlier, fun _ => {false}, same, rfl,
    earlier.fenced same (bytes := .empty) rfl, ?_, rfl, rfl⟩
  intro a
  ext x
  cases x <;> simp [earlier, Inventory.outstanding]

private def copied : Aliases Unit first where
  ledger _ := successful
  steps _ := .refl
  writer a _ := if a = 0 then successful else pendingLedger
  inserted a i _ := a = 1 ∧ i = 0
  pending := by rintro _ _ _ ⟨rfl, rfl⟩; rfl
  actual i := ⟨∅, {_run | 0 < i}⟩
  issued := by
    intro i x _ prior
    change ¬0 < i at prior
    exact ⟨1, rfl, by omega⟩
  starts := by intro _ _ h; cases h

/-- A second listener on a writable pre-commit copy can issue the same
dispatch after the original ledger sees success and an empty inventory. -/
public theorem copied_writer :
    ∃ (h : DispatchHandle) (p : Aliases Unit h),
      (p.ledger 0).read h.key = .terminal (.succeeded .empty) ∧
      (p.actual 0).outstanding = ∅ ∧ p.inserted 1 0 () ∧
      ¬p.Shared ∧ ¬NoNewOutstanding p.actual Set.univ 0 := by
  have fail : ¬NoNewOutstanding copied.actual Set.univ 0 := by
    intro fence
    have old := fence 0 le_rfl
      (show () ∈ Set.univ ∩ (copied.actual 1).outstanding from ⟨trivial, .inr (Nat.zero_lt_succ 0)⟩)
    rcases old with old | old
    · cases old
    · exact (Nat.lt_irrefl 0) old
  refine ⟨first, copied, rfl, ?_, ⟨rfl, rfl⟩,
    fun same => fail (copied.fenced same (bytes := .empty) rfl), fail⟩
  simp [copied, Inventory.outstanding]

end Aliases

end Hydra.Agent.Grpc.Joint
