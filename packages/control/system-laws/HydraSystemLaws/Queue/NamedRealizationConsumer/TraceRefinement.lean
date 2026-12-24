module

public import HydraWorkerLaws.WorkerDispatch.Observation
public import HydraWorkerLaws.WorkerDispatch.Retirement
public import HydraWorkerLaws.ExecutionAuthority.Settlement
public import HydraWorkerLaws.SupervisedExecution
public import HydraWorkerRpcLaws.WorkerDispatch.Grpc.NamedControl

/-!
# Controller-worker trace refinement

Compose controller dispatch/retirement traces, paired gRPC listener
invocations, managed quiescence confirmation, and supervised drain receipts
for a single dispatch handle and execution occurrence.
-/

namespace Hydra.Controller.NamedRealizationConsumer.TraceRefinement

open Hydra.Agent
open Hydra.Agent.Control (CompletionReply DispatchHandle Evidence Snapshot)
open Hydra.Agent.ExecutionAuthority (Settlement Worker)
open Hydra.Agent.ExecutionAuthority.Worker (QuietRead confirm_pending_quiescent)
open Hydra.Agent.SupervisedExecution (Binding Executor Fence Join check)
open Hydra.Controller.WorkerDispatch
open Hydra.Controller.WorkerDispatch.Client.NamedControl (Listener Paired Permitted)
open Hydra.WorkerExecution (StartResult)
open Hydra.WP (World)

local notation "Call" => String → String → ByteArray → IO _root_.Grpc.CallResult

/-- An observed controller `advance` that reaches `Start` paired against an
installed gRPC listener attributes the `Bind`, initial `Observe`, and `Start`
exchanges to the exact dispatch handle and serving worker; on `.started` with
a journaled worker it also records acquisition and handoff boundaries. -/
public theorem start_paired_trace
    {client : Client} {grant : Grant} {accept : Evidence → IO Bool}
    {snapshot : Snapshot} {result : StartResult} {completion : Option CompletionReply}
    {s t : World}
    {l : Listener} {server : _root_.Grpc.Server} {call : Call}
    {scope : String} {a b u0 t0 : World}
    (adv : client.advance grant accept s =
      .ok (.ok (.observed (some snapshot) (some result) completion)) t)
    (pair : Paired server call ⟨grant.handle, .start⟩ scope a b u0 t0)
    (installed : l.Installed server) (active : scope.isEmpty = false)
    (received : (ScopedTransport.viaGrpc call).send scope grant.handle .start a =
      .mk (.ok (.start result)) b) :
    snapshot.replyFitsPhase = true ∧
    (∃ b0 u v,
      Sent client grant.handle .bind (.binding .bound) s b0 ∧
      CheckedBeforeObservation client grant.handle snapshot (some result) b0 u ∧
      Sent client grant.handle .observe (.observation (some snapshot)) u v ∧
      Proposal client grant.handle accept snapshot completion v t) ∧
    ∃ u1,
      Permitted l ⟨grant.handle, .start⟩ scope u0 u1 ∧
      l.worker.start grant.handle u1 = .ok result t0 ∧
      (result = .started → l.worker.Journaled →
        ∃ acquired submitted,
          l.worker.Acquired grant.handle acquired submitted ∧
          l.worker.Handoff grant.handle u1 acquired submitted t0) :=
  let obs := advance_observed_iff.mp adv
  let srv := pair.start installed active received
  ⟨obs.1, obs.2, srv⟩

/-- A positive controller `retire` yields the ordered `Bind`, `Revoke`,
`ConfirmQuiescence`, and `Settle` sequence; confirming quiescence from a
pending cache entry into the `Settle` exchange entry state `u0` forces a
managed `RetirementRoute` and `QuietRead`, and pairing the `Settle` exchange
attributes settlement to `l.worker.settle`. -/
public theorem retirement_paired_trace
    {client : Client} {grant : Grant} {result : Settlement} {s t : World}
    {l : Listener} {server : _root_.Grpc.Server} {call : Call}
    {scope : String} {a b u0 t0 v0 vRead : World}
    (retired : client.retire grant s = .ok (.ok (.settlement result)) t)
    (confirmOk : l.worker.confirmQuiescence grant.handle v0 = .ok (some .quiescent) u0)
    (pending : l.worker.PendingConfirmation grant.handle v0 vRead)
    (pair : Paired server call ⟨grant.handle, .settle⟩ scope a b u0 t0)
    (installed : l.Installed server) (active : scope.isEmpty = false)
    (received : (ScopedTransport.viaGrpc call).send scope grant.handle .settle a =
      .mk (.ok (.settlement result)) b) :
    (∃ u, GrpcHistory.BeforeSettlement client grant.handle s u ∧
      Sent client grant.handle .settle (.settlement result) u t) ∧
    (∃ launches journal boundary,
      l.worker.RetirementRoute launches journal boundary ∧
      QuietRead grant.handle launches journal boundary vRead) ∧
    ∃ u1, Permitted l ⟨grant.handle, .settle⟩ scope u0 u1 ∧
      l.worker.settle grant.handle u1 = .ok result t0 :=
  ⟨GrpcHistory.retire_sent retired,
   confirm_pending_quiescent confirmOk pending,
   pair.settle installed active received⟩

/-- Supervised quiescence confirmation traces either to a quiescent cache read
or to matching `Executor.Evidence` on the exact binding `⟨executor.managed.identity h, h⟩`
and fence; whenever that supervised fence and join receipt match, the fenced
physical history remains empty at every later settlement cut. -/
public theorem supervised_quiescence_covers_effect
    {Output Decision Physical : Type}
    {executor : Executor UInt64 UInt64 String Output}
    {worker : Worker UInt64 UInt64 String Output Decision}
    {boundary : ExecutionAuthority.ManagedExecution UInt64 UInt64 String Output}
    {h : DispatchHandle} {launches journal} {s t : World}
    (route : worker.RetirementRoute launches journal boundary)
    (identity : boundary.identity h = executor.managed.identity h)
    (supervised : boundary.quiesce = executor.managed.quiesce)
    (confirmed : worker.confirmQuiescence h s = .ok (some .quiescent) t)
    {closed : Fence UInt64 UInt64 String} {joined : Join UInt64 UInt64 String}
    {receipt : Recovery.Quiescence}
    (accepted : check ⟨executor.managed.identity h, h⟩ closed joined = some receipt)
    (history : Nat → Hydra.WorkerRecovery.Inventory Physical)
    {observedAt effect : Nat}
    (fenced : closed.binding = ⟨executor.managed.identity h, h⟩ →
      Hydra.WorkerRecovery.RoutedQuiescence.NoNewOutstanding history Set.univ observedAt)
    (drained : joined.binding = ⟨executor.managed.identity h, h⟩ → joined.fence = closed.reference →
      (history observedAt).outstanding = ∅)
    (later : observedAt ≤ effect) :
    (∃ v phase, worker.ConfirmationRead h s v phase ∧
      (phase = .quiescent ∨ executor.Evidence h launches journal v)) ∧
    (history effect).outstanding = ∅ :=
  ⟨executor.confirmed route identity supervised confirmed,
   Hydra.Agent.SupervisedExecution.checked_quiet_at_effect accepted history fenced drained later⟩

end Hydra.Controller.NamedRealizationConsumer.TraceRefinement
