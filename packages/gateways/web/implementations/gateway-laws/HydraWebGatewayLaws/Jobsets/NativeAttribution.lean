module

public import HydraRegistryLaws.Execution.RealizationRegistration
public import HydraEvaluationApi.Journal
public import HydraRegistryLaws.Protocol.JobsetRegistration.AllocationHistory
public import HydraWorkerServer.Grpc.Completion
public import HydraCompletionApi.EvidencedCompletion
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraWorkerLaws.ExecutionAuthority.Report
public import HydraNixExecutionLaws.NativeResult
public import HydraWorkerServerLaws.Grpc
public import HydraWorkerServerLaws.Grpc.Completion
import all HydraRegistryLaws.Execution.RealizationRegistration
import all HydraRegistryRealizationApi.Types
import all HydraEvaluationApi.Journal

/-! Attribution of native success references across recovery. The adapter
must supply each local observation, including the evaluator record and
winning worker grant. Descriptor interpretation, report correspondence,
actual launches and current destination retention are separate obligations. -/

namespace Hydra.Web.Jobsets.NativeAttribution

open Hydra.Agent Hydra.Completion Hydra.Protocol.JobsetRegistration
open Hydra.Controller.JobsetRunRegistry (Allocation Run)
open Hydra.Evaluator.Journal (Attempt)
open Hydra.Agent.ExecutionAuthority.CompletionHistory (Ledger)

public abbrev Address := ByteArray × ByteArray
public abbrev Command := Service.Command Address ByteArray ByteArray
public abbrev Registry := Realization.Registration.State Attempt (List String) String ByteArray
public abbrev Intent := Realization.Registration.Intent Attempt (List String) String ByteArray
public abbrev Evaluations := GrantRecovery.State UInt64 UInt64 String

/-- Four observations within one configured registration and grant scope.
They can advance independently across a replacement. -/
public structure Cut where
  calls : List Command
  evaluations : Evaluations
  intents : Registry
  worker : Ledger

/-- One scoped trigger, a segmented selection and a decoded native reference.
The evaluator and worker use separate key spaces. -/
public structure Sample where
  address : Address
  run : Run ByteArray ByteArray
  evaluation : GrantRecovery.Request UInt64 String
  assignment : Nat
  name : List String
  output : String
  ordinal : Nat
  evidence : ByteArray
  prior : Option Nat
  handle : NativeResult.Dispatch
  bytes : ByteArray
  receipt : NativeResult.Receipt handle

public def Sample.attemptKey (x : Sample) : Key := ⟨x.run.attempt.invocation, x.run.attempt.number⟩
public def Sample.origin (x : Sample) : Realization.Registration.Origin Attempt (List String) String :=
  ⟨x.run.attempt, x.name, x.output⟩

/-- Local observations required from a gateway using the single evaluator
route. Its first operation is zero. The worker must have won its assignment.
No comparison across gateway observations occurs here. -/
public structure Seen (a : Allocation) (s : Cut) (x : Sample) : Prop where
  registered : (AllocationHistory.recover a s.calls).history x.address = some x.run
  evaluator : s.evaluations.records (x.attemptKey, 0) = some ⟨x.evaluation, .granted x.assignment⟩
  selection : s.intents.bindings x.origin = some ⟨x.ordinal, x.evidence, x.handle.key⟩
  granted : s.worker.authority.records (x.handle.key, x.handle.dispatch.operation) =
    some ⟨⟨x.handle.dispatch.claimant, x.prior, x.handle.dispatch.descriptor⟩,
      .granted x.handle.dispatch.assignment⟩
  winner : s.worker.authority.authority x.handle.key = .terminal x.handle.dispatch.assignment .succeeded
  terminal : s.worker.read x.handle.key = .terminal (.succeeded x.bytes)
  decoded : NativeResult.read x.handle x.bytes = some x.receipt
  descriptor : ∃ expected, LaunchDescriptor.decode x.handle.dispatch.descriptor = .ok (.exact expected) ∧
    expected.outputName = x.output

public def updates (upper : Nat) (s t : Registry) : Prop := ∃ i : Intent, (s.ensure upper i).2 = t

/-- Finite extensions of each history. Unchanged authorities may stutter. -/
public structure Extends (upper : Nat) (s t : Cut) : Prop where
  trigger : s.calls <+: t.calls
  evaluation : Relation.ReflTransGen GrantRecovery.State.Step s.evaluations t.evaluations
  selections : Relation.ReflTransGen (updates upper) s.intents t.intents
  completion : Relation.ReflTransGen ExecutionAuthority.CompletionHistory.Step s.worker t.worker

private theorem kept {upper : Nat} {s t : Registry} {origin binding}
    (suffix : Relation.ReflTransGen (updates upper) s t) (valid : s.Valid)
    (found : s.bindings origin = some binding) :
    t.Valid ∧ t.bindings origin = some binding := by
  induction suffix with
  | refl => exact ⟨valid, found⟩
  | tail _ step ih =>
    obtain ⟨i, rfl⟩ := step
    exact ⟨Realization.Registration.State.ensure_preserves_valid _ upper i ih.1,
      Realization.Registration.State.binding_preserved _ upper i _ _ ih.2⟩

public def SameRequest (x y : Sample) : Prop :=
  x.address = y.address ∧ x.name = y.name ∧ x.output = y.output

public def Exact (x y : Sample) : Prop :=
  SameRequest x y ∧ x.run = y.run ∧ x.evaluation = y.evaluation ∧ x.assignment = y.assignment ∧
    x.ordinal = y.ordinal ∧ x.evidence = y.evidence ∧ x.prior = y.prior ∧ x.handle = y.handle ∧
    x.bytes = y.bytes ∧ x.receipt.result = y.receipt.result

variable {a : Allocation} {s t : Cut} {x y : Sample} {upper : Nat}

/-- The reported output is the name requested by the original selection. -/
public theorem Seen.output (seen : Seen a s x) : x.receipt.result.outputName = x.output := by
  obtain ⟨expected, decoded, name⟩ := seen.descriptor
  exact (x.receipt.known_output decoded).2.1.trans name

private theorem projected {u v : Ledger}
    (steps : Relation.ReflTransGen ExecutionAuthority.CompletionHistory.Step u v) :
    Relation.ReflTransGen GrantRecovery.State.Step u.authority v.authority := by
  induction steps with
  | refl => exact .refl
  | @tail w _ _ step ih =>
    cases step with
    | reserve k => exact ih.tail (.reserve _ k)
    | grant k op req => exact ih.tail (.grant _ k op req)
    | resolve k c n decision =>
      rw [Evidenced.State.resolve_forget]
      exact ih.tail (.resolve _ k c n decision.status)

/-- Every historical observation survives, including the winning assignment.
No successful second read or continued physical availability is required. -/
public theorem Seen.retained (seen : Seen a s x) (steps : Extends upper s t) (valid : s.intents.Valid) :
    Seen a t x := by
  have suffix := projected steps.completion
  exact ⟨AllocationHistory.persists steps.trigger seen.registered,
    GrantRecovery.State.records_survive_steps steps.evaluation seen.evaluator,
    (kept steps.selections valid seen.selection).2,
    GrantRecovery.State.records_survive_steps suffix seen.granted,
    (ExecutionAuthority.Worker.Report.keep seen.winner suffix).1,
    ExecutionAuthority.CompletionHistory.retained steps.completion seen.terminal,
    seen.decoded, seen.descriptor⟩


/-- Repeating a scoped trigger and selection fixes the original registration,
both grants, selected report evidence, terminal reference and decoded result.
No identity of bytes, descriptors or paths is required between the reads. -/
public theorem recovered (first : Seen a s x) (second : Seen a t y) (steps : Extends upper s t)
    (valid : s.intents.Valid) (same : SameRequest x y) : Exact x y := by
  have preserved := first.retained steps valid
  have stored := preserved.registered
  rw [same.1] at stored
  have run := Option.some.inj (stored.symm.trans second.registered)
  have grant := preserved.evaluator
  have key : x.attemptKey = y.attemptKey := by simp only [Sample.attemptKey, run]
  rw [key] at grant
  have eq := Option.some.inj (grant.symm.trans second.evaluator)
  simp only [Semantics.WithReceipts.Record.mk.injEq, GrantRecovery.Receipt.granted.injEq] at eq
  have selected := preserved.selection
  have origin : x.origin = y.origin := by simp only [Sample.origin, run, same.2.1, same.2.2]
  rw [origin] at selected
  have bound := Option.some.inj (selected.symm.trans second.selection)
  simp only [Realization.Registration.Binding.mk.injEq] at bound
  have accepted := preserved.terminal
  rw [bound.2.2] at accepted
  have bytes := (Evidenced.Decision.succeeded.inj (Evidenced.Observation.terminal.inj
    (accepted.symm.trans second.terminal)))
  have decoded := first.decoded
  rw [bytes] at decoded
  have matchResult := Hydra.Agent.Grpc.Completion.read_unique decoded second.decoded
  have saved := preserved.granted
  rw [matchResult.1] at saved
  have prior := Option.some.inj (saved.symm.trans second.granted)
  simp only [Semantics.WithReceipts.Record.mk.injEq, GrantRecovery.Request.mk.injEq, true_and, and_true] at prior
  exact ⟨same, run, eq.1, eq.2, bound.1, bound.2.1, prior, matchResult.1, bytes, matchResult.2⟩

/-- Conversely the same terminal reference can belong to only one original
scoped trigger and selection across protected cuts. -/
public theorem identifies
    (first : Seen a s x) (second : Seen a t y) (steps : Extends upper s t)
    (valid : s.intents.Valid) (same : x.bytes = y.bytes) : Exact x y := by
  have decoded := first.decoded
  rw [same] at decoded
  have matchResult := Hydra.Agent.Grpc.Completion.read_unique decoded second.decoded
  obtain ⟨safe, selected⟩ := kept steps.selections valid first.selection
  have origin := safe.2 _ _ _ _ selected second.selection (congrArg (·.key) matchResult.1)
  simp only [Sample.origin, Realization.Registration.Origin.mk.injEq] at origin
  obtain ⟨owner, ranges, allocation⟩ := a.exists_reserve
  have run := AllocationHistory.same_invocation allocation allocation (fun _ => .inl steps.trigger)
    first.registered second.registered (congrArg Attempt.invocation origin.1)
  exact recovered first second steps valid ⟨run.2.1, origin.2⟩

/-- Identical evidence, name and output across two attempts. A fresh registry
from a stale empty cut can hand out the same worker key to another run.
A registry on the same history instead preserves the first key on replay. -/
public theorem fork_reuses_key (report : ByteArray) :
    let empty : Registry := .empty 0
    let left : Intent := ⟨⟨⟨7, 0⟩, ["ci", "job"], "out"⟩, 0, report⟩
    let right : Intent := {left with origin := {left.origin with attempt := ⟨8, 0⟩}}
    let one := empty.ensure 2 left
    let two := one.2.ensure 2 right
    one.1 = .registered ⟨0, 0⟩ ∧ two.1 = .registered ⟨1, 0⟩ ∧
      (two.2.ensure 2 left).1 = .registered ⟨0, 0⟩ ∧
      (empty.ensure 2 right).1 = .registered ⟨0, 0⟩ := by
  intro empty left right one two
  refine ⟨rfl, rfl, ?_, rfl⟩
  rw [Realization.Registration.State.ensure_replay _ _ _ ⟨0, 0⟩ rfl]

end Hydra.Web.Jobsets.NativeAttribution
