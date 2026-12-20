module

public import HydraSemantics.BackendSubstitution
public import HydraAuthorityLaws.CompletionFailover
import all HydraCompletionApi.Completion
import all HydraSemantics.BackendSubstitution

namespace Hydra.BackendSubstitution

open Cslib

section Completion

open Hydra.Completion (History Key Observation)

/-- One atomic authoritative read observes its exact generation and answer.
This backend allows reads in the caller's scope at a fixed snapshot. -/
public def completionReads (history : History) (scope : Set Key) :
    LTS Unit (Option (Key × Observation)) where
  Tr _ action _ :=
    match action with
    | none => False
    | some (key, answer) => key ∈ scope ∧ answer = history.read key

private theorem completionReads_eq (before after : History) (scope : Set Key)
    (agree : ∀ key ∈ scope, before.read key = after.read key) :
    completionReads before scope = completionReads after scope := by
  apply LTS.ext
  funext _ action _
  cases action with
  | none => rfl
  | some action =>
    change (action.1 ∈ scope ∧ action.2 = before.read action.1) =
      (action.1 ∈ scope ∧ action.2 = after.read action.1)
    apply propext
    constructor
    · rintro ⟨owned, answer⟩
      exact ⟨owned, answer.trans (agree _ owned)⟩
    · rintro ⟨owned, answer⟩
      exact ⟨owned, answer.trans (agree _ owned).symm⟩

/-- Across covered journal promotion, any client that rereads only already
terminal decisions has the same finite read-context traces. The client may
make arbitrary private steps, retry the read, or publish its observations.
The promotion premises concern the protected log and the actually serving
snapshot. The operation describes reads once those snapshots serve the client. -/
public theorem protected_completion_reads {OperationId Claimant Descriptor : Type*}
    [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    {acknowledged protectedLog promoted served : Hydra.Completion.Journal OperationId Claimant Descriptor}
    (protects : acknowledged <+: protectedLog) (promotion : protectedLog <+: promoted)
    (serving : promoted <+: served) (scope : Set Key)
    (terminal : ∀ key ∈ scope, ∃ outcome, acknowledged.recover.authority.history.read key = .terminal outcome)
    (client : LTS Client (Option ((Key × Observation) ⊕ Local))) (state : Client) :
    observations (connect client (completionReads acknowledged.recover.authority.history scope)) (state, ()) =
      observations (connect client (completionReads served.recover.authority.history scope)) (state, ()) := by
  have retained := (Hydra.Completion.Journal.Failover.acknowledged_observations_survive protects promotion serving).2
  suffices same : completionReads acknowledged.recover.authority.history scope =
      completionReads served.recover.authority.history scope by rw [same]
  apply completionReads_eq
  intro key owned
  obtain ⟨outcome, before⟩ := terminal key owned
  have after : served.recover.authority.history.read key = .terminal outcome :=
    retained (a := (key, outcome)) before
  exact before.trans after.symm

/-- An in-scope change of observed answer can be detected by one read. The
observed label retains the generation even when answers agree elsewhere. -/
public theorem changed_completion_read_distinguished (before after : History) (scope : Set Key)
    (key : Key) (owned : key ∈ scope) (changed : before.read key ≠ after.read key) :
    [(key, before.read key)] ∈ observations (completionReads before scope) () ∧
      [(key, before.read key)] ∉ observations (completionReads after scope) () := by
  refine ⟨⟨(), .stepL (.single ⟨owned, rfl⟩) (.refl _ _)⟩, ?_⟩
  rintro ⟨finish, trace⟩
  obtain ⟨next, step, _⟩ := (observes_cons _ () finish _ []).mp trace
  obtain ⟨_, _, _, read, _⟩ := (visible_step_iff _ () next _).mp step
  exact changed read.2

end Completion

end Hydra.BackendSubstitution
