module

public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.PlacementSet
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.Result
public import HydraQueuePostgres.RegistrationAdmission.PlacementSet
public import HydraCompletionPostgres.ResourceReserved.Decision
public import HydraQueuePostgres.RegistrationAdmission.Identity
public import HydraWorker.Control
public import HydraWorker.ReservationScope.Core
public import HydraFoundationProof.WP
import all HydraCompletionPostgres.ResourceReserved
import all HydraCompletionPostgres.ResourceReserved.Decision
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionPostgres.Evidence
import all HydraQueuePostgres.RegistrationAdmission.PlacementSet
import all HydraQueuePostgres.RegistrationAdmission.Enrollment
import all HydraQueuePostgres.RegistrationAdmission.Identity
import all HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
import all HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.PlacementSet
import all HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.Result
public import HydraQueuePostgresLaws.NamedRealizationConsumer
public import HydraQueuePostgresLaws.RegistrationAdmission
public import HydraCompletionPostgresLaws.ResourceReserved.Decision

namespace Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation

open Hydra.Completion ResourceReservedPostgres Hydra.Agent.Control
open DurableQueue PostgresAdmission
open RealizationHandoff (SelectedIntent)
open Std.Do Hydra.WP

set_option experimental.vcgen true

section Base

local notation "Tx" => Hydra.Sql.Postgres.Transaction

/-- A successful observation uses the exact retained selection and checked
placement, then reads the managed decision under that same roster. -/
public def Confirmed (r : Reader) (item : SelectedIntent) (call : Decision.Call)
    (s : World) (view : Decision.View) (t : World) : Prop :=
    let orig := originalCall call
    (∃ original u v, r.enrollment orig s = .ok (some original) u ∧
      original.entry = .realization item ∧
      PostgresEnrollment.check (r.registration orig) r.scope.binding r.config.limits
        (.realization item) original.id original.worker orig none u = .ok true v ∧
      Decision.read r.tx r.config.pin r.config.pool r.config.limits call .managedWarm v = .ok view t) ∧
    (view.winner = none ∨
      (view.winner.map (·.row.call) = some call ∧
       view.receipt = some (.recorded (.granted (expectedAssignment call)))))

/-- The progress reader confirms the original selection and comparison. -/
public theorem observed {r : Reader} {item call s view t}
    (ok : progress r item call s = .ok view t) :
    Confirmed r item call s view t := by
  apply Triple.of_ok ok
  unfold progress
  vcgen
  · subst_vars
    exact ⟨⟨_, _, _, by assumption, by assumption, by assumption, by assumption⟩, by assumption⟩

/-- Successful authority belongs to the exact first call. Its charge
reports the hold at the decision read, independently of logical success. -/
public theorem winner {r : Reader} {item call s view t assignment}
    (ok : progress r item call s = .ok view t)
    (success : view.entry = .terminal assignment .succeeded) :
    ∃ grant, view.winner = some grant ∧ grant.row.call = call ∧
      grant.row.assignment = assignment ∧ assignment = expectedAssignment call ∧
      view.charged = some grant.held := by
  obtain ⟨⟨_, _, _, _, _, _, read⟩, matched⟩ := observed ok
  have valid := Decision.read_consistent read
  rcases matched with absent | ⟨same, receipt⟩
  · simp [Decision.consistent, absent, success, Authorized.Entry.assignment] at valid
  obtain ⟨g, found, assigned, exact | previous⟩ := Decision.granted valid receipt
  · rw [success] at assigned
    have eq : assignment = g.row.assignment := Option.some.inj assigned
    exact ⟨g, found, exact.1, eq.symm, eq.trans exact.2.1.symm, exact.2.2⟩
  · rw [found] at same
    exact False.elim (previous.1 (congrArg (·.operation) (Option.some.inj same)))

/-- Every returned result came from the successful assignment and
the supplied decoder on the exact receipt read after that decision. -/
public def Recorded {Evidence : DispatchHandle → Type}
    (decode : ∀ h, ByteArray → Option (Evidence h)) (r : Reader) (item : SelectedIntent)
    (call : Decision.Call) (assignment : Authorized.Assignment)
    (s : World) (result : Evidence (dispatch call assignment)) (t : World) : Prop :=
    ∃ view u bytes, progress r item call s = .ok view u ∧
      view.entry = .terminal assignment .succeeded ∧
      receipt r call.key u = .ok (.terminal (.succeeded bytes)) t ∧
      decode (dispatch call assignment) bytes = some result

/-- A decoded receipt requires both ordered observations. -/
public theorem recorded {Evidence : DispatchHandle → Type}
    {decode : ∀ h, ByteArray → Option (Evidence h)} {r item call assignment s result t}
    (ok : readResult decode r item call assignment s = .ok (some result) t) :
    Recorded decode r item call assignment s result t := by
  apply Triple.of_ok ok
  unfold readResult
  vcgen
  · subst_vars
    refine ⟨_, _, _, by assumption, by assumption, by assumption, ?_⟩
    grind
  · grind

end Base

section PlacementSet

open NamedEvaluationMaterialization

local notation "Input" => PlacementSet.Discovery.Input

local notation "Scope" => PostgresRegistration.Cursor.Scope

variable {r : Rule} {limits : Array ResourceReservation.Limit} {item : SelectedIntent} {key : Key}

/-- A returned winner occupies exactly one registered index at its exact
assignment. No competing alternative can have the same operation, even after
retirement and replanning. -/
public theorem Observation.unique (o : Observation r limits item key) {i grant}
    (chosen : o.winner = some (i, grant)) :
    grant.row.call = callAt (o.inputs i).call grant.row.assignment ∧
    grant.row.call.key = key ∧
    (o.inputs i).intent = item ∧
    grant.row.call.operation = (o.inputs i).call.operation ∧
    grant.row.call.request.claimant = (o.inputs i).call.request.claimant ∧
    (grant.row.assignment = 0 → (o.views i).charged = some grant.held) ∧
    ∀ j, (o.inputs j).call.operation = grant.row.call.operation ↔ j = i := by
  have selected := o.selected
  rw [chosen] at selected
  obtain ⟨_, ⟨same, atZero⟩, _⟩ := selected
  obtain ⟨_, _, exact, _, _, atKey, _⟩ := o.discovery.enrolled o.original i
  have keyEq : grant.row.call.key = key := by
    rw [same]; cases grant.row.assignment <;> simp [callAt, atKey]
  have opEq : grant.row.call.operation = (o.inputs i).call.operation := by
    rw [same]; cases grant.row.assignment <;> simp [callAt]
  have clEq : grant.row.call.request.claimant = (o.inputs i).call.request.claimant := by
    rw [same]; cases grant.row.assignment <;> simp [callAt]
  refine ⟨same, keyEq, exact, opEq, clEq, fun h0 => (atZero h0).2, ?_⟩
  intro j
  rw [opEq]
  exact ⟨fun equal => Classical.byContradiction fun different =>
    (o.discovery.separate o.original different).2.1 equal, fun e => by rw [e]⟩

/-- No stored grant means no assigned worker, even with refused operations. -/
public theorem Observation.waiting (o : Observation r limits item key) (noneYet : o.winner = none) :
    (o.entry = .unknown ∨ o.entry = .pending none) ∧ ∀ i, Unchosen (o.views i) := by
  have selected := o.selected
  rw [noneYet] at selected
  obtain ⟨unassigned, rest⟩ := selected
  refine ⟨?_, rest⟩
  cases e : o.entry <;> simp [e, Authorized.Entry.assignment] at unassigned ⊢
  exact unassigned

/-- The initial authenticated lookup and the final grouped decision reply.
The SQL semantics of the protected reader remain an adapter obligation. -/
public def Observed (read : String → IO String) (c : Identity.Config) (history scope : String)
    (rule : Rule) (expected : SelectedIntent) (k : Key)
    (o : Observation rule c.limits expected k) (u v : World) : Prop :=
  let tx : Sql.Postgres.Transaction := fun sql _ => read sql
  let s := Identity.scope tx tx c .managedWarm
  let w := HeldPage.window c.pin c.pool c.limits k.request k.request .managedWarm
  ∃ d : PlacementSet.Discovery rule c.limits expected expected,
  ∃ inputs, ∃ formed : d.inputs k = .ok inputs, ∃ a sql b text z views,
    PostgresEnrollment.lookup (Identity.read tx c) k none u = .ok (some (.realization expected)) a ∧
    PlacementSet.discover rule c.limits expected expected = .ok d ∧
    statement c s w history scope expected k (Array.ofFn inputs) a = .ok sql b ∧
    read sql b = .ok text z ∧ parse (r := rule) w inputs text z = .ok views v ∧
    classify d inputs formed views = .ok o

/-- Successful observation checked the supplied intent at the original
key and classified one response containing all comparison indices. -/
public theorem observedGroup {read c history scope rule expected k o u v}
    (ok : observe read c history scope rule expected k u = .ok o v) :
    Observed read c history scope rule expected k o u v := by
  unfold Observed
  apply Triple.of_ok ok
  unfold observe
  vcgen
  · subst_vars
    rename_i d1 hdisc hin _ _ _ _ _ _ _ _ _ _ _ _ _
    cases d1.exact
    refine ⟨_, hin.1, hin.2, _, _, _, _, _, _, by assumption, ?_, by assumption,
      by assumption, by assumption, by assumption⟩
    rw [hdisc]

end PlacementSet

section Result

open NamedEvaluationMaterialization

variable {Evidence : DispatchHandle → Type} {rule : Rule} {limits : Array ResourceReservation.Limit}
  {item : SelectedIntent} {key : Key}

/-- A returned result joins the original grouped observation to a later
successful receipt read. Withheld responses ended at the grouped read. -/
public theorem placementResult_read {decode : ∀ h, ByteArray → Option (Evidence h)}
    {read c history scope s t}
    {o : Observation rule c.limits item key} {result : Option (PlacementResult Evidence o)}
    (ok : readPlacementResult decode read c history scope rule item key s = .ok ⟨o, result⟩ t) :
    ∃ u : World, Observed read c history scope rule item key o s u ∧
      match (generalizing := false) result with
      | none => (∀ i g, o.winner = some (i, g) → o.entry ≠ .terminal g.row.assignment .succeeded) ∧ u = t
      | some r =>
        r.grant.row.call = callAt (o.inputs r.index).call r.grant.row.assignment ∧
        r.grant.row.call.key = key ∧
        r.grant.row.call.operation = (o.inputs r.index).call.operation ∧
        r.grant.row.call.request.claimant = (o.inputs r.index).call.request.claimant ∧
        Recorded decode (resultReader read c) item r.grant.row.call r.grant.row.assignment u r.evidence t := by
  apply Triple.of_ok ok
  unfold readPlacementResult
  vcgen
  · rename_i u hobs hwin hsig htok
    have noneWin : o.winner = none := by cases h : o.winner <;> simp [h] at hwin; rfl
    cases hsig
    exact ⟨u, observedGroup hobs, (fun _ _ h => by rw [noneWin] at h; cases h), htok⟩
  · rename_i u hobs i grant chosen hwin hsucc u' hread res hres hsig htok
    obtain ⟨same, address, _, opEq, clEq, _, _⟩ := o.unique chosen
    subst hres htok
    cases hsig
    exact ⟨u, observedGroup hobs, same, address, opEq, clEq, recorded hread⟩
  · rename_i u hobs i grant chosen hwin hnot hsig htok
    cases hsig
    refine ⟨u, observedGroup hobs, fun i' g' h => ?_, htok⟩
    rw [chosen] at h
    cases h
    exact hnot

end Result

end Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation
