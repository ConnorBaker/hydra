module

public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
public import HydraCompletionPostgres.ResourceReserved.Decision
public import HydraQueuePostgres.RegistrationAdmission.Identity
public import HydraWorker.Control
import all HydraCompletionPostgres.ResourceReserved
import all HydraCompletionPostgres.ResourceReserved.Decision
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionPostgres.Evidence
import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
public import HydraQueuePostgresLaws.NamedRealizationConsumer
public import HydraQueuePostgresLaws.RegistrationAdmission
public import HydraQueuePostgresLaws.RegistrationAdmission.Identity
public import HydraCompletionPostgresLaws.ResourceReserved.Decision

namespace Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation

open Hydra.Completion ResourceReservedPostgres Hydra.Agent.Control

open DurableQueue PostgresAdmission

open RealizationHandoff (SelectedIntent)

open Std.Do Hydra.WP

set_option experimental.vcgen true

local notation "Tx" => Hydra.Sql.Postgres.Transaction

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- A successful observation uses the exact retained selection and checked
placement, then reads the managed decision under that same roster. -/
public def Confirmed (r : Reader) (item : SelectedIntent) (call : Decision.Call)
    (s : Token) (view : Decision.View) (t : Token) : Prop :=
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
    (s : Token) (result : Evidence (dispatch call assignment)) (t : Token) : Prop :=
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

end Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation
