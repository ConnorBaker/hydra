module

public import HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
public import HydraQueuePostgres.NamedEvaluationMaterialization.Early
public import HydraWorker.NamedAuthority
public import HydraWorker.ReservationScope.Core
public import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Early

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.ManagedWarm

open Hydra.Evaluator Hydra.Completion DurableQueue RemoteEvaluationWork Checkpoint
  Hydra.WP Std.WP

open RealizationHandoff (SelectedIntent)

open Lean (toJson)

local notation "Tx" => Hydra.Sql.Postgres.Transaction

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

local notation "Offer" => LiveAdmission.Placement UInt64 UInt64 String

local notation "Token" => World

/-- An exact observation of the grant-bound row and its attribution,
followed by the immutable enrollment and the independent by-key answer. -/
public def Confirmed (l : Link) (render : Render) (g : Grant) {id : JournalAuthority.Id}
    (route : Protected ε id) (item : SelectedIntent) (child : Call) (s t : Token) : Prop :=
  let read := PostgresAdmission.Identity.read l.destination.source l.destination.config
  ∃ work a sql reply snapshot page offer u v w x,
    prepare l g route s = .ok work a ∧
    latestStatement l.policy g = .ok sql ∧ l.tx sql true a = .ok reply u ∧
    parse reply = .ok snapshot ∧ lastPage work snapshot = .ok page ∧
    classify l render g page = .ok item ∧ Early.validateOffer l.destination.config l.rule item u = .ok offer v ∧
    child = proposal child.key offer ∧
    PostgresAdmission.Enrollment.recover (writer l) l.target child v = .ok (some (expected item offer)) w ∧
    PostgresEnrollment.lookup (PostgresAdmission.atKey read child) child.key none w =
      .ok (some (.realization item)) x ∧
    ∃ offers y, (PostgresEnrollment.Entry.realization item).offers l.target.limits x = .ok offers y ∧
      (∃ p ∈ offers, p.id = offer.id ∧ p.worker = offer.worker ∧ p.operation = child.operation ∧
        p.claimant = child.request.claimant ∧ p.descriptor = child.request.descriptor) ∧
      ∃ view z, l.target.binding.observe y = .ok view z ∧ l.target.binding.permitted view ∧
        l.target.binding.authorize z = .ok l.target.binding.expected t

/-- The retained proposal and current registration agree on exactly the
intent reconstructed from the evaluator checkpoint, at the requested key. -/
public theorem recovered {l : Link} {render g} {id : JournalAuthority.Id} {route : Protected ε id}
    {key s item child t}
    (ok : recover l render g route key s = .ok (item, child) t) :
    child.key = key ∧ child.request.expected = none ∧
    Confirmed l render g route item child s t := by
  apply Triple.of_ok ok
  unfold recover check
  set_option experimental.vcgen true in vcgen
  all_goals try (exfalso; grind)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by assumption : (item, proposal _ _) = (_, _))
    rfl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by assumption : (item, proposal _ _) = (_, _))
    rfl
  · subst_vars
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by assumption : (item, proposal _ _) = (_, _))
    obtain ⟨_, _, _, _, _, found, offers, fresh, exactOffer, observed, permitted, authorized⟩ :=
      PostgresEnrollment.checked (by assumption)
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, by assumption, by assumption, by assumption,
      by assumption, by assumption, by assumption, by assumption, rfl, by assumption,
      found, _, _, offers, exactOffer, _, _, observed, permitted, authorized⟩

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.ManagedWarm
