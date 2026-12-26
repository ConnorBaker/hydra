module

public import HydraCompletionPostgres.Promotion
public import HydraCompletionPostgres.PromotionRoute
public import HydraCompletionPostgres.Gate
public import HydraSqlPostgres.Transaction
public import HydraCompletionPromotion.Route
public import HydraCompletionSql.RouteObservation
public import Lean.Data.Json
import all HydraCompletionPostgres.Promotion
import all HydraCompletionPostgres.PromotionRoute
public import HydraFoundationProof.WP
public import HydraCompletionSqlLaws.Codec

namespace Hydra.Completion.Postgres.Promotion

open Lean (FromJson fromJson? Json)
open Hydra.Completion.Promotion Hydra.WP Std.WP
open Hydra.Completion.Postgres.Gate (Connection)

section
set_option experimental.vcgen true

/-- One direct replica sample at the release call. Its pinned database,
optional installation directory, open route and source timeline all refer to the captured read. -/
public def ReadCut.Replayed (cut : ReadCut) (s t : World)
    (applied : Position) (value : String) : Prop :=
  ∃ row, observeReplica cut s = .ok row t ∧
    row.directory = cut.standbyDirectory ∧ row.database = cut.database ∧
    row.systemId = toString cut.plan.systemId ∧
    row.standby = true ∧ row.active = true ∧ row.checkpoint = cut.plan.sourceTimeline ∧
    row.receiving = some cut.plan.sourceTimeline ∧
    (row.target = "current" ∨ row.target = toString cut.plan.sourceTimeline) ∧
    (row.replay >>= lsn?) = some applied.offset ∧
    applied.lineage = s!"postgres:{row.systemId}" ∧ value = cut.value

/-- Every released answer comes from the original scalar read and carries
coverage by the applied position of that same qualifying standby sample. -/
private theorem ReadCut.released {cut : ReadCut} {s t : World}
    {applied : Position} {value : String}
    (ok : cut.release s = .ok (some (applied, value)) t) :
    applied.Covers cut.required ∧ cut.Replayed s t applied value := by
  have ⟨row, read, success⟩ : ∃ row, observeReplica cut s = .ok row t ∧ appliedRead cut row = some (applied, value) := by
    apply Triple.of_ok ok; unfold ReadCut.release; vcgen; subst_vars; exact ⟨_, ‹_›, ‹_›⟩
  simp [appliedRead, Option.bind_eq_some_iff, guard] at success
  obtain ⟨⟨d, db, sys, st, act, cp, rec, tgt⟩, _, parsed, covers, rfl, rfl⟩ := success
  exact ⟨covers, row, read, d, db, sys, st, act, cp, rec,
    Classical.em _ |>.elim Or.inl (fun h => Or.inr (tgt h)), Option.bind_eq_some_iff.mpr parsed, rfl, rfl⟩

/-- The writer batch returned this exact scalar and the following
insertion bound at the expected gate. The caller supplies the physical
session and the interpretation of the trusted SQL. -/
public def ReadCut.Admitted (cut : ReadCut) (plan : Plan) (statement : String)
    (s t : World) (value : String)
    (pin : Option Gate.WriterPin := none) (standbyDirectory : Option String := none) : Prop :=
  cut.plan = plan ∧ cut.standbyDirectory = standbyDirectory ∧
  cut.statement = statement ∧ cut.required.Covers plan.request.watermark ∧
  ∃ result row bound, plan.readTransaction pin
      (readBatch plan statement) s = .ok result t ∧
    result.splitOn "\n" = [row, bound] ∧
    (Json.parse row >>= fromJson? (α := String × String)) = .ok (cut.database, value) ∧
    lsn? bound = some cut.required.offset

/-- A successful release binds the original admitted value to one
standby sample covering its insertion bound. Earlier failed probes do not
supply this evidence or change the answer. -/
public theorem ReadCut.protected_read {cut : ReadCut} {plan : Plan} {statement : String}
    {s t u v : World} {applied : Position} {value : String}
    {pin : Option Gate.WriterPin} {standbyDirectory : Option String}
    (captured : plan.captureRead statement pin standbyDirectory s = .ok cut t)
    (released : cut.release u = .ok (some (applied, value)) v) :
    cut.Admitted plan statement s t value pin standbyDirectory ∧ applied.Covers cut.required ∧
      cut.Replayed u v applied value := by
  obtain ⟨covers, checked⟩ := ReadCut.released released; refine ⟨?_, covers, checked⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, same⟩ := checked
  unfold Plan.captureRead at captured; split at captured
  · obtain ⟨result, w, hbatch, hmatch⟩ := EIO.bind_ok captured
    cases hdec : decodeRead plan statement result standbyDirectory with
    | none => rw [hdec] at hmatch; exfalso; apply Triple.of_ok hmatch; vcgen
    | some got =>
      rw [hdec] at hmatch
      obtain ⟨rfl, rfl⟩ : got = cut ∧ w = t := by apply Triple.of_ok hmatch; vcgen <;> subst_vars <;> rfl
      unfold decodeRead at hdec
      split at hdec <;> try contradiction
      split at hdec <;> try contradiction
      simp [Option.bind_eq_some_iff, guard] at hdec
      rename_i row bound fields _ database original parsed
      obtain ⟨offset, pos, advanced, rfl⟩ := hdec; rw [same]
      exact ⟨rfl, rfl, rfl, ⟨rfl, advanced⟩, result, row, bound, hbatch, fields, parsed, pos⟩
  · exfalso; apply Triple.of_ok captured; vcgen

end

end Hydra.Completion.Postgres.Promotion

namespace Hydra.Completion.PromotionRoute.Postgres

open Hydra.Sql.Postgres (Transaction)
open Lean (FromJson ToJson toJson)
open Hydra.Completion.Promotion Hydra.WP Std.WP

section
set_option experimental.vcgen true

/-- Feed the observed reply from that named reservation transaction to
the decoder after opening the schema on the same logical database. -/
public theorem completed_retry {execute : Transaction} {identity : Identity}
    {r s t : World} {opened answer encoded : String} {p : VerifiedPromotion}
    (ready : namedTransaction execute identity schema false r = .ok opened s)
    (observed : namedTransaction execute identity (reservationQuery p.receipt.request) false s =
      .ok answer t)
    (tag : answer.splitOn ":" = ["completed", encoded])
    (value : SqlObservation.DecodesReceipt encoded p.receipt) :
    (openNamed execute identity >>= fun store => store.routes.begin p.receipt.request) r =
      .ok (.completed p.receipt) t := by
  let sql := namedTransaction execute identity
  have store : openNamed execute identity r = .ok ⟨provision sql, readView sql, ⟨begin sql, install sql⟩⟩ s := by
    unfold openNamed openWith; dsimp only [sql]; unfold namedTransaction at ready ⊢
    rw [EIO.bind_of_ok _ ready]; apply Triple.ok_of; vcgen
  rw [EIO.bind_of_ok _ store]; exact SqlObservation.completed_transaction observed tag value

end

end Hydra.Completion.PromotionRoute.Postgres

namespace Hydra.Completion.Postgres.Promotion

/-- Fenced promotion strictly rejects partial WAL tails (`replay < receive`, H7),
even when independent fence confirmation is supplied. -/
public theorem fenced_rejects_partial_wal_tail (fenceEvidence : Option String)
    (replay receive : Nat) (h : replay < receive) :
    fencedPromotionAdmissible fenceEvidence true false (some replay) (some receive) = false := by
  cases fenceEvidence with
  | none => rfl
  | some ev =>
    simp [fencedPromotionAdmissible, walTailComplete, Nat.ne_of_lt h]

/-- Fenced promotion strictly rejects missing fence confirmation. -/
public theorem fenced_rejects_missing_fence (inRecovery paused : Bool)
    (replayLsn receiveLsn : Option Nat) :
    fencedPromotionAdmissible none inRecovery paused replayLsn receiveLsn = false :=
  rfl

/-- Fenced promotion strictly rejects empty fence confirmation. -/
public theorem fenced_rejects_empty_fence (inRecovery paused : Bool)
    (replayLsn receiveLsn : Option Nat) :
    fencedPromotionAdmissible (some "") inRecovery paused replayLsn receiveLsn = false := by
  simp [fencedPromotionAdmissible, validFenceEvidence]

/-- Fenced promotion strictly rejects a paused standby even with equal LSNs. -/
public theorem fenced_rejects_paused (fenceEvidence : Option String)
    (replayLsn receiveLsn : Option Nat) :
    fencedPromotionAdmissible fenceEvidence true true replayLsn receiveLsn = false := by
  cases fenceEvidence <;> simp [fencedPromotionAdmissible, walTailComplete]

/-- Fenced promotion strictly rejects a standby not in recovery mode. -/
public theorem fenced_rejects_not_in_recovery (fenceEvidence : Option String) (paused : Bool)
    (replayLsn receiveLsn : Option Nat) :
    fencedPromotionAdmissible fenceEvidence false paused replayLsn receiveLsn = false := by
  cases fenceEvidence <;> simp [fencedPromotionAdmissible, walTailComplete]

/-- Characterization of `walTailComplete` when both LSNs are observed. -/
public theorem walTailComplete_eq (inRecovery paused : Bool) (replay receive : Nat) :
    walTailComplete inRecovery paused (some replay) (some receive) = true ↔
      inRecovery = true ∧ paused = false ∧ replay = receive := by
  simp [walTailComplete, and_assoc]

/-- Fenced promotion admits iff both valid independent fence confirmation and
a complete unpaused standby WAL tail (`replay = receive`) hold. -/
public theorem fenced_admits_complete_wal_and_fence (ev : String) (pos : Nat)
    (hv : validFenceEvidence ev = true) :
    fencedPromotionAdmissible (some ev) true false (some pos) (some pos) = true := by
  simp [fencedPromotionAdmissible, walTailComplete, hv]

/-- Any validated `FenceAttestation` binds the cluster `systemId` to `plan`. -/
public theorem FenceAttestation.systemId_eq {plan : Plan} (att : FenceAttestation plan) :
    att.payload.systemId = plan.systemId := by
  have h := att.isValid
  simp only [FencePayload.matchesPlan, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1

/-- Any validated `FenceAttestation` binds the fenced writer and epoch to `plan.request.expected`. -/
public theorem FenceAttestation.expected_route_eq {plan : Plan} (att : FenceAttestation plan) :
    att.payload.writer = plan.request.expected.writer ∧
      att.payload.epoch = plan.request.expected.epoch := by
  have h := att.isValid
  simp only [FencePayload.matchesPlan, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1.2, h.1.1.1.1.1.2⟩

/-- Any validated `FenceAttestation` binds the fenced operation identifier to `plan.request.operation`. -/
public theorem FenceAttestation.operation_eq {plan : Plan} (att : FenceAttestation plan) :
    att.payload.operation = plan.request.operation := by
  have h := att.isValid
  simp only [FencePayload.matchesPlan, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.2

end Hydra.Completion.Postgres.Promotion
