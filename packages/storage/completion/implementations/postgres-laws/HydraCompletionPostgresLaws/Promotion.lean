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

/-- Non-cooperative fenced promotion is admissible iff fence evidence is present
and valid, and the standby WAL tail is complete (in recovery, unpaused, with
matching `replayLsn` and `receiveLsn`). -/
public theorem fencedPromotionAdmissible_eq_true_iff (fenceEvidence : Option String)
    (inRecovery paused : Bool) (replayLsn receiveLsn : Option Nat) :
    fencedPromotionAdmissible fenceEvidence inRecovery paused replayLsn receiveLsn = true ↔
      ∃ ev r, fenceEvidence = some ev ∧ validFenceEvidence ev = true ∧
        inRecovery = true ∧ paused = false ∧ replayLsn = some r ∧ receiveLsn = some r := by
  unfold fencedPromotionAdmissible walTailComplete
  cases fenceEvidence with
  | none => simp
  | some ev =>
    cases replayLsn <;> cases receiveLsn <;>
      simp [Bool.and_eq_true, and_assoc]
    intro _ _ _
    exact eq_comm

/-- A `FencePayload` matches a promotion `Plan` iff its `systemId`, `writer`,
`epoch`, and `operation` match exactly, `authority` is nonempty and NUL-free,
and `confirmation` passes `validFenceEvidence`. -/
public theorem FenceAttestation.matchesPlan_iff (payload : FencePayload) (plan : Plan) :
    payload.matchesPlan plan = true ↔
      payload.systemId = plan.systemId ∧
      payload.writer = plan.request.expected.writer ∧
      payload.epoch = plan.request.expected.epoch ∧
      payload.operation = plan.request.operation ∧
      payload.authority.trimAscii.toString.isEmpty = false ∧
      payload.authority.contains '\x00' = false ∧
      validFenceEvidence payload.confirmation = true := by
  simp [FencePayload.matchesPlan, Bool.and_eq_true, beq_iff_eq, and_assoc]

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
