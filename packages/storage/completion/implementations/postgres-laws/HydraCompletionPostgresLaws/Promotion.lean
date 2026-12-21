module

public import HydraCompletionPostgres.Promotion
public import HydraCompletionPostgres.PromotionRoute
public import HydraCompletionPostgres.Gate
public import HydraSqlPostgres.Transaction
public import HydraCompletionPromotion.Route
public import HydraCompletionSql.PromotionJson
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
public theorem ReadCut.released {cut : ReadCut} {s t : World}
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

/-- Fields of the same successful candidate read, with the writer gate
checked and the physical timeline and flush position parsed. -/
public def ReadWriter (plan : Plan) (s t : World)
    (timeline flushed : Nat) (history : String) : Prop :=
  ∃ candidate, observe plan s = .ok candidate t ∧
    candidate.systemId = toString plan.systemId ∧ candidate.inRecovery = false ∧
    (candidate.gate >>= Gate.parseState) = some .activated ∧
    (candidate.timeline >>= hex) = some timeline ∧ candidate.history = some history ∧
    (candidate.flushed >>= lsn?) = some flushed

/-- A recovered writer report credits source history only through both the
direct parent fork and the descendant's flush position. -/
public theorem replay_writer_cut {plan : Plan} {s t : World}
    {request : Request} {position : Position}
    (success : (backend plan).replay plan.request s =
      .ok (some ⟨request, .writer, position⟩) t) :
    request = plan.request ∧
    ∃ timeline flushed history fork, ReadWriter plan s t timeline flushed history ∧
      directFork? history plan.sourceTimeline timeline = some fork ∧
      position = ⟨plan.request.watermark.lineage, min flushed fork⟩ := by
  dsimp only [backend, replayM, liftOption] at success
  have hopt_bind : ∀ {m : Type → Type} [Monad m] {α β : Type} (x : OptionT m α) (f : α → OptionT m β),
      (x >>= f).run = (x.run >>= fun | some a => (f a).run | none => pure none) := fun _ _ => rfl
  have hrdr_bind : ∀ {ρ : Type} {m : Type → Type} [Monad m] {α β : Type} (x : ReaderT ρ m α) (f : α → ReaderT ρ m β) (r : ρ),
      (x >>= f).run r = (x.run r >>= fun a => (f a).run r) := fun _ _ _ => rfl
  have hread : ∀ r : Plan, ((read : OptionT (ReaderT Plan IO) Plan).run).run r = pure (some r) := fun r => map_pure (f := IO) some r
  have hguard : ∀ (b : Bool) (r : Plan), ((guard b : OptionT (ReaderT Plan IO) PUnit).run).run r =
      if b then pure (some ()) else pure none := fun b _ => by cases b <;> rfl
  have hopt_lift : ∀ {α : Type} (x : IO α) (r : Plan),
      ((liftM x : OptionT (ReaderT Plan IO) α).run).run r = (x >>= fun a => pure (some a)) := fun {_} x _ => map_eq_pure_bind some x
  have hopt_mk : ∀ {α : Type} (x : ReaderT Plan IO (Option α)) (r : Plan), (OptionT.mk x).run.run r = x.run r := fun _ _ => rfl
  have hopt_pure : ∀ {α : Type} (a : α) (r : Plan), ((pure a : OptionT (ReaderT Plan IO) α).run).run r = pure (some a) := fun _ _ => rfl
  rw [hopt_bind, hrdr_bind, hread, pure_bind] at success; dsimp only at success
  rw [hopt_bind, hrdr_bind, hguard] at success
  split at success
  · rw [pure_bind] at success; dsimp only at success; rw [hopt_bind, hrdr_bind, hopt_lift] at success
    obtain ⟨candidateOpt, u, read, success⟩ := EIO.bind_ok success
    obtain ⟨candidate, u', read, hCand⟩ := EIO.bind_ok read
    obtain ⟨rfl, hu'⟩ : candidateOpt = some candidate ∧ u' = u := by apply Triple.of_ok hCand; vcgen <;> subst_vars <;> rfl
    subst u'
    dsimp only at success; rw [hopt_bind, hrdr_bind, hopt_mk, ReaderT.run_pure, pure_bind] at success
    cases check : checkCandidate plan candidate with
    | none => rw [check] at success; dsimp only at success; cases (EIO.pure_ok_iff ..).mp success |>.1
    | some checked =>
      rw [check] at success; dsimp only at success; rw [hopt_pure] at success
      obtain ⟨hObs, rfl⟩ := (EIO.pure_ok_iff ..).mp success
      have hObs' := Option.some.inj hObs; simp only [report, Hydra.Completion.Promotion.Observation.mk.injEq] at hObs'
      obtain ⟨hReq, hRole, hApp⟩ := hObs'; split at hRole <;> cases hRole; rename_i hAct
      refine ⟨hReq.symm, ?_⟩
      simp [checkCandidate, Option.bind_eq_some_iff] at check; obtain ⟨system, gate, applied, accepted⟩ := check
      split at accepted
      · obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp accepted; split at found <;> grind
      · rename_i writer
        obtain ⟨timeline, parsed, history, file, fork, direct, flushed, cursor, found⟩ := by
          simpa [Option.bind_eq_some_iff, and_assoc] using accepted
        cases found
        have hGate : gate = .activated := by simpa using hAct
        rw [hGate] at applied
        exact ⟨timeline, flushed, history, fork, ⟨candidate, read, system, by simpa using writer,
          Option.bind_eq_some_iff.mpr applied, Option.bind_eq_some_iff.mpr parsed, file,
          Option.bind_eq_some_iff.mpr cursor⟩, direct, hApp.symm⟩
  · rw [pure_bind] at success; dsimp only at success; cases (EIO.pure_ok_iff ..).mp success |>.1

end

/-- In a fixed timeline history an older ancestor cannot replace an
accepted direct parent, even when the two switch positions agree. -/
public theorem direct_parent_unique {history : String} {parent child fork other : Nat}
    (accepted : directFork? history parent child = some fork) (different : other ≠ parent) :
    directFork? history other child = none := by
  unfold directFork? at *; split at accepted; contradiction; split; rfl
  obtain ⟨⟨timeline, offset⟩, rows, found⟩ := Option.bind_eq_some_iff.mp accepted
  dsimp only at rows found ⊢; rw [rows]; change (if timeline = other then some offset else none) = none; split at found <;> grind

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
