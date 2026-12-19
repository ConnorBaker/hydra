module

public import HydraCompletionPostgres.Promotion
public import HydraCompletionPostgres.Gate
public import Lean.Data.Json
import all HydraCompletionPostgres.Promotion
import HydraFoundationProof.WP

namespace Hydra.Completion.Postgres.Promotion

open Lean (FromJson fromJson? Json)

open Hydra.Completion.Promotion

open Hydra.Completion.Postgres.Gate (Connection)
open Hydra.WP Std.WP

section
set_option experimental.vcgen true

/-- One direct replica sample at the release call. Its pinned database,
optional installation directory, open route and source timeline all refer to the captured read. -/
public def ReadCut.Replayed (cut : ReadCut) (s t : ST.Internal.Void IO.RealWorld)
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
public theorem ReadCut.released {cut : ReadCut} {s t : ST.Internal.Void IO.RealWorld}
    {applied : Position} {value : String}
    (ok : cut.release s = .ok (some (applied, value)) t) :
    applied.Covers cut.required ∧ cut.Replayed s t applied value := by
  have hread : ∃ row, observeReplica cut s = .ok row t ∧ appliedRead cut row = some (applied, value) := by
    apply Triple.of_ok ok
    unfold ReadCut.release
    vcgen
    subst_vars
    exact ⟨_, ‹_›, ‹_›⟩
  obtain ⟨row, read, success⟩ := hread
  simp [appliedRead, Option.bind_eq_some_iff, guard] at success
  obtain ⟨⟨directory, db, system, standby, active, checkpoint, receiving, target⟩,
    offset, parsed, covers, rfl, rfl⟩ := success
  exact ⟨covers, row, read, directory, db, system, standby, active, checkpoint, receiving,
    or_iff_not_imp_left.mpr target, Option.bind_eq_some_iff.mpr parsed, rfl, rfl⟩

/-- The writer batch returned this exact scalar and the following
insertion bound at the expected gate. The caller supplies the physical
session and the interpretation of the trusted SQL. -/
public def ReadCut.Admitted (cut : ReadCut) (plan : Plan) (statement : String)
    (s t : ST.Internal.Void IO.RealWorld) (value : String)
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
    {s t u v : ST.Internal.Void IO.RealWorld} {applied : Position} {value : String}
    {pin : Option Gate.WriterPin} {standbyDirectory : Option String}
    (captured : plan.captureRead statement pin standbyDirectory s = .ok cut t)
    (released : cut.release u = .ok (some (applied, value)) v) :
    cut.Admitted plan statement s t value pin standbyDirectory ∧ applied.Covers cut.required ∧
      cut.Replayed u v applied value := by
  obtain ⟨covers, checked⟩ := ReadCut.released released
  refine ⟨?_, covers, checked⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, same⟩ := checked
  unfold Plan.captureRead at captured
  split at captured
  · have step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u v : World}
        (h : (x >>= f) u = .ok b v) : ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
      apply Triple.of_ok h; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
    have hbatch : ∃ result, plan.readTransaction pin (readBatch plan statement) s = .ok result t ∧
        decodeRead plan statement result standbyDirectory = some cut := by
      obtain ⟨result, w, hbatch, hmatch⟩ := step captured
      cases hdec : decodeRead plan statement result standbyDirectory with
      | none => rw [hdec] at hmatch; exfalso; apply Triple.of_ok hmatch; vcgen
      | some got =>
        rw [hdec] at hmatch
        have hgot : got = cut ∧ w = t := by
          apply Triple.of_ok hmatch; vcgen <;> subst_vars <;> rfl
        obtain ⟨rfl, rfl⟩ := hgot
        exact ⟨result, hbatch, hdec⟩
    obtain ⟨result, batch, decoded⟩ := hbatch
    unfold decodeRead at decoded
    split at decoded <;> try contradiction
    split at decoded <;> try contradiction
    simp [Option.bind_eq_some_iff, guard] at decoded
    rename_i row bound fields _ database original parsed
    obtain ⟨offset, pos, advanced, rfl⟩ := decoded
    rw [same]
    exact ⟨rfl, rfl, rfl, ⟨rfl, advanced⟩, result, row, bound, batch, fields, parsed, pos⟩
  · exfalso; apply Triple.of_ok captured; vcgen

/-- Fields of the same successful candidate read, with the writer gate
checked and the physical timeline and flush position parsed. -/
public def ReadWriter (plan : Plan) (s t : ST.Internal.Void IO.RealWorld)
    (timeline flushed : Nat) (history : String) : Prop :=
  ∃ candidate, observe plan s = .ok candidate t ∧
    candidate.systemId = toString plan.systemId ∧ candidate.inRecovery = false ∧
    (candidate.gate >>= Gate.parseState) = some .activated ∧
    (candidate.timeline >>= hex) = some timeline ∧ candidate.history = some history ∧
    (candidate.flushed >>= lsn?) = some flushed

/-- A recovered writer report credits source history only through both the
direct parent fork and the descendant's flush position. -/
public theorem replay_writer_cut {plan : Plan} {s t : ST.Internal.Void IO.RealWorld}
    {request : Request} {position : Position}
    (success : (backend plan).replay plan.request s =
      .ok (some ⟨request, .writer, position⟩) t) :
    request = plan.request ∧
    ∃ timeline flushed history fork, ReadWriter plan s t timeline flushed history ∧
      directFork? history plan.sourceTimeline timeline = some fork ∧
      position = ⟨plan.request.watermark.lineage, min flushed fork⟩ := by
  have step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u v : World}
      (h : (x >>= f) u = .ok b v) : ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
    apply Triple.of_ok h; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
  have pure_ok_iff {α : Type} (a b : α) (u v : World) :
      (pure a : IO α) u = .ok b v ↔ a = b ∧ u = v := by
    constructor
    · intro h; apply Triple.of_ok h; vcgen <;> subst_vars <;> rfl
    · rintro ⟨rfl, rfl⟩; exact Triple.ok_of (by vcgen)
  dsimp only [backend, replayM, liftOption] at success
  have hopt_bind : ∀ {m : Type → Type} [Monad m] {α β : Type} (x : OptionT m α) (f : α → OptionT m β),
      (x >>= f).run = (x.run >>= fun | some a => (f a).run | none => pure none) := fun _ _ => rfl
  have hrdr_bind : ∀ {ρ : Type} {m : Type → Type} [Monad m] {α β : Type}
      (x : ReaderT ρ m α) (f : α → ReaderT ρ m β) (r : ρ),
      (x >>= f).run r = (x.run r >>= fun a => (f a).run r) := fun _ _ _ => rfl
  have hread : ∀ (r : Plan), ((read : OptionT (ReaderT Plan IO) Plan).run).run r = pure (some r) := by
    intro r; exact map_pure (f := IO) some r
  have hguard : ∀ (b : Bool) (r : Plan),
      ((guard b : OptionT (ReaderT Plan IO) PUnit).run).run r = if b then pure (some ()) else pure none := by
    intro b r; cases b <;> rfl
  have hopt_lift : ∀ {α : Type} (x : IO α) (r : Plan),
      ((liftM x : OptionT (ReaderT Plan IO) α).run).run r = (x >>= fun a => pure (some a)) := by
    intro _ x _; exact map_eq_pure_bind some x
  have hopt_mk : ∀ {α : Type} (x : ReaderT Plan IO (Option α)) (r : Plan),
      (OptionT.mk x).run.run r = x.run r := fun _ _ => rfl
  have hopt_pure : ∀ {α : Type} (a : α) (r : Plan),
      ((pure a : OptionT (ReaderT Plan IO) α).run).run r = pure (some a) := fun _ _ => rfl
  rw [hopt_bind, hrdr_bind, hread, pure_bind] at success
  dsimp only at success
  rw [hopt_bind, hrdr_bind, hguard] at success
  split at success
  · rw [pure_bind] at success
    dsimp only at success
    rw [hopt_bind, hrdr_bind, hopt_lift] at success
    obtain ⟨candidateOpt, u, read, success⟩ := step success
    obtain ⟨candidate, u', read, hCand⟩ := step read
    have hcand : candidateOpt = some candidate ∧ u' = u := by
      apply Triple.of_ok hCand; vcgen <;> subst_vars <;> rfl
    obtain ⟨rfl, hu'⟩ := hcand
    subst u'
    dsimp only at success
    rw [hopt_bind, hrdr_bind, hopt_mk, ReaderT.run_pure] at success
    rw [pure_bind] at success
    cases check : checkCandidate plan candidate with
    | none =>
      rw [check] at success
      dsimp only at success
      cases (pure_ok_iff ..).mp success |>.1
    | some checked =>
      rw [check] at success
      dsimp only at success
      rw [hopt_pure] at success
      obtain ⟨hObs, rfl⟩ := (pure_ok_iff ..).mp success
      have hObs' := Option.some.inj hObs
      simp only [report, Hydra.Completion.Promotion.Observation.mk.injEq] at hObs'
      obtain ⟨hReq, hRole, hApp⟩ := hObs'
      split at hRole <;> cases hRole
      rename_i hAct
      refine ⟨hReq.symm, ?_⟩
      simp [checkCandidate, Option.bind_eq_some_iff] at check
      obtain ⟨system, gate, applied, accepted⟩ := check
      split at accepted
      · obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp accepted
        split at found <;> grind
      · rename_i writer
        obtain ⟨timeline, parsed, found⟩ := Option.bind_eq_some_iff.mp accepted
        obtain ⟨history, file, found⟩ := Option.bind_eq_some_iff.mp found
        obtain ⟨fork, direct, found⟩ := Option.bind_eq_some_iff.mp found
        obtain ⟨flushed, cursor, found⟩ := Option.bind_eq_some_iff.mp found
        cases Option.some.inj found
        have hGate : gate = .activated := by simpa using hAct
        rw [hGate] at applied
        refine ⟨timeline, flushed, history, fork, ?_, direct, hApp.symm⟩
        exact ⟨candidate, read, system, by simpa using writer,
          Option.bind_eq_some_iff.mpr applied, parsed, file, cursor⟩
  · rw [pure_bind] at success
    dsimp only at success
    cases (pure_ok_iff ..).mp success |>.1

end

/-- In a fixed timeline history an older ancestor cannot replace an
accepted direct parent, even when the two switch positions agree. -/
public theorem direct_parent_unique {history : String} {parent child fork other : Nat}
    (accepted : directFork? history parent child = some fork) (different : other ≠ parent) :
    directFork? history other child = none := by
  unfold directFork? at *
  split at accepted
  · contradiction
  split
  · rfl
  obtain ⟨⟨timeline, offset⟩, rows, found⟩ := Option.bind_eq_some_iff.mp accepted
  dsimp only at rows found ⊢
  rw [rows]
  change (if timeline = other then some offset else none) = none
  split at found <;> grind

end Hydra.Completion.Postgres.Promotion
