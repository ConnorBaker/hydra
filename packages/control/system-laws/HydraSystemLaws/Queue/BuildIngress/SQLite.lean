module

public import HydraQueueRpcLaws.BuildIngress
import all HydraQueueRpcLaws.BuildIngress
public import HydraQueueSQLite.BuildIngress
import all HydraQueueSQLite.BuildIngress
import all HydraQueueSQLite.BuildIngress.Read
import all HydraCompletionApi.Completion
import all HydraQueue.BuildIngress
public import HydraFoundation.Hex
import all HydraSqlApi.Batch
import HydraFoundationProof.WP
public import HydraQueueLaws.BuildIngress

/-! The scoped SQLite application checks any expected key before returning
a registration. Only a successful read supplies an
answer. Persistence and response delivery require separate evidence. -/

namespace Hydra.Controller.BuildIngress.Session

open Hydra.Protocol.AuthorityCall
open Hydra.WP Std.WP

local notation "World" => ST.Internal.Void IO.RealWorld

variable {scope : Scope} {service : Service} {a b u v : World} {config : Lean.Json}

private theorem eio_bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {s t : World} (h : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen
  subst_vars
  apply Exists.intro; apply Exists.intro; constructor <;> assumption

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : World}
    (h : (pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen <;> assumption

private theorem eio_throw_ok {ε α : Type} {e : ε} {b : α} {s t : World}
    (h : (throw e : EIO ε α) s = .ok b t) : False := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen

private theorem io_ofExcept_ok {ε α : Type} [ToString ε] {x : Except ε α} {b : α} {s t : World}
    (h : IO.ofExcept x s = .ok b t) : x = .ok b ∧ s = t := by
  cases x with
  | error e =>
    exfalso
    apply Triple.of_ok h
    set_option experimental.vcgen true in vcgen
    contradiction
  | ok a =>
    have ⟨h1, h2⟩ : a = b ∧ s = t := by
      apply Triple.of_ok h
      set_option experimental.vcgen true in vcgen
      · rename_i _ heq _ _; cases heq; assumption
      · assumption
    exact ⟨congrArg Except.ok h1, h2⟩

private def Configured (config : Lean.Json) (scope : Scope) (service : Service)
    (db : SQLite.Backend) (targets : Array (Build × ByteArray)) : Prop :=
  db.scope = scope ∧ service = ⟨SQLite.submit db targets, SQLite.observe db⟩ ∧
    (config.getObjValAs? (Array Lean.Json) "targets" >>= (·.mapM (SQLite.readTarget db.limits))) =
      .ok targets

private theorem selected (configured : SQLite.openService config u = .ok (scope, service) v) :
    ∃ db targets, Configured config scope service db targets := by
  unfold SQLite.openService at configured
  obtain ⟨queue, _, _, configured⟩ := eio_bind_ok configured
  dsimp only at configured
  cases h : queue.resourceLimits <;> rw [h] at configured
  · exact (eio_throw_ok configured).elim
  rename_i limits
  obtain ⟨sqlite, _, _, configured⟩ := eio_bind_ok configured
  cases sqlite
  · exact (eio_throw_ok configured).elim
  iterate 3 obtain ⟨_, _, _, configured⟩ := eio_bind_ok configured
  obtain ⟨targets, _, parsed, configured⟩ := eio_bind_ok configured
  obtain ⟨_, _, _, configured⟩ := eio_bind_ok configured
  split at configured
  case isFalse => obtain ⟨_, _, thrown, _⟩ := eio_bind_ok configured; exact (eio_throw_ok thrown).elim
  obtain ⟨_, _, _, configured⟩ := eio_bind_ok configured
  split at configured
  case isFalse => obtain ⟨_, _, thrown, _⟩ := eio_bind_ok configured; exact (eio_throw_ok thrown).elim
  obtain ⟨_, _, _, configured⟩ := eio_bind_ok configured
  obtain ⟨heq, _⟩ := eio_pure_ok configured
  cases heq
  refine ⟨_, targets, rfl, rfl, ?_⟩
  obtain ⟨hParsed, _⟩ := io_ofExcept_ok parsed
  cases eq : config.getObjValAs? (Array Lean.Json) "targets" >>=
      (·.mapM (SQLite.readTarget limits)) <;> rw [eq] at hParsed <;> cases hParsed
  rfl

private theorem opened (configured : SQLite.openService config u = .ok (scope, service) v) :
    ∃ db : SQLite.Backend, service.observe = SQLite.observe db := by
  obtain ⟨db, _, _, rfl, _⟩ := selected configured
  exact ⟨db, rfl⟩

/-- A local realization with a canonically represented SHA-256 manifest. -/
public def LocalBuild (build : Build) : Prop :=
  build.destination = none ∧ ∃ digest, Hex.decode build.inputManifestSha256 = some digest ∧
    digest.size = 32 ∧ Hex.encode digest = build.inputManifestSha256

private theorem local_target {target : SQLite.Target} {limits bytes}
    (checked : SQLite.evidence limits target = .ok bytes) : LocalBuild target.build := by
  unfold SQLite.evidence at checked
  dsimp only at checked
  cases parsed : Sql.decodeBlob target.build.inputManifestSha256 with
  | none => rw [parsed] at checked; cases checked
  | some digest =>
    rw [parsed] at checked
    dsimp only at checked
    split at checked
    case isFalse => cases checked
    rename_i valid
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at valid
    exact ⟨valid.2, digest, parsed, valid.1.1.1.1, valid.1.1.1.2⟩

private def Stored (db : SQLite.Backend) (build : Build) (json : Lean.Json)
    (bytes : ByteArray) : Prop :=
  ∃ target : SQLite.Target, target.build = build ∧
    json.getObjValAs? SQLite.Target "directBuild" = .ok target ∧
    SQLite.evidence db.limits target = .ok bytes ∧
    ∃ text, String.fromUTF8? bytes = some text ∧ Lean.Json.parse text = .ok json

private theorem stored_lookup {db : SQLite.Backend} {id : Identity} {build : Build} {key json}
    (read : SQLite.lookup db id a = .ok (some (build, key, json)) b) :
    ∃ bytes, Stored db build json bytes := by
  delta SQLite.lookup at read
  split at read
  case isFalse => obtain ⟨_, _, thrown, _⟩ := eio_bind_ok read; exact (eio_throw_ok thrown).elim
  obtain ⟨⟨pins, expected, observed⟩, _, _, read⟩ := eio_bind_ok read
  dsimp only at read
  split at read
  case isFalse => obtain ⟨_, _, thrown, _⟩ := eio_bind_ok read; exact (eio_throw_ok thrown).elim
  obtain ⟨answer, _, _, read⟩ := eio_bind_ok read
  split at read
  · cases (eio_pure_ok read).1
  obtain ⟨⟨rows⟩, _, _, read⟩ := eio_bind_ok read
  rcases rows with _ | ⟨⟨intent, key⟩, _ | _⟩ <;> try exact (eio_throw_ok read).elim
  conv at read =>
    lhs; fun
    change (if intent.ordinal == 0 && key.request ≥ DurableQueue.firstRealization then _ else _)
  split at read
  case isFalse => obtain ⟨_, _, thrown, _⟩ := eio_bind_ok read; exact (eio_throw_ok thrown).elim
  generalize utf : String.fromUTF8? intent.evidence = text at read
  cases text
  · exact (eio_throw_ok read).elim
  rename_i text
  obtain ⟨_, _, jsonRead, read⟩ := eio_bind_ok read
  obtain ⟨target, _, parsed, read⟩ := eio_bind_ok read
  obtain ⟨bytes, _, evidence, read⟩ := eio_bind_ok read
  split at read
  case isFalse => obtain ⟨_, _, thrown, _⟩ := eio_bind_ok read; exact (eio_throw_ok thrown).elim
  obtain ⟨heq, _⟩ := eio_pure_ok read
  cases heq
  have same : bytes = intent.evidence := eq_of_beq (by assumption)
  refine ⟨intent.evidence, target, rfl, ?_, ?_, _, utf, ?_⟩
  · obtain ⟨hParsed, _⟩ := io_ofExcept_ok parsed
    cases eq : json.getObjValAs? SQLite.Target "directBuild" <;> rw [eq] at hParsed <;> cases hParsed
    rfl
  · rw [← same]
    obtain ⟨hEv, _⟩ := io_ofExcept_ok evidence
    cases eq : SQLite.evidence db.limits target <;> rw [eq] at hEv <;> cases hEv
    rfl
  · obtain ⟨hJson, _⟩ := io_ofExcept_ok jsonRead
    cases eq : Lean.Json.parse text <;> rw [eq] at hJson <;> cases hJson
    rfl

private theorem local_lookup {db : SQLite.Backend} {id : Identity} {build : Build} {key json}
    (read : SQLite.lookup db id a = .ok (some (build, key, json)) b) :
    LocalBuild build := by
  obtain ⟨_, target, rfl, _, ok, _⟩ := stored_lookup read
  exact local_target ok

private theorem checked_read {db : SQLite.Backend} {q : Query} {result : Observation}
    (read : SQLite.observe db q.id q.expected a = .ok result b) :
    observed q (q, result) ∧ (match result with
      | .registered key build _ _ => ∃ json mid, SQLite.lookup db q.id a = .ok (some (build, key, json)) mid
      | _ => True) := by
  unfold SQLite.observe at read
  obtain ⟨binding, _, lookup, more⟩ := eio_bind_ok read
  cases binding with
  | none => obtain ⟨heq, _⟩ := eio_pure_ok more; cases heq; exact ⟨⟨rfl, trivial⟩, trivial⟩
  | some binding =>
    obtain ⟨build, key, json⟩ := binding
    dsimp only at more
    split at more
    · rename_i mismatch
      obtain ⟨heq, _⟩ := eio_pure_ok more
      cases heq
      exact ⟨⟨rfl, fun absent => by rw [absent] at mismatch; cases mismatch⟩, trivial⟩
    rename_i same
    have agrees : ∀ k, q.expected = some k → k = key := by
      intro k expected
      simp [expected] at same
      exact same
    obtain ⟨offers, _, _, more⟩ := eio_bind_ok more
    generalize db.source.splitOn ":" = rows at more
    rcases rows with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> try exact (eio_throw_ok more).elim
    obtain ⟨page, _, _, more⟩ := eio_bind_ok more
    rcases page with _ | ⟨⟨_, entry, _ | grant, reads⟩, _ | _⟩ <;> try exact (eio_throw_ok more).elim
    cases grant with
    | none => obtain ⟨heq, _⟩ := eio_pure_ok more; cases heq; exact ⟨⟨rfl, agrees⟩, ⟨_, _, lookup⟩⟩
    | some g =>
      dsimp only at more
      split at more
      · obtain ⟨heq, _⟩ := eio_pure_ok more; cases heq; exact ⟨⟨rfl, agrees⟩, ⟨_, _, lookup⟩⟩
      · obtain ⟨_, _, thrown, _⟩ := eio_bind_ok more; exact (eio_throw_ok thrown).elim

/-- The configured SQLite read supplies the expected-key check for the
projected response. This proves neither persistent history nor delivery. -/
public theorem observe_answered {q : Query} {result : Observation}
    (configured : SQLite.openService config u = .ok (scope, service) v)
    (called : Invoked scope service.observe q.id q.expected result a b) (old) :
    Answered (ObservedAt scope service a b) q old [(q, result)] (q, result) := by
  obtain ⟨db, same⟩ := opened configured
  have read := called.2
  rw [same] at read
  exact answered_iff.mpr ⟨rfl, (checked_read read).1, called⟩

/-- Registration reads use the stored target after checking its evidence,
even when the current approval list has changed. -/
public theorem registered_local {id : Identity} {expected : Option Completion.Key}
    {key : Completion.Key} {build : Build} {decision grant}
    (configured : SQLite.openService config u = .ok (scope, service) v)
    (called : Invoked scope service.observe id expected
      (.registered key build decision grant) a b) : LocalBuild build := by
  obtain ⟨db, same⟩ := opened configured
  have read := called.2
  rw [same] at read
  obtain ⟨_, _, lookup⟩ := (checked_read (q := ⟨id, expected⟩) read).2
  exact local_lookup lookup

end Hydra.Controller.BuildIngress.Session
