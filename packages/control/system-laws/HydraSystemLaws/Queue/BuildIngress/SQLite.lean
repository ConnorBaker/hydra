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
public import HydraFoundationProof.WP
public import HydraQueueLaws.BuildIngress

/-! The scoped SQLite application checks any expected key before returning
a registration. Only a successful read supplies an
answer. Persistence and response delivery require separate evidence. -/

namespace Hydra.Controller.BuildIngress.Session

open Hydra.Protocol.AuthorityCall
open Hydra.WP Std.WP

variable {scope : Scope} {service : Service} {a b u v : World} {config : Lean.Json}

private def Configured (config : Lean.Json) (scope : Scope) (service : Service)
    (db : SQLite.Backend) (targets : Array (Build × ByteArray)) : Prop :=
  db.scope = scope ∧ service = ⟨SQLite.submit db targets, SQLite.observe db⟩ ∧
    (config.getObjValAs? (Array Lean.Json) "targets" >>= (·.mapM (SQLite.readTarget db.limits))) =
      .ok targets

private theorem selected (configured : SQLite.openService config u = .ok (scope, service) v) :
    ∃ db targets, Configured config scope service db targets := by
  unfold SQLite.openService at configured
  apply Triple.of_ok configured
  set_option experimental.vcgen true in vcgen
  rename_i hpair _
  rcases Prod.mk.inj hpair with ⟨hscope, rfl⟩
  exact ⟨_, _, hscope, rfl, by assumption⟩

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
  cases parsed : Sql.decodeBlob target.build.inputManifestSha256 <;> rw [parsed] at checked
  · cases checked
  · simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at checked
    split at checked <;> [rename_i h; cases checked]
    exact ⟨h.2, _, parsed, h.1.1.1.1, h.1.1.1.2⟩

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
  case isFalse => exact (EIO.throw_bind_ok_absurd read).elim
  obtain ⟨_, _, _, read⟩ := EIO.bind_ok read
  dsimp only at read
  split at read
  case isFalse => exact (EIO.throw_bind_ok_absurd read).elim
  obtain ⟨_, _, _, read⟩ := EIO.bind_ok read
  split at read
  · cases (EIO.pure_ok read).1
  obtain ⟨⟨rows⟩, _, _, read⟩ := EIO.bind_ok read
  rcases rows with _ | ⟨⟨intent, key⟩, _ | _⟩ <;> try exact (EIO.throw_ok_absurd read).elim
  conv at read =>
    lhs; fun
    change (if intent.ordinal == 0 && key.request ≥ DurableQueue.firstRealization then _ else _)
  split at read
  case isFalse => exact (EIO.throw_bind_ok_absurd read).elim
  generalize utf : String.fromUTF8? intent.evidence = text at read
  cases text
  · exact (EIO.throw_ok_absurd read).elim
  obtain ⟨_, _, jsonRead, read⟩ := EIO.bind_ok read
  obtain ⟨target, _, parsed, read⟩ := EIO.bind_ok read
  obtain ⟨bytes, _, evidence, read⟩ := EIO.bind_ok read
  split at read
  case isFalse => exact (EIO.throw_bind_ok_absurd read).elim
  obtain ⟨heq, _⟩ := EIO.pure_ok read
  cases heq
  refine ⟨intent.evidence, target, rfl, (IO.ofExcept_ok parsed).1, ?_, _, utf, (IO.ofExcept_ok jsonRead).1⟩
  rw [← eq_of_beq (by assumption : (bytes == intent.evidence) = true)]
  exact (IO.ofExcept_ok evidence).1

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
  apply Triple.of_ok read
  set_option experimental.vcgen true in vcgen <;> subst_vars <;>
    first
    | exact ⟨rfl, by cases hq : q.expected <;> simp_all⟩
    | exact ⟨_, _, by assumption⟩
    | trivial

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
