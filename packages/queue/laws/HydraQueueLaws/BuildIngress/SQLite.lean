module

public import HydraQueueLaws.BuildIngress
import all HydraQueueLaws.BuildIngress
public import HydraQueueSQLite.BuildIngress
import all HydraQueueSQLite.BuildIngress
import all HydraQueueSQLite.BuildIngress.Read
import all HydraCompletionApi.Completion
import all HydraQueue.BuildIngress
import all Init.System.ST
import all Init.System.IO
public import HydraFoundation.Hex
import all HydraSql.Batch
import HydraFoundation.EST

/-! The scoped SQLite application checks any expected key before returning
a registration. Only a successful read supplies an
answer. Persistence and response delivery require separate evidence. -/

namespace Hydra.Controller.BuildIngress.Session

open Hydra.Protocol.AuthorityCall

local notation "World" => ST.Internal.Void IO.RealWorld

variable {scope : Scope} {service : Service} {a b u v : World} {config : Lean.Json}

private def Configured (config : Lean.Json) (scope : Scope) (service : Service)
    (db : SQLite.Backend) (targets : Array (Build × ByteArray)) : Prop :=
  db.scope = scope ∧ service = ⟨SQLite.submit db targets, SQLite.observe db⟩ ∧
    (config.getObjValAs? (Array Lean.Json) "targets" >>= (·.mapM (SQLite.readTarget db.limits))) =
      .ok targets

private theorem selected (configured : SQLite.openService config u = .ok (scope, service) v) :
    ∃ db targets, Configured config scope service db targets := by
  unfold SQLite.openService at configured
  obtain ⟨queue, _, _, configured⟩ := Hydra.EST.bind_ok.mp configured
  dsimp only at configured
  cases h : queue.resourceLimits <;> rw [h] at configured
  · cases configured
  rename_i limits
  obtain ⟨sqlite, _, _, configured⟩ := Hydra.EST.bind_ok.mp configured
  cases sqlite
  · cases configured
  iterate 3 obtain ⟨_, _, _, configured⟩ := Hydra.EST.bind_ok.mp configured
  obtain ⟨targets, _, parsed, configured⟩ := Hydra.EST.bind_ok.mp configured
  obtain ⟨_, _, _, configured⟩ := Hydra.EST.bind_ok.mp configured
  split at configured
  case isFalse => obtain ⟨_, _, thrown, _⟩ := Hydra.EST.bind_ok.mp configured; cases thrown
  obtain ⟨_, _, _, configured⟩ := Hydra.EST.bind_ok.mp configured
  split at configured
  case isFalse => obtain ⟨_, _, thrown, _⟩ := Hydra.EST.bind_ok.mp configured; cases thrown
  repeat obtain ⟨_, _, _, configured⟩ := Hydra.EST.bind_ok.mp configured
  split at configured
  case isFalse => obtain ⟨_, _, thrown, _⟩ := Hydra.EST.bind_ok.mp configured; cases thrown
  cases configured
  refine ⟨_, targets, rfl, rfl, ?_⟩
  cases eq : config.getObjValAs? (Array Lean.Json) "targets" >>=
      (·.mapM (SQLite.readTarget limits)) <;> rw [eq] at parsed <;> cases parsed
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
  case isFalse => obtain ⟨_, _, thrown, _⟩ := Hydra.EST.bind_ok.mp read; cases thrown
  obtain ⟨pins, _, _, read⟩ := Hydra.EST.bind_ok.mp read
  split at read
  case isFalse => obtain ⟨_, _, thrown, _⟩ := Hydra.EST.bind_ok.mp read; cases thrown
  obtain ⟨answer, _, _, read⟩ := Hydra.EST.bind_ok.mp read
  generalize answer.splitOn "\n" = lines at read
  rcases lines with _ | ⟨source, rows⟩
  · cases read
  dsimp only at read
  split at read
  case isFalse => obtain ⟨_, _, thrown, _⟩ := Hydra.EST.bind_ok.mp read; cases thrown
  split at read
  · cases read
  obtain ⟨⟨rows⟩, _, _, read⟩ := Hydra.EST.bind_ok.mp read
  rcases rows with _ | ⟨⟨intent, key⟩, _ | _⟩ <;> try cases read
  conv at read =>
    lhs; fun
    change (if intent.ordinal == 0 && key.request ≥ DurableQueue.firstRealization then _ else _)
  split at read
  case isFalse => obtain ⟨_, _, thrown, _⟩ := Hydra.EST.bind_ok.mp read; cases thrown
  generalize utf : String.fromUTF8? intent.evidence = text at read
  cases text
  · cases read
  rename_i text
  obtain ⟨_, _, jsonRead, read⟩ := Hydra.EST.bind_ok.mp read
  obtain ⟨target, _, parsed, read⟩ := Hydra.EST.bind_ok.mp read
  obtain ⟨bytes, _, evidence, read⟩ := Hydra.EST.bind_ok.mp read
  split at read
  case isFalse => obtain ⟨_, _, thrown, _⟩ := Hydra.EST.bind_ok.mp read; cases thrown
  cases read
  have same : bytes = intent.evidence := eq_of_beq (by assumption)
  refine ⟨intent.evidence, target, rfl, ?_, ?_, _, utf, ?_⟩
  · cases eq : json.getObjValAs? SQLite.Target "directBuild" <;> rw [eq] at parsed <;> cases parsed
    rfl
  · rw [← same]
    cases eq : SQLite.evidence db.limits target <;> rw [eq] at evidence <;> cases evidence
    rfl

  · cases eq : Lean.Json.parse text <;> rw [eq] at jsonRead <;> cases jsonRead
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
  obtain ⟨binding, _, lookup, more⟩ := Hydra.EST.bind_ok.mp read
  cases binding with
  | none => cases more; exact ⟨⟨rfl, trivial⟩, trivial⟩
  | some binding =>
    obtain ⟨build, key, json⟩ := binding
    dsimp only at more
    split at more
    · rename_i mismatch
      cases more
      exact ⟨⟨rfl, fun absent => by rw [absent] at mismatch; cases mismatch⟩, trivial⟩
    rename_i same
    have agrees : ∀ k, q.expected = some k → k = key := by
      intro k expected
      simp [expected] at same
      cases k; cases key
      simp [bne, BEq.beq, Completion.instBEqKey.beq] at same
      simp [same]
    obtain ⟨offers, _, _, more⟩ := Hydra.EST.bind_ok.mp more
    generalize db.source.splitOn ":" = rows at more
    rcases rows with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> try cases more
    obtain ⟨page, _, _, more⟩ := Hydra.EST.bind_ok.mp more
    rcases page with _ | ⟨⟨_, entry, _ | grant, reads⟩, _ | _⟩ <;> try cases more
    cases grant with
    | none => cases more; exact ⟨⟨rfl, agrees⟩, ⟨_, _, lookup⟩⟩
    | some g =>
      dsimp only at more
      split at more
      · cases more; exact ⟨⟨rfl, agrees⟩, ⟨_, _, lookup⟩⟩
      · obtain ⟨_, _, thrown, _⟩ := Hydra.EST.bind_ok.mp more; cases thrown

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
