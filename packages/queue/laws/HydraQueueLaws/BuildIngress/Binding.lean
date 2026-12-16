module

public import HydraQueueLaws.BuildIngress.SQLite
public import HydraRegistryLaws.RealizationInventory
public import HydraRegistryLaws.ReportMaterialization.Inventory
public import HydraQueue.DurableQueue.RequestRange
import all HydraEvaluationLaws.Protocol.ReportMaterialization
import all HydraRegistryLaws.ReportMaterialization.History
import all HydraRegistrySQLite.RealizationRegistration
import all HydraQueueSQLite.BuildIngress
import all HydraQueueSQLite.BuildIngress.Read
import all HydraQueue.BuildIngress
import all HydraQueueLaws.BuildIngress.SQLite
import all HydraCompletionApi.Completion
import all Init.System.IO
import all Init.System.ST
import HydraFoundation.EST

/-! Submit and Observe identify configured lookups or registration calls. Matching observations to one protected database history
requires an independent deployment argument. -/

namespace Hydra.Controller.BuildIngress.Session

open Hydra.Completion (Key)
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Lean (Json)
local notation "World" => ST.Internal.Void IO.RealWorld
variable {scope : Scope} {service : Service} {a b u v : World} {config : Json}
  {id : Identity} {build : Build} {key : Key} {db : SQLite.Backend}
  {targets : Array (Build × ByteArray)}

/-- The direct origin retains the full scoped token. The policy evidence is
the frozen target, including its selected placement offers. -/
@[expose] public def directIntent (id : Identity) (bytes : ByteArray) : SelectedIntent :=
  ⟨⟨⟨0, 0⟩, ["hydra.adhoc.v1", id.authority, id.history, id.scope, id.token], ""⟩, 0, bytes⟩

private def Ensured (db : SQLite.Backend) (id : Identity) (bytes : ByteArray)
    (result : Hydra.Realization.Registration.Result) (a b : World) : Prop :=
  SQLiteRealizationRegistration.ensure db.sqlite db.queue.registrations (SQLite.sourceGuard db)
    (directIntent id bytes) a =
    .ok result b

private def Indexed (db : SQLite.Backend) (id : Identity) (build : Build) (key : Key)
    (bytes : ByteArray) (a b : World) : Prop :=
  ∃ json, SQLite.lookup db id a = .ok (some (build, key, json)) b ∧ Stored db build json bytes

/-- The exact evidence behind a registered submission. An existing lookup
replays its own bytes. On a miss the configured approval must contain the
attempted build and evidence. A conflict needs a second lookup, whose
winning bytes may differ from the attempted placement evidence. -/
public def SubmittedBy (config : Json) (scope : Scope) (service : Service)
    (id : Identity) (build : Build) (key : Key) (bytes : ByteArray) (a b : World) : Prop :=
  ∃ db targets, Configured config scope service db targets ∧
    (Indexed db id build key bytes a b ∨
    ∃ mid attempted, SQLite.lookup db id a = .ok none mid ∧ (build, attempted) ∈ targets ∧
      ((bytes = attempted ∧ Ensured db id attempted (.registered key) mid b) ∨
       ∃ cut, Ensured db id attempted .conflict mid cut ∧ Indexed db id build key bytes cut b))

private def Disagrees (db : SQLite.Backend) (id : Identity) (build : Build) (a b : World) : Prop :=
  ∃ saved key json, SQLite.lookup db id a = .ok (some (saved, key, json)) b ∧ saved ≠ build

/-- One exact SQLite refusal trace. A lookup takes precedence over the
current approval list. Only a miss can reach the allocator and an allocator
conflict requires a second, successful lookup before returning conflict. -/
public def RefusedBy (config : Json) (scope : Scope) (service : Service)
    (id : Identity) (build : Build) (result : Result) (a b : World) : Prop :=
  ∃ db targets, Configured config scope service db targets ∧
    ((result = .conflict ∧ Disagrees db id build a b) ∨
     ∃ mid, SQLite.lookup db id a = .ok none mid ∧
       ((result = .rejected ∧ targets.find? (·.1 == build) = none ∧ mid = b) ∨
        ∃ bytes, targets.find? (·.1 == build) = some (build, bytes) ∧
          ((result = .exhausted ∧ Ensured db id bytes .exhausted mid b) ∨
           (result = .conflict ∧ ∃ cut, Ensured db id bytes .conflict mid cut ∧
             Disagrees db id build cut b))))

private theorem replay_refused {result : Result} {saved : Build}
    (negative : ∀ k, result ≠ .registered k)
    (returned : replay saved build key = result) :
    result = .conflict ∧ saved ≠ build := by
  unfold replay at returned
  split at returned
  · exact (negative key returned.symm).elim
  · exact ⟨returned.symm, by assumption⟩

/-- The three non-registration answers characterize precisely these
stepwise reads and comparisons. No cross-call snapshot is assumed. -/
public theorem refusal_iff {result : Result}
    (configured : SQLite.openService config u = .ok (scope, service) v)
    (negative : ∀ k, result ≠ .registered k) :
    service.submit id build a = .ok result b ↔ RefusedBy config scope service id build result a b := by
  constructor
  · intro called
    obtain ⟨db, targets, opened⟩ := selected configured
    refine ⟨db, targets, opened, ?_⟩
    rw [opened.2.1] at called
    change SQLite.submit db targets id build a = _ at called
    unfold SQLite.submit at called
    obtain ⟨saved, mid, looked, rest⟩ := Hydra.EST.bind_ok.mp called
    cases saved with
    | some binding =>
      obtain ⟨stored, found, json⟩ := binding
      change EST.Out.ok (replay stored build found) mid = _ at rest
      obtain ⟨returned, rfl⟩ := EST.Out.ok.inj rest
      obtain ⟨tag, different⟩ := replay_refused negative returned
      exact .inl ⟨tag, stored, found, json, looked, different⟩
    | none =>
      refine .inr ⟨mid, looked, ?_⟩
      generalize picked : targets.find? (·.1 == build) = chosen at rest
      cases chosen with
      | none => cases rest; exact .inl ⟨rfl, rfl, rfl⟩
      | some candidate =>
        obtain ⟨work, bytes⟩ := candidate
        have matchesBuild := Array.find?_some picked
        have same : work = build := eq_of_beq matchesBuild
        subst work
        refine .inr ⟨bytes, rfl, ?_⟩
        obtain ⟨answer, cut, issued, finish⟩ := Hydra.EST.bind_ok.mp rest
        cases answer with
        | exhausted => cases finish; exact .inl ⟨rfl, issued⟩
        | registered k => cases finish; exact (negative k rfl).elim
        | conflict =>
          obtain ⟨saved, last, read, endCall⟩ := Hydra.EST.bind_ok.mp finish
          cases saved with
          | none => cases endCall
          | some binding =>
            obtain ⟨stored, found, json⟩ := binding
            change EST.Out.ok (replay stored build found) last = _ at endCall
            obtain ⟨returned, rfl⟩ := EST.Out.ok.inj endCall
            obtain ⟨tag, different⟩ := replay_refused negative returned
            exact .inr ⟨tag, cut, issued, stored, found, json, read, different⟩
  · rintro ⟨db, targets, opened, trace⟩
    rw [opened.2.1]
    change SQLite.submit db targets id build a = _
    unfold SQLite.submit
    rcases trace with ⟨rfl, saved, k, json, read, different⟩ | ⟨mid, miss, choices⟩
    · refine Hydra.EST.bind_ok.mpr ⟨_, b, read, ?_⟩
      change EST.Out.ok (replay saved build k) b = _
      rw [replay, ite_eq_right different]
    refine Hydra.EST.bind_ok.mpr ⟨_, mid, miss, ?_⟩
    rcases choices with ⟨rfl, missing, rfl⟩ | ⟨bytes, picked, attempts⟩
    · rw [missing]; rfl
    rw [picked]
    rcases attempts with ⟨rfl, issued⟩ | ⟨rfl, cut, issued, saved, k, json, read, different⟩
    · exact Hydra.EST.bind_ok.mpr ⟨_, b, issued, rfl⟩
    refine Hydra.EST.bind_ok.mpr ⟨_, cut, issued, Hydra.EST.bind_ok.mpr ⟨_, b, read, ?_⟩⟩
    change EST.Out.ok (replay saved build k) b = _
    rw [replay, ite_eq_right different]

/-- A registered Observe starts with the checked lookup of this build
and key. Its later decision and grant come from a separate read. -/
public def ObservedBy (config : Json) (scope : Scope) (service : Service)
    (id : Identity) (build : Build) (key : Key) (bytes : ByteArray) (a : World) : Prop :=
  ∃ db targets mid, Configured config scope service db targets ∧ Indexed db id build key bytes a mid

/-- A registered Submit comes from precisely the requested build. A
successful ensure need not have allocated a fresh identifier. -/
public theorem submit_origin
    (configured : SQLite.openService config u = .ok (scope, service) v)
    (invoked : Invoked scope service.submit id build (.registered key) a b) :
    ∃ bytes, SubmittedBy config scope service id build key bytes a b := by
  obtain ⟨db, targets, opened⟩ := selected configured
  have called := invoked.2
  rw [opened.2.1] at called
  change SQLite.submit db targets id build a = _ at called
  unfold SQLite.submit at called
  obtain ⟨saved, mid, looked, rest⟩ := Hydra.EST.bind_ok.mp called
  cases saved with
  | some binding =>
    obtain ⟨stored, found, json⟩ := binding
    change EST.Out.ok (replay stored build found) mid = _ at rest
    obtain ⟨matchesResult, rfl⟩ := EST.Out.ok.inj rest
    obtain ⟨rfl, rfl⟩ := (replay_registered_iff ..).mp matchesResult
    obtain ⟨bytes, stored⟩ := stored_lookup looked
    exact ⟨bytes, db, targets, opened, .inl ⟨json, looked, stored⟩⟩
  | none =>
    generalize picked : targets.find? (·.1 == build) = chosen at rest
    cases chosen with
    | none => cases rest
    | some candidate =>
      obtain ⟨work, bytes⟩ := candidate
      have matchResult := Array.find?_some picked
      have same : work = build := eq_of_beq matchResult
      subst work
      obtain ⟨answer, cut, issued, finish⟩ := Hydra.EST.bind_ok.mp rest
      cases answer with
      | exhausted => cases finish
      | registered =>
        cases finish
        exact ⟨bytes, db, targets, opened, .inr ⟨mid, bytes, looked,
          Array.mem_of_find?_eq_some picked, .inl ⟨rfl, issued⟩⟩⟩
      | conflict =>
        obtain ⟨saved, last, read, endCall⟩ := Hydra.EST.bind_ok.mp finish
        cases saved with
        | none => cases endCall
        | some binding =>
          obtain ⟨stored, found, json⟩ := binding
          change EST.Out.ok (replay stored build found) last = _ at endCall
          obtain ⟨matchesResult, rfl⟩ := EST.Out.ok.inj endCall
          obtain ⟨rfl, rfl⟩ := (replay_registered_iff ..).mp matchesResult
          obtain ⟨frozen, stored⟩ := stored_lookup read
          exact ⟨frozen, db, targets, opened, .inr ⟨mid, bytes, looked,
            Array.mem_of_find?_eq_some picked, .inr ⟨cut, issued, json, read, stored⟩⟩⟩

/-- A registered read honors the expected key and returns the indexed
binding. The saved build need not still appear among the approved targets. -/
public theorem observe_origin {expected : Option Key} {decision grant}
    (configured : SQLite.openService config u = .ok (scope, service) v)
    (invoked : Invoked scope service.observe id expected
      (.registered key build decision grant) a b) :
    (∀ k, expected = some k → k = key) ∧
      ∃ bytes, ObservedBy config scope service id build key bytes a := by
  obtain ⟨db, targets, opened⟩ := selected configured
  have read := invoked.2
  rw [opened.2.1] at read
  obtain ⟨checked, json, mid, lookup⟩ := checked_read (db := db) (q := ⟨id, expected⟩) read
  obtain ⟨bytes, stored⟩ := stored_lookup lookup
  exact ⟨checked.2, bytes, db, targets, mid, opened, json, lookup, stored⟩

open RealizationInventory
open ReportMaterialization
open DurableQueue (firstRealization lastRealization)

/-- Equal origins retain all three scope fields and the caller token. -/
public theorem direct_origin {other : Identity} {bytes more : ByteArray}
    (same : (directIntent id bytes).origin = (directIntent other more).origin) : id = other := by
  rcases id with ⟨⟨_, _, _⟩, _⟩
  rcases other with ⟨⟨_, _, _⟩, _⟩
  simp [directIntent] at same
  simp [same]

/-- Within a single protected history, a second registered transition
for this identity cannot change either the winning placement bytes or the key. -/
public theorem same_binding {bytes more : ByteArray} {other : Key} {start calls}
    (first : Registered start calls (directIntent id bytes, key))
    (second : Registered start calls (directIntent id more, other)) : bytes = more ∧ key = other := by
  have eq := first.retained.symm.trans second.retained
  simpa [directIntent] using eq

/-- An independent inventory read may confirm this particular origin,
frozen evidence and key. The check requires the original ordered inventory
as a prefix. A positive result permits a final reference replay and rules
out a competing binding in the observed rows. It does not identify a writer. -/
@[expose] public def Confirmation (id : Identity) (bytes : ByteArray) (key : Key) : Prop :=
  ∀ (registry : RealizationHandoff.Registry Hydra.Evaluator.Journal.Attempt
        (List String) String ByteArray) (before after : Array Row) (s t : World),
    Inventory.confirm registry firstRealization lastRealization before
      (directIntent id bytes) key s = .ok (some after) t →
    registry.observe s = .ok after t ∧
    Inventory.continues firstRealization lastRealization before after = true ∧
    (directIntent id bytes, key) ∈ after ∧
    (∃ start calls, Inventory.check firstRealization lastRealization before = some start ∧
      Inventory.check firstRealization lastRealization after = some (Runtime.history start calls) ∧
      Registered start calls (directIntent id bytes, key)) ∧
    ∀ more other, (directIntent id more, other) ∈ after → bytes = more ∧ key = other

/-- The positive inventory check can be used for either acknowledged operation. -/
public theorem confirmation (id : Identity) (bytes : ByteArray) (key : Key) :
    Confirmation id bytes key := by
  intro registry before after s t ok
  obtain ⟨read, continued, present, start, next, prior, old, checked, replay⟩ := Inventory.confirm_result ok
  let last := lastRealization.toNat + 1
  refine ⟨read, continued, present, ⟨start, prior ++ [(last, directIntent id bytes)], old, ?_,
    prior, last, next, [], rfl, replay⟩, ?_⟩
  · unfold Runtime.history at replay ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [last]
    rw [replay]
    exact checked
  intro more other member
  have first := (Inventory.check_exact checked _ _).mpr present
  have second := (Inventory.check_exact checked _ _).mpr member
  unfold Hydra.Protocol.ReportMaterialization.recorded at first second
  have eq := first.symm.trans second
  simpa [directIntent] using eq
end Hydra.Controller.BuildIngress.Session
