module

public import HydraSystemLaws.Queue.BuildIngress.SQLite
public import HydraQueueLaws.Registry.RealizationInventory
public import HydraQueueLaws.Registry.ReportMaterialization.Inventory
import all HydraQueueLaws.Registry.ReportMaterialization.Inventory
public import HydraQueue.DurableQueue.RequestRange
public import HydraRegistryLaws.Protocol.ReportMaterialization
import all HydraRegistryLaws.Protocol.ReportMaterialization
import all HydraQueueLaws.Registry.ReportMaterialization.History
import all HydraRegistrySQLite.RealizationRegistration
import all HydraQueueSQLite.BuildIngress
import all HydraQueueSQLite.BuildIngress.Read
import all HydraQueue.BuildIngress
import all HydraSystemLaws.Queue.BuildIngress.SQLite
import all HydraCompletionApi.Completion
import HydraFoundationProof.WP
public import HydraQueueLaws.BuildIngress

/-! Submit and Observe identify configured lookups or registration calls. Matching observations to one protected database history
requires an independent deployment argument. -/

namespace Hydra.Controller.BuildIngress.Session

open Hydra.Completion (Key)
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Lean (Json)
open Hydra.WP Std.WP
local notation "World" => ST.Internal.Void IO.RealWorld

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

private theorem eio_pure_eq {ε α : Type} (a : α) (s : World) :
    (pure a : EIO ε α) s = .ok a s := by
  apply Triple.ok_of
  set_option experimental.vcgen true in vcgen

private theorem eio_throw_ok {ε α : Type} {e : ε} {b : α} {s t : World}
    (h : (throw e : EIO ε α) s = .ok b t) : False := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen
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
    ∃ mid attempted, SQLite.lookup db id a = .ok none mid ∧
      targets.find? (·.1 == build) = some (build, attempted) ∧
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
    obtain ⟨saved, mid, looked, rest⟩ := eio_bind_ok called
    cases saved with
    | some binding =>
      obtain ⟨stored, found, json⟩ := binding
      obtain ⟨returned, rfl⟩ := eio_pure_ok rest
      obtain ⟨tag, different⟩ := replay_refused negative returned
      exact .inl ⟨tag, stored, found, json, looked, different⟩
    | none =>
      refine .inr ⟨mid, looked, ?_⟩
      generalize picked : targets.find? (·.1 == build) = chosen at rest
      cases chosen with
      | none => obtain ⟨rfl, rfl⟩ := eio_pure_ok rest; exact .inl ⟨rfl, rfl, rfl⟩
      | some candidate =>
        obtain ⟨work, bytes⟩ := candidate
        have matchesBuild := Array.find?_some picked
        have same : work = build := eq_of_beq matchesBuild
        subst work
        refine .inr ⟨bytes, rfl, ?_⟩
        obtain ⟨answer, cut, issued, finish⟩ := eio_bind_ok rest
        cases answer with
        | exhausted => obtain ⟨rfl, rfl⟩ := eio_pure_ok finish; exact .inl ⟨rfl, issued⟩
        | registered k => obtain ⟨heq, _⟩ := eio_pure_ok finish; exact (negative k heq.symm).elim
        | conflict =>
          obtain ⟨saved, last, read, endCall⟩ := eio_bind_ok finish
          cases saved with
          | none => exact (eio_throw_ok endCall).elim
          | some binding =>
            obtain ⟨stored, found, json⟩ := binding
            obtain ⟨returned, rfl⟩ := eio_pure_ok endCall
            obtain ⟨tag, different⟩ := replay_refused negative returned
            exact .inr ⟨tag, cut, issued, stored, found, json, read, different⟩
  · rintro ⟨db, targets, opened, trace⟩
    rw [opened.2.1]
    change SQLite.submit db targets id build a = _
    unfold SQLite.submit
    rcases trace with ⟨rfl, saved, k, json, read, different⟩ | ⟨mid, miss, choices⟩
    · refine (EIO.bind_of_ok _ read).trans ?_
      unfold replay
      simp only [different, ↓reduceIte]
      exact eio_pure_eq _ b
    refine (EIO.bind_of_ok _ miss).trans ?_
    rcases choices with ⟨rfl, missing, rfl⟩ | ⟨bytes, picked, attempts⟩
    · rw [missing]; exact eio_pure_eq _ mid
    rw [picked]
    rcases attempts with ⟨rfl, issued⟩ | ⟨rfl, cut, issued, saved, k, json, read, different⟩
    · exact (EIO.bind_of_ok _ issued).trans (eio_pure_eq _ b)
    refine (EIO.bind_of_ok _ issued).trans ((EIO.bind_of_ok _ read).trans ?_)
    unfold replay
    simp only [different, ↓reduceIte]
    exact eio_pure_eq _ b

/-- A registered Observe starts with the checked lookup of this build
and key. Its later decision and grant come from a separate read. -/
public def ObservedBy (config : Json) (scope : Scope) (service : Service)
    (id : Identity) (build : Build) (key : Key) (bytes : ByteArray) (a : World) : Prop :=
  ∃ db targets mid, Configured config scope service db targets ∧ Indexed db id build key bytes a mid

private theorem Indexed.frozen {bytes : ByteArray}
    (hit : Indexed db id build key bytes a b) :
    SQLite.frozenBuild? bytes = some build := by
  obtain ⟨json, _, target, rfl, parsed, _, text, utf, read⟩ := hit
  simp [SQLite.frozenBuild?, utf, read, Except.toOption, parsed]

private theorem mapped_member {α β : Type} {xs : Array α} {ys : Array β}
    {f : α → Except String β} {y : β}
    (ok : xs.mapM f = .ok ys) (mem : y ∈ ys) : ∃ x, f x = .ok y := by
  rw [Array.mapM_eq_mapM_toList] at ok
  cases done : xs.toList.mapM f with
  | error e => rw [done] at ok; cases ok
  | ok values =>
    rw [done] at ok
    cases ok
    rw [List.mem_toArray] at mem
    have pairs := List.mapM_eq_ok_iff_forall₂.mp done
    clear done
    generalize xs.toList = l at pairs
    induction pairs with
    | nil => cases mem
    | cons first _ ih =>
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨_, first⟩
      · exact ih rest

private theorem Configured.frozen {bytes : ByteArray}
    (opened : Configured config scope service db targets)
    (selected : targets.find? (·.1 == build) = some (build, bytes)) :
    SQLite.frozenBuild? bytes = some build := by
  have decoded := opened.2.2
  cases h : config.getObjValAs? (Array Json) "targets" with
  | error e => rw [h] at decoded; cases decoded
  | ok items =>
    rw [h] at decoded
    obtain ⟨item, accepted⟩ := mapped_member
      (show items.mapM (SQLite.readTarget db.limits) = .ok targets from decoded)
      (Array.mem_of_find?_eq_some selected)
    unfold SQLite.readTarget at accepted
    cases p : SQLite.prepareTarget db.limits item with
    | error e => rw [p] at accepted; cases accepted
    | ok pair =>
      rw [p] at accepted
      dsimp only [Bind.bind, Except.bind] at accepted
      split at accepted
      · cases accepted; assumption
      · cases accepted

/-- Shared evidence identifies the exact submitted build, even for an initial
miss, a replay or a second lookup after another writer won the race. -/
public theorem SubmittedBy.same_build {bytes : ByteArray} {next : Json}
    {scope' : Scope} {other : Service} {found : Build} {c : World}
    (submitted : SubmittedBy config scope service id build key bytes a b)
    (observed : ObservedBy next scope' other id found key bytes c) :
    found = build := by
  obtain ⟨_, _, _, _, read⟩ := observed
  apply Option.some.inj
  rw [← read.frozen]
  obtain ⟨_, _, opened, trace⟩ := submitted
  rcases trace with hit | ⟨_, _, _, selected, issued | conflict⟩
  · exact hit.frozen
  · obtain ⟨rfl, _⟩ := issued
    exact opened.frozen selected
  · exact conflict.choose_spec.2.frozen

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
  obtain ⟨saved, mid, looked, rest⟩ := eio_bind_ok called
  cases saved with
  | some binding =>
    obtain ⟨stored, found, json⟩ := binding
    obtain ⟨matchesResult, rfl⟩ := eio_pure_ok rest
    obtain ⟨rfl, rfl⟩ := (replay_registered_iff ..).mp matchesResult
    obtain ⟨bytes, stored⟩ := stored_lookup looked
    exact ⟨bytes, db, targets, opened, .inl ⟨json, looked, stored⟩⟩
  | none =>
    generalize picked : targets.find? (·.1 == build) = chosen at rest
    cases chosen with
    | none => cases (eio_pure_ok rest).1
    | some candidate =>
      obtain ⟨work, bytes⟩ := candidate
      have matchResult := Array.find?_some picked
      have same : work = build := eq_of_beq matchResult
      subst work
      obtain ⟨answer, cut, issued, finish⟩ := eio_bind_ok rest
      cases answer with
      | exhausted => cases (eio_pure_ok finish).1
      | registered =>
        obtain ⟨heq, rfl⟩ := eio_pure_ok finish
        cases heq
        exact ⟨bytes, db, targets, opened, .inr ⟨mid, bytes, looked,
          picked, .inl ⟨rfl, issued⟩⟩⟩
      | conflict =>
        obtain ⟨saved, last, read, endCall⟩ := eio_bind_ok finish
        cases saved with
        | none => exact (eio_throw_ok endCall).elim
        | some binding =>
          obtain ⟨stored, found, json⟩ := binding
          obtain ⟨matchesResult, rfl⟩ := eio_pure_ok endCall
          obtain ⟨rfl, rfl⟩ := (replay_registered_iff ..).mp matchesResult
          obtain ⟨frozen, stored⟩ := stored_lookup read
          exact ⟨frozen, db, targets, opened, .inr ⟨mid, bytes, looked,
            picked, .inr ⟨cut, issued, json, read, stored⟩⟩⟩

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

/-- One complete ordered image at a SQLite transaction boundary. The
inventory checker replays allocations in the configured unsigned range. -/
public structure Snapshot where
  /-- All registration rows in allocation order. -/
  rows : Array Row
  /-- Reference registry at this cut. -/
  model : Model
  /-- Replay the rows inside the named realization range. -/
  checked : Inventory.check firstRealization lastRealization rows = some model

/-- The original approval used at first allocation. The deployment supplies
the principal and policy applicable to this key and scoped token. An
unseen commit needs no successful application reply. -/
public def Approved (allows : Key → Identity → Json → Prop) (id : Identity)
    (bytes : ByteArray) (key : Key) : Prop :=
  ∃ config service db targets u v work,
    allows key id config ∧ SQLite.openService config u = .ok (id.toScope, service) v ∧
    Configured config id.toScope service db targets ∧
    targets.find? (·.1 == work) = some (work, bytes)

/-- Trust only an append-only inventory whose direct rows have an original
policy witness. A fresh policy on a replacement need not allow a replay. -/
@[expose] public def Protected (allows : Key → Identity → Json → Prop) (cut : Snapshot) : Prop :=
  ∀ id bytes key, (directIntent id bytes, key) ∈ cut.rows → Approved allows id bytes key

@[expose] public def Snapshot.Extends (earlier later : Snapshot) : Prop :=
  Inventory.continues firstRealization lastRealization earlier.rows later.rows = true

open Hydra.Protocol.ReportMaterialization (recorded)

public theorem Snapshot.Extends.trans {early mid late : Snapshot}
    (left : early.Extends mid) (right : mid.Extends late) : early.Extends late := by
  simp only [Snapshot.Extends, Inventory.continues, Bool.and_eq_true, decide_eq_true_eq]
    at left right ⊢
  exact ⟨⟨left.1.1, right.1.2⟩, left.2.trans right.2⟩

public theorem Snapshot.Extends.keeps {early late : Snapshot} (later : early.Extends late)
    {bytes : ByteArray} (seen : recorded early.model (directIntent id bytes) key) :
    recorded late.model (directIntent id bytes) key := by
  obtain ⟨_, _, _, left, right, _, suffix⟩ := Inventory.continues_history later
  cases Option.some.inj (early.checked.symm.trans left)
  cases Option.some.inj (late.checked.symm.trans right)
  rw [← suffix]
  exact Runtime.history_keeps _ _ _ _ seen

/-- Map the local transaction boundaries of this application call to
images on one protected history. The SQL contract concerns individual
indexed reads and writes. Each read sees a snapshot during the lookup.
Another writer can commit after an empty SELECT but before its result
reaches the listener. A hit persists through the remainder of the call. -/
public def Transactions (config : Json) (scope : Scope) (service : Service)
    (id : Identity) (cut : World → Snapshot) : Prop :=
  ∀ db targets, Configured config scope service db targets →
    (∀ a b, SQLite.lookup db id a = .ok none b →
      ∃ seen : Snapshot, (cut a).Extends seen ∧ seen.Extends (cut b) ∧
        seen.model.bindings (directIntent id ByteArray.empty).origin = none) ∧
    (∀ build key bytes a b, Indexed db id build key bytes a b →
      ∃ seen : Snapshot, (cut a).Extends seen ∧ seen.Extends (cut b) ∧
        (directIntent id bytes, key) ∈ seen.rows) ∧
    (∀ work bytes result a b, targets.find? (·.1 == work) = some (work, bytes) →
      Ensured db id bytes result a b →
      ∃ before after : Snapshot, (cut a).Extends before ∧
        before.model.ensure (lastRealization.toNat + 1) (directIntent id bytes) =
          (result, after.model) ∧ before.Extends after ∧ after.Extends (cut b))

/-- The first hit, the successful write and the second hit after a racing
conflict all establish the same binding at callback return. -/
public theorem SubmittedBy.retained {bytes : ByteArray} {cut : World → Snapshot}
    (submitted : SubmittedBy config scope service id build key bytes a b)
    (sql : Transactions config scope service id cut) :
    (cut a).Extends (cut b) ∧ recorded (cut b).model (directIntent id bytes) key := by
  obtain ⟨db, targets, configured, trace⟩ := submitted
  obtain ⟨miss, read, write⟩ := sql db targets configured
  rcases trace with hit | ⟨mid, attempted, absent, allowed, issued | conflict⟩
  · obtain ⟨seen, prior, later, present⟩ := read _ _ _ _ _ hit
    exact ⟨prior.trans later, later.keeps ((Inventory.check_exact seen.checked _ _).mpr present)⟩
  · obtain ⟨rfl, called⟩ := issued
    obtain ⟨before, after, prior, committed, step, later⟩ := write _ _ _ _ _ allowed called
    have kept := (Runtime.hidden_receipt (initial := before.model) [] committed []).2
    obtain ⟨_, first, returned, _⟩ := miss _ _ absent
    exact ⟨(first.trans returned).trans (prior.trans (step.trans later)), later.keeps kept⟩
  · obtain ⟨_, raced, hit⟩ := conflict
    obtain ⟨_, _, prior, _, step, later⟩ := write _ _ _ _ _ allowed raced
    obtain ⟨_, first, returned, _⟩ := miss _ _ absent
    obtain ⟨seen, next, last, present⟩ := read _ _ _ _ _ hit
    have initial := (first.trans returned).trans (prior.trans step)
    exact ⟨initial.trans (later.trans (next.trans last)),
      last.keeps ((Inventory.check_exact seen.checked _ _).mpr present)⟩

/-- An indexed winner may have been admitted on a different listener.
A miss followed by a successful ensure uses exactly this listener's
approved build and placement bytes. The scope must be authorized at write
time. An ensure can itself replay a concurrently installed binding. -/
public def RegistrationSource (allows : Key → Identity → Json → Prop) (config : Json)
    (scope : Scope) (service : Service) (id : Identity) (build : Build) (key : Key)
    (bytes : ByteArray) (a b : World) : Prop :=
  ∃ db targets, Configured config scope service db targets ∧
    ((∃ s, Indexed db id build key bytes s b) ∨
      (allows key id config ∧ targets.find? (·.1 == build) = some (build, bytes) ∧
        ∃ mid, SQLite.lookup db id a = .ok none mid ∧
          Ensured db id bytes (.registered key) mid b))

/-- External permission for the actual allocator transaction. Reads and
conflicts need no new allocation authority. -/
public def MayRegister (allows : Key → Identity → Json → Prop) (config : Json)
    (scope : Scope) (service : Service) (id : Identity) (a b : World) : Prop :=
  ∀ db targets mid bytes key, Configured config scope service db targets →
    SQLite.lookup db id a = .ok none mid → Ensured db id bytes (.registered key) mid b →
    allows key id config

public theorem SubmittedBy.source {bytes : ByteArray} {allows : Key → Identity → Json → Prop}
    (submitted : SubmittedBy config scope service id build key bytes a b)
    (permit : MayRegister allows config scope service id a b) :
    RegistrationSource allows config scope service id build key bytes a b := by
  obtain ⟨db, targets, opened, trace⟩ := submitted
  refine ⟨db, targets, opened, ?_⟩
  rcases trace with hit | ⟨mid, attempted, absent, selected, issued | conflict⟩
  · exact .inl ⟨a, hit⟩
  · obtain ⟨rfl, called⟩ := issued
    exact .inr ⟨permit _ _ _ _ _ opened absent called, selected, mid, absent, called⟩
  · obtain ⟨_, _, read⟩ := conflict
    exact .inl ⟨_, read⟩

/-- The successful read starts with its own indexed lookup. -/
public theorem ObservedBy.retained {bytes : ByteArray} {cut : World → Snapshot}
    (observed : ObservedBy config scope service id build key bytes a)
    (sql : Transactions config scope service id cut) :
    ∃ mid, (cut a).Extends (cut mid) ∧
      recorded (cut mid).model (directIntent id bytes) key := by
  obtain ⟨db, targets, mid, configured, hit⟩ := observed
  obtain ⟨seen, prior, later, found⟩ := (sql db targets configured).2.1 _ _ _ _ _ hit
  exact ⟨mid, prior.trans later, later.keeps ((Inventory.check_exact seen.checked _ _).mpr found)⟩

/-- After a hidden commit, replacements must continue the same checked
prefix. This gives both key uniqueness and replay independent of capacity. -/
public theorem Snapshot.confirmed {allows : Key → Identity → Json → Prop}
    {early late : Snapshot} {bytes : ByteArray}
    (protectedRows : Protected allows late)
    (earlier : recorded early.model (directIntent id bytes) key)
    (later : early.Extends late) :
    late.model.Valid ∧ Approved allows id bytes key ∧
      ∀ upper, late.model.ensure upper (directIntent id bytes) = (.registered key, late.model) := by
  have kept := later.keeps earlier
  exact ⟨(Inventory.check_valid late.checked).2.1,
    protectedRows _ _ _ ((Inventory.check_exact late.checked _ _).mp kept),
    fun upper => late.model.ensure_replay upper _ _ kept⟩

end Hydra.Controller.BuildIngress.Session
