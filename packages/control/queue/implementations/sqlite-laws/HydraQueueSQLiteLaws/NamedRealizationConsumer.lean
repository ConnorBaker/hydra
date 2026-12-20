module

public import HydraQueueSQLite.NamedRealizationConsumer
public import HydraQueue.NamedRealizationConsumer
public import HydraQueue.NamedRealizationConsumer.Route
public import HydraWorkerRecoverySQLite.Recovery
public import HydraWorkerRecoverySQLite.ReservationScope
public import HydraCompletionApi.ResourceReservation.Json
public import HydraCompletionSQLite.ResourceReserved
import all HydraWorkerRecoverySQLite.ReservationScope
import all HydraQueue.NamedRealizationConsumer
public import HydraFoundationProof.WP
public import HydraCompletionSQLite.History
import all HydraCompletionSQLite.History
public import HydraQueueSQLite.DurableQueue.HeldRound
public import Std.Data.HashMap
import all HydraQueueSQLite.NamedRealizationConsumer
public import HydraQueueSQLiteLaws.DurableQueue.HeldRound

namespace Hydra.Controller.NamedRealizationConsumer

open Hydra.WP Std.WP

open Hydra.Completion

open Hydra.Agent

open Lean (FromJson Json fromJson?)

/-- The successful answers of an IO operation at every initial world
token under a fixed snapshot.
Error details and the identity of the final token are outside this comparison. -/
public def Answers {α : Type} (action : IO α) (p : α → Prop) : Prop :=
  ∀ (s : World) a, (∃ t, action s = .ok a t) ↔ p a

private theorem Answers.bind {α β : Type} {a : IO α} {k : α → IO β}
    {p : α → Prop} {q : α → β → Prop} (first : Answers a p)
    (next : ∀ x, Answers (k x) (q x)) :
    Answers (a >>= k) (fun y => ∃ x, p x ∧ q x y) := by
  intro s y
  constructor
  · rintro ⟨t, run⟩
    obtain ⟨x, u, ax, ky⟩ := EIO.bind_ok run
    exact ⟨x, (first _ _).mp ⟨_, ax⟩, (next x _ _).mp ⟨_, ky⟩⟩
  · rintro ⟨x, px, qy⟩
    obtain ⟨u, ax⟩ := (first s x).mpr px
    obtain ⟨t, ky⟩ := (next x u y).mpr qy
    exact ⟨t, EIO.bind_ok_iff.mpr ⟨x, u, ax, ky⟩⟩

private theorem decoded (row : String) : Answers (ReservationScope.decodeObservation .named row)
    (fun pair => ReservationScope.parseObservation .named row = .ok pair) := by
  intro s pair
  unfold ReservationScope.decodeObservation
  cases ReservationScope.parseObservation .named row with
  | ok a =>
    dsimp only
    rw [EIO.pure_eq]
    simp
  | error e =>
    dsimp only
    rw [EIO.throw_eq]
    simp

private theorem checked (id : Identity) {read : IO (String × Option String)}
    {p : (String × Option String) → Prop} (obs : Answers read p) :
    Answers (verifyObserved id read)
      (fun _ => p (id.history, some id.scope) ∧ ReservationScope.valid id.scope) := by
  unfold verifyObserved
  intro s u
  constructor
  · rintro ⟨t, run⟩
    obtain ⟨x, v, ax, test⟩ := EIO.bind_ok run
    split at test
    · rename_i h
      obtain ⟨rfl, valid⟩ := (show x = (id.history, some id.scope) ∧ _ from by simpa using h)
      exact ⟨(obs s _).mp ⟨v, ax⟩, valid⟩
    · rw [EIO.throw_eq] at test
      cases test
  · rintro ⟨px, valid⟩
    obtain ⟨v, ax⟩ := (obs s _).mpr px
    refine ⟨v, EIO.bind_ok_iff.mpr ⟨_, v, ax, ?_⟩⟩
    simp only [beq_self_eq_true, valid, Bool.and_self, ↓reduceIte]
    cases u
    exact EIO.pure_eq () v

/-- On one SQLite snapshot, suppose each handle checks the same BLOB
guard, and the guarded scope query returns exactly the original raw row
when that guard succeeds. The original three invocations and the single
joint verification agree on acceptance, including parse failures. This
does not assume that separate opens of a mutable path see one snapshot. -/
public theorem same_snapshot {id : Identity} (ledger : Ledger id)
    (sqlite database : System.FilePath) (guard : Prop) (rows : String → Prop)
    (domain : id.domain = "hydra_resource_reserved")
    (observer : ledger.observe = ReservationScope.observeSQLite sqlite database .named)
    (store : Answers (ledger.store.authority.lineage.forM (·.verify)) (fun _ => guard))
    (journal : Answers (ledger.journal.lineage.forM (·.verify)) (fun _ => guard))
    (scope : Answers (SQLiteHistory.query sqlite database ReservationScope.Family.named.observationSQL) rows)
    (joint : Answers (SQLiteHistory.queryPinned
        (SQLiteHistory.atIdentity id.domain id.history sqlite database) sqlite database
        ReservationScope.Family.named.observationSQL) (fun row => guard ∧ rows row))
    (s : World) :
    (∃ t, ledger.verify s = .ok () t) ↔ (∃ t, verifySQLite id sqlite database s = .ok () t) := by
  have a := store.bind (fun _ => journal.bind (fun _ => checked id (scope.bind decoded)))
  have b := checked id (joint.bind decoded)
  unfold Ledger.verify verifySQLite
  rw [observer]
  unfold ReservationScope.observePinnedSQLite ReservationScope.observeSQLite
  have route : ((SQLiteHistory.atIdentity id.domain id.history sqlite database).domain ==
      ReservationScope.Family.named.tables.1) = true := by
    change (id.domain == "hydra_resource_reserved") = true
    exact beq_iff_eq.mpr domain
  simp only [route, ↓reduceIte]
  exact (a s ()).trans (by
    rw [b s ()]
    grind)

private theorem client_keys (connect : Route → α) (routes : List Route)
    (start finish : Std.HashMap UInt64 α)
    (ok : routes.foldlM (addClient connect) start = .ok finish) :
    (routes.map Route.claimant).Nodup ∧
    (∀ k ∈ routes.map Route.claimant, k ∉ start) ∧
    ∀ k, k ∈ finish ↔ k ∈ start ∨ k ∈ routes.map Route.claimant := by
  induction routes generalizing start with
  | nil =>
    cases ok
    simp
  | cons hd tl ih =>
    rw [List.foldlM_cons] at ok
    unfold addClient at ok
    split at ok
    · rename_i valid
      have absent : hd.claimant ∉ start := by
        simp only [Bool.and_eq_true] at valid
        simpa using valid.2
      obtain ⟨nodup, unused, final⟩ :=
        ih (start.insert hd.claimant (connect hd)) ok
      simp only [Std.HashMap.mem_insert, beq_iff_eq] at unused final
      simp only [List.map_cons, List.nodup_cons, List.mem_cons]
      grind
    · cases ok

/-- A successful consumer has a route for exactly the configured claimants.
The same check rules out duplicate claimant IDs. -/
public theorem Config.client_keys {config : Config} {connect : Route → α}
    {clients : Std.HashMap UInt64 α} (ok : config.clients connect = .ok clients) :
    (config.realizationWorkers.toList.map Route.claimant).Nodup ∧
    ∀ k, k ∈ clients ↔ k ∈ config.realizationWorkers.map Route.claimant := by
  unfold Config.clients at ok
  split at ok
  · cases ok
  · rw [← Array.foldlM_toList] at ok
    obtain ⟨unique, _, mem⟩ := Hydra.Controller.NamedRealizationConsumer.client_keys _ _ _ _ ok
    exact ⟨unique, fun k => by simpa using mem k⟩

end Hydra.Controller.NamedRealizationConsumer
