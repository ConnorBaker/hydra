module

public import Hydra.Controller.NamedRealizationConsumer
public import Hydra.Agent.Recovery
public import Hydra.Agent.ReservationScope
public import Hydra.Completion.ResourceReservation
import Hydra.Completion.ResourceReservedSQLite
import all Hydra.Agent.ReservationScope
import all Hydra.Controller.NamedRealizationConsumer
import Hydra.EST
import all Init.System.IO
public import Hydra.Completion.SQLiteHistory
import all Hydra.Completion.SQLiteHistory
import all Init.System.ST
import Hydra.Controller.DurableQueue.SQLiteCursor
public import Std.Data.HashMap

/-! Recover a bounded page of named realization holds from a SQLite queue. -/

namespace Hydra.Controller.NamedRealizationConsumer

open Hydra.Completion
open Hydra.Agent
open Lean (FromJson Json fromJson?)

/-- Endpoint for one claimant of a protected worker ledger. -/
public structure Route where
  claimant : UInt64
  host : String
  port : Nat
  timeoutMs : Option Nat := none
  deriving FromJson

/-- Admission and consumer configurations may share a file. -/
public structure Config where
  sqlite : Option System.FilePath := none
  ledger : System.FilePath
  pool : String
  resourceLimits : Array ResourceReservation.Limit
  realizationWorkers : Array Route
  realizationBatch : Option Nat := none
  interval : Option Nat := none
  deriving FromJson

/-- The SQLite consumer opens both handles at this path and pin. Every
command checks the pin and activation together in a fresh transaction. -/
public def verifySQLite (id : Identity) (sqlite database : System.FilePath) : IO Unit :=
  verifyObserved id (ReservationScope.observePinnedSQLite sqlite database .named
    (SQLiteHistory.atIdentity id.domain id.history sqlite database))

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- The successful answers of an IO operation at every initial world
token under a fixed snapshot.
Error details and the identity of the final token are outside this comparison. -/
public def Answers {α : Type} (action : IO α) (p : α → Prop) : Prop :=
  ∀ (s : Token) a, (∃ t, action s = .ok a t) ↔ p a

private theorem Answers.bind {α β : Type} {a : IO α} {k : α → IO β}
    {p : α → Prop} {q : α → β → Prop} (first : Answers a p)
    (next : ∀ x, Answers (k x) (q x)) :
    Answers (a >>= k) (fun y => ∃ x, p x ∧ q x y) := by
  intro s y
  constructor
  · rintro ⟨t, run⟩
    obtain ⟨x, u, ax, ky⟩ := EST.bind_ok.mp run
    exact ⟨x, (first _ _).mp ⟨_, ax⟩, (next x _ _).mp ⟨_, ky⟩⟩
  · rintro ⟨x, px, qy⟩
    obtain ⟨u, ax⟩ := (first s x).mpr px
    obtain ⟨t, ky⟩ := (next x u y).mpr qy
    exact ⟨t, EST.bind_ok.mpr ⟨x, u, ax, ky⟩⟩

private theorem decoded (row : String) : Answers (ReservationScope.decodeObservation .named row)
    (fun pair => ReservationScope.parseObservation .named row = .ok pair) := by
  intro s pair
  unfold ReservationScope.decodeObservation
  cases ReservationScope.parseObservation .named row with
  | ok a =>
    change (∃ t, EST.Out.ok a s = EST.Out.ok pair t) ↔ _
    simp
  | error e =>
    change (∃ t, EST.Out.error e s = EST.Out.ok pair t) ↔ _
    simp

private theorem checked (id : Identity) {read : IO (String × Option String)}
    {p : (String × Option String) → Prop} (obs : Answers read p) :
    Answers (verifyObserved id read)
      (fun _ => p (id.history, some id.scope) ∧ ReservationScope.valid id.scope) := by
  unfold verifyObserved
  intro s u
  constructor
  · rintro ⟨t, run⟩
    obtain ⟨x, v, ax, test⟩ := EST.bind_ok.mp run
    split at test
    · rename_i h
      obtain ⟨rfl, valid⟩ := (show x = (id.history, some id.scope) ∧ _ from by simpa using h)
      exact ⟨(obs s _).mp ⟨v, ax⟩, valid⟩
    · cases test
  · rintro ⟨px, valid⟩
    obtain ⟨v, ax⟩ := (obs s _).mpr px
    refine ⟨v, EST.bind_ok.mpr ⟨_, v, ax, ?_⟩⟩
    simp only [beq_self_eq_true, valid, Bool.and_self, ↓reduceIte]
    cases u
    rfl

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
    (s : Token) :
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

private def addClient (connect : Route → α) (clients : Std.HashMap UInt64 α) (route : Route) :
    Except String (Std.HashMap UInt64 α) := do
  unless !route.host.trimAscii.isEmpty && 0 < route.port && route.port < UInt16.size &&
      0 < route.timeoutMs.getD 5000 && !clients.contains route.claimant do
    throw "configure distinct claimants with a host, port and positive deadline"
  return clients.insert route.claimant (connect route)

/-- Validate the same configured routes for dispatch and for an optional
startup observation. Each claimant names one realization route. -/
public def Config.clients (config : Config) (connect : Route → α) :
    Except String (Std.HashMap UInt64 α) := do
  if config.realizationWorkers.isEmpty then throw "configure at least one realization worker"
  config.realizationWorkers.foldlM (addClient connect) {}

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

/-- Scan a bounded page, resuming from the claimant roster's durable cursor
across process replacements. Each uncertain attempt keeps its own charge. -/
public def runFile (file : System.FilePath) (first last : UInt64) (once : Bool)
    (connect : Route → WorkerDispatch.ScopedTransport) : IO Unit := do
  let config : Config ← IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)
  let some sqlite ← (match config.sqlite with
    | some file => pure (some file)
    | none => return (← IO.getEnv "HYDRA_SCHEDULER_SQLITE").map System.FilePath.mk)
    | throw (IO.userError "configure SQLite or set HYDRA_SCHEDULER_SQLITE")
  unless sqlite.isAbsolute && config.ledger.isAbsolute do
    throw (IO.userError "configure absolute SQLite and ledger paths")
  let batch := config.realizationBatch.getD 8
  let interval := config.interval.getD 1000
  unless 0 < batch && batch ≤ 32 && 0 < interval && interval < UInt32.size do
    throw (IO.userError "configure a realization batch of 1 through 32 and a positive uint32 poll interval")
  -- Pin the history and route before any independent open. A path
  -- replacement cannot redirect even the pool configuration transaction.
  let inspect := ReservationScope.observeSQLite sqlite config.ledger .named
  let (history, some scope) ← inspect
    | throw (IO.userError "the named worker ledger has no active scope")
  let id : Identity := ⟨"hydra_resource_reserved", history, scope⟩
  let verify := do
    unless (← inspect) == (history, some scope) do
      throw (IO.userError "named worker ledger changed since startup")
  let lineage := SQLiteHistory.atIdentity id.domain history sqlite config.ledger
  let named ← SQLiteHistory.queryPinned lineage sqlite config.ledger "
    SELECT EXISTS (SELECT 1 FROM hydra_queue_capacity_mode WHERE mode = 'named')
       AND EXISTS (SELECT 1 FROM hydra_queue_registration_binding WHERE singleton = 1);"
  unless named == "1" do throw (IO.userError "expected an initialized named-capacity queue ledger")
  let clients ← IO.ofExcept (config.clients connect)
  verify
  let store ← ResourceReservedSQLite.openPinnedStore sqlite config.ledger config.pool config.resourceLimits lineage
  let journal ← Recovery.openNamedSQLite sqlite config.ledger (some lineage) (some scope)
  let ledger ← attach id store journal inspect
  let observe ← DurableQueue.SQLiteCursor.openRealizationSweep sqlite config.ledger
    (config.realizationWorkers.map (·.claimant)) lineage
  repeat
    if ← IO.checkCanceled then return
    try
      verify
      let cursor ← observe
      let (rows, marker) ← ResourceReservedSQLite.heldRound sqlite config.ledger last cursor.after batch first
        (some lineage)
      let tasks ← rows.mapM fun row => IO.asTask (prio := .dedicated) do
        let some client := clients[row.call.request.claimant]?
          | throw (IO.userError "no route for this realization claimant")
        advanceWith ledger (verifySQLite id sqlite config.ledger) client row.call row.assignment
      let mut failed := false
      for (row, task) in rows.zip tasks do
        if let .error cause ← IO.wait task then
          failed := true
          IO.eprintln s!"hydra-scheduler: held realization {row.anchor}: {cause}"
      verify
      if let some token := marker then discard <| cursor.advance token
      if failed && once then throw (IO.userError "the realization pass had unavailable observations")
    catch cause =>
      if once then throw cause
      IO.eprintln s!"hydra-scheduler: realization sweep: {cause}"
    if once then return
    IO.sleep interval.toUInt32

end Hydra.Controller.NamedRealizationConsumer
