import HydraWorkerRecoverySQLite.Recovery
import HydraWorker.ExecutionAuthority.Core
import HydraCompletionSQLite.Reserved

open Hydra.Agent.ExecutionAuthority Hydra.Agent.Recovery Hydra.Completion

private abbrev Held := Handle UInt64 UInt64 String
private abbrev Boundary := ManagedExecution UInt64 UInt64 String Unit

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def oldKey : Key := ⟨1, 1⟩

private def profile : String := "kept '|profile:'\n\x00"

private def grant {Decision Read : Type} (store : ReservedStore UInt64 UInt64 String Decision Read)
    (key : Key) (operation : UInt64)
    (expected : Option Authorized.Assignment := none) : IO Held := do
  store.reserve key
  let claimant : UInt64 := 7
  let .grant (.recorded (.granted assignment)) ← store.grant key operation ⟨claimant, expected, profile⟩
    | throw (IO.userError "expected a held test grant")
  return ⟨key, ⟨operation, claimant, assignment, profile⟩⟩

private def load (store : ReservedStore) : IO Held := do
  let some dispatch ← store.dispatch oldKey | throw (IO.userError "expected the original live grant")
  return ⟨oldKey, dispatch⟩

private def scope : String := "protected 'scope':\n\x00"

private def occurrence (handle : Held) : String :=
  s!"{handle.key.request}:{handle.key.generation}:{handle.dispatch.assignment}"

private def identity (handle : Held) : ExecutionIdentity := ⟨scope, occurrence handle⟩

private def evidence (execution : ExecutionIdentity) : Quiescence :=
  ⟨execution, "fenced and drained 'proof':\n\x00"⟩

private def boundary (retire : ExecutionIdentity → IO (Option Quiescence)) : Boundary where
  scope := scope
  occurrence := occurrence
  execute := fun _ _ => throw (IO.userError "a recovery worker unexpectedly launched work")
  quiesce := fun execution _ => retire execution

private def seed (sqlite db : System.FilePath) : IO Unit := do
  let store ← ReservedSQLite.openStore sqlite db "managed-recovery" 8
  discard <| openSQLite sqlite db
  discard <| grant store oldKey 1

private def requireProtected {Decision Read : Type}
    (store : ReservedStore UInt64 UInt64 String Decision Read) (handle : Held) : IO Unit := do
  let .error cause ← (store.release handle.key handle.dispatch.assignment).toBaseIO
    | throw (IO.userError "raw settlement bypassed managed launch closure")
  require (cause.toString.contains "managed slot settlement requires retirement and quiescence evidence")
    s!"unexpected settlement error {cause}"
  require ((← store.held).contains (handle.key, handle.dispatch.assignment))
    "rejected settlement still removed the managed hold"

private def claim (sqlite db : System.FilePath) : IO Unit := do
  let store ← ReservedSQLite.openStore sqlite db "managed-recovery" 8
  let journal ← openSQLite sqlite db
  let some managed := journal.managed | throw (IO.userError "expected a managed journal")
  let handle ← load store
  let execution := identity handle
  require (decide ((← managed.claim handle.key handle.dispatch execution) = .acquired))
    "the managed identity did not commit with the claim"
  require (!(← managed.recordQuiet handle.key handle.dispatch (evidence execution)))
    "the journal accepted evidence before retiring the claimed permission"
  requireProtected store handle
  -- Leave a pre-upgrade journal with a live claim for the next process.
  discard <| IO.Process.run {
    cmd := sqlite.toString
    args := #["-batch", "-bail", "-init", "/dev/null", "--", db.toString,
      "DROP TRIGGER hydra_worker_require_managed_settlement;"] }

private def confirm (sqlite db : System.FilePath) : IO Unit := do
  let store ← ReservedSQLite.openStore sqlite db "managed-recovery" 8
  let journal ← openSQLite sqlite db
  let handle ← load store
  let some managed := journal.managed | throw (IO.userError "expected a managed journal")
  requireProtected store handle
  require ((← managed.unsettled scope).size == 1) "reopening lost the protected claim"
  let execution := identity handle
  require (decide ((← managed.claim handle.key handle.dispatch execution) = .alreadyClaimed))
    "the managed claim could be consumed twice"
  let other ← grant store ⟨2, 1⟩ 2
  require (!(← (managed.claim other.key other.dispatch execution).toBaseIO).isOk)
    "another held grant reused a claimed physical identity"
  require (decide ((← journal.read other.key other.dispatch) = .unrecorded))
    "a rejected physical identity consumed the other grant"
  -- A constraint conflict and an explicit statement abort must both
  -- roll back the preceding launch insert before the shell can commit.
  let mutate := fun sql => IO.Process.run {
    cmd := sqlite.toString
    args := #["-batch", "-bail", "-init", "/dev/null", "--", db.toString, sql] }
  discard <| mutate "CREATE TRIGGER reject_binding AFTER INSERT ON hydra_worker_executions
    BEGIN SELECT RAISE(ABORT, 'binding rejected by fixture'); END;"
  let .error cause ← (managed.claim other.key other.dispatch (identity other)).toBaseIO
    | throw (IO.userError "a failed binding returned a claim")
  require (cause.toString.contains "binding rejected by fixture") s!"unexpected binding error {cause}"
  discard <| mutate "DROP TRIGGER reject_binding;"
  require (decide ((← journal.read other.key other.dispatch) = .unrecorded))
    "a binding error left an orphan launch"
  require ((← managed.read other.key other.dispatch).isNone)
    "a binding error retained a managed execution"
  require (decide ((← managed.claim other.key other.dispatch (identity other)) = .acquired))
    "a fresh occurrence could not consume the rolled-back grant"
  for held in [handle, other] do
    let some saved ← managed.read held.key held.dispatch
      | throw (IO.userError "a managed execution is missing after retry")
    require (decide (saved.identity = identity held) && saved.quiescence.isNone)
      "retry changed a physical identity or recorded spurious quiescence"
    require (decide ((← managed.claim held.key held.dispatch (identity held)) = .alreadyClaimed))
      "replaying the exact occurrence consumed another permission"
    requireProtected store held
  let witness ← IO.mkRef none
  let executor := boundary fun _ => witness.get
  let wrong ← openManagedWorker store journal { executor with scope := "replacement filesystem" }
  require (decide ((← wrong.bind handle) = .unavailable))
    "a different execution boundary adopted the claim"
  let worker ← openManagedWorker store journal executor
  require (decide ((← worker.bind handle) = .bound)) "the managed claim could not be recovered"
  let some observed ← worker.observe handle | throw (IO.userError "expected a recovered observation")
  require (observed.phase == .active && observed.reply.isNone)
    "a retained claim fabricated a physical result or precluded earlier execution"
  require (decide ((← worker.start handle) = .unavailable)) "a replacement could relaunch the claim"
  require ((← worker.revoke handle) == some .active) "journal retirement claimed physical closure"
  require ((← worker.confirmQuiescence handle) == some .active)
    "missing physical evidence confirmed quiescence"
  witness.set (some (evidence (identity other)))
  require ((← worker.confirmQuiescence handle) == some .active)
    "a receipt for a different physical occurrence confirmed quiescence"
  require (decide ((← worker.settle handle) = .busy)) "an ambiguous occurrence released its hold"
  requireProtected store handle
  require ((← store.held).contains (handle.key, handle.dispatch.assignment))
    "the ambiguous claim lost its hold"
  witness.set (some (evidence execution))
  require ((← worker.confirmQuiescence handle) == some .quiescent)
    "an exact positive observation failed to confirm quiescence"
  require ((← store.held).contains (handle.key, handle.dispatch.assignment))
    "confirming quiescence released before the settlement operation"

private def settle (sqlite db : System.FilePath) : IO Unit := do
  let store ← ReservedSQLite.openStore sqlite db "managed-recovery" 8
  let journal ← openSQLite sqlite db
  let some managed := journal.managed | throw (IO.userError "expected a managed journal")
  let handle ← load store
  let receipt := evidence (identity handle)
  let newer ← grant store handle.key 3 (some handle.dispatch.assignment)
  let wrongDispatch : Held := { handle with dispatch := { handle.dispatch with descriptor := "changed" } }
  require ((← managed.read wrongDispatch.key wrongDispatch.dispatch).isNone)
    "the managed journal disclosed a proof for a changed dispatch"
  require (!(← managed.recordQuiet wrongDispatch.key wrongDispatch.dispatch receipt))
    "the managed journal accepted a proof for a changed dispatch"
  require (!(← managed.recordQuiet handle.key handle.dispatch { receipt with evidence := "another proof" }))
    "a conflicting evidence reference replaced an immutable receipt"
  require (← managed.recordQuiet handle.key handle.dispatch receipt) "exact receipt retry failed"
  let worker ← openManagedWorker store journal
    (boundary fun _ => throw (IO.userError "recovery unnecessarily repeated the boundary observation"))
  require (decide ((← worker.bind handle) = .bound)) "the old quiescent hold failed to rebind after replacement"
  require ((← worker.confirmQuiescence handle) == some .quiescent)
    "reopening lost quiescence"
  require (decide ((← worker.settle handle) = .settled true))
    "retained evidence did not release the exact old hold"
  require ((← store.held).contains (newer.key, newer.dispatch.assignment))
    "recovery of the old assignment released the replacement's hold"
  let restarted ← openManagedWorker store journal
    (boundary fun _ => throw (IO.userError "settlement replay unnecessarily asked the boundary"))
  require (decide ((← restarted.bind handle) = .bound)) "proof tombstone did not bind after release"
  require (decide ((← restarted.settle handle) = .settled false))
    "retry after release did not observe the quiescent hold already absent"
  IO.println "Recovered a consumed managed claim using retained exact quiescence evidence"

private abbrev Sweep := Array (Held × Except IO.Error Settlement)

private def checkSweep (sweep : Sweep) (request operation : UInt64) (expected : Settlement) :
    IO Held := do
  let some (handle, result) := sweep.find? (fun row => row.1.key.request == request)
    | throw (IO.userError s!"unsettled inventory missed request {request}")
  require (handle.key.generation == 1 && handle.dispatch.operation == operation &&
      handle.dispatch.claimant == 7 && handle.dispatch.descriptor == profile)
    s!"inventory did not reconstruct the exact dispatch for request {request}"
  require (decide ((← IO.ofExcept result) = expected))
    s!"unexpected settlement for request {request}"
  return handle

private def seedCold (sqlite db : System.FilePath) : IO Unit := do
  let store ← ReservedSQLite.openStore sqlite db "managed-recovery" 8
  let journal ← openSQLite sqlite db
  let some managed := journal.managed | throw (IO.userError "expected a managed journal")
  let take := fun (handle : Held) (execution : ExecutionIdentity) => do
    require (decide ((← managed.claim handle.key handle.dispatch execution) = .acquired))
      "could not claim the exact cold recovery fixture"

  let retiredAndReleased ← grant store ⟨6, 1⟩ 26
  let releasedIdentity := identity retiredAndReleased
  take retiredAndReleased releasedIdentity
  require (decide ((← journal.retire retiredAndReleased.key retiredAndReleased.dispatch) = .claimed))
    "could not retire the fixture released before cold recovery"
  require (← managed.recordQuiet retiredAndReleased.key retiredAndReleased.dispatch (evidence releasedIdentity))
    "fixture release had no proof"
  require (← store.release retiredAndReleased.key retiredAndReleased.dispatch.assignment)
    "fixture was not released"

  let old ← grant store oldKey 20
  take old (identity old)
  discard <| grant store oldKey 21 (some old.dispatch.assignment)
  let authorized ← grant store ⟨2, 1⟩ 22
  take authorized (identity authorized)
  let retired ← grant store ⟨3, 1⟩ 23
  take retired (identity retired)
  require (decide ((← journal.retire retired.key retired.dispatch) = .claimed))
    "could not request retirement of a current claimed launch"
  let foreign ← grant store ⟨4, 1⟩ 24
  take foreign { identity authorized with boundary := "other scope" }
  let legacy ← grant store ⟨5, 1⟩ 25
  require (decide ((← journal.claim legacy.key legacy.dispatch) = .acquired))
    "ordinary fixture had no claim"
  let resolved ← grant store ⟨7, 1⟩ 27
  take resolved (identity resolved)
  let .committed ← store.resolve resolved.key resolved.dispatch.claimant resolved.dispatch.assignment .failed
    | throw (IO.userError "fixture did not resolve while still holding a slot")
  let unused ← grant store ⟨8, 1⟩ 28
  require (decide ((← journal.retire unused.key unused.dispatch) = .unused))
    "unused fixture could not retire"

private def recoverCold (sqlite db : System.FilePath) (retry : Bool) : IO Unit := do
  let store ← ReservedSQLite.openStore sqlite db "managed-recovery" 8
  let journal ← openSQLite sqlite db
  let worker ← openManagedWorker store journal (boundary fun execution => do
    if execution.occurrence.startsWith "1:" && !retry then
      throw (IO.userError "lost physical boundary observation")
    if execution.occurrence.startsWith "2:" then
      throw (IO.userError "current unretired launch reached the physical boundary")
    return some (evidence execution))
  require (← (·.isEmpty) <$> worker.inventory) "cold worker unexpectedly began with an inventory"
  let sweep ← worker.recoverUnsettled
  if retry then
    require (sweep.size == 2) "cold retry rediscovered a released assignment"
    discard <| checkSweep sweep 1 20 (.settled true)
  else
    require (sweep.size == 4) "cold inventory exposed a foreign, ordinary, unused or released claim"
    require (sweep.any fun (handle, result) => handle.key == oldKey && !result.isOk)
      "the uncertain old occurrence was not isolated from the other rows"
    discard <| checkSweep sweep 3 23 (.settled true)
    discard <| checkSweep sweep 7 27 (.settled true)
  let authorized ← checkSweep sweep 2 22 .busy
  require (decide ((← journal.read authorized.key authorized.dispatch) = .claimed))
    "the sweep retired a current claim without a request to retire"
  let some current ← store.dispatch oldKey | throw (IO.userError "recovery lost the replacement dispatch")
  require (current.operation == 21) "recovery modified the replacement"
  require ((← store.held).size == (if retry then 5 else 6)) "unexpected held inventory after cold recovery"
  if retry then
    let again ← worker.recoverUnsettled
    require (again.size == 1) "settled recovery was not idempotent"
    discard <| checkSweep again 2 22 .busy
    IO.println "Discovered exact managed handles after a cold restart and preserved current work"

private def recoverPaged (sqlite db : System.FilePath) : IO Unit := do
  seedCold sqlite db
  let store ← ReservedSQLite.openStore sqlite db "managed-recovery" 8
  let journal ← openSQLite sqlite db
  let available ← IO.mkRef true
  let executor := boundary fun execution => do
    if execution.occurrence.startsWith "1:" && !(← available.get) then
      throw (IO.userError "the old physical occurrence is temporarily unavailable")
    if execution.occurrence.startsWith "2:" then
      throw (IO.userError "an unretired current claim reached the boundary")
    return some (evidence execution)
  let some managed := journal.managed | throw (IO.userError "expected a managed journal")
  let #[old] ← managed.unsettled scope { after := none, limit := some 1 }
    | throw (IO.userError "expected the superseded claim on the first page")
  let original : Held := ⟨old.key, old.dispatch⟩
  let successor ← load store
  require (old.key == oldKey && old.dispatch.operation == 20 && successor.dispatch.operation == 21)
    "wrong original or successor on the protected ledger"
  let check := fun (_ : Held) => (throw (IO.userError "recovery checked a new launch") : IO Bool)
  let attempts ← IO.mkRef 0
  let replay := fun (observed : String) => do
    let delayed := { managed with
      unsettled := fun _ _ => pure #[{old with occurrence := observed}]
      retireUnsettled := fun key dispatch execution => do
        attempts.modify (· + 1)
        managed.retireUnsettled key dispatch execution }
    let stale ← openManagedWorker store { journal with managed := some delayed } executor
    let checked := stale.withLaunchCheck check
    let (_, answers) ← checked.reconcileManagedPage none 1
    return answers
  let crossed ← replay "crossed"
  require ((← store.held).contains (old.key, old.dispatch.assignment))
    "a changed occurrence released the original hold"
  let refused ← checkSweep crossed 1 20 .unknown
  require (refused.dispatch == original.dispatch && (← attempts.get) == 0)
    "a changed occurrence reached the retirement authority"

  available.set false
  let worker := (← openManagedWorker store journal executor).withLaunchCheck check
  let (first, path) ← worker.reconcileManagedPage none 2
  let some first := first | throw (IO.userError "expected a full first recovery page")
  require (path.size == 2 && first.key.request == 2) "the recovery page exceeded or skipped its bound"
  require (path.any fun (handle, result) => handle.key == oldKey && !result.isOk)
    "the first observation fault was not isolated"
  let current ← checkSweep path 2 22 .busy

  let (next, later) ← worker.reconcileManagedPage (some first) 2
  let some next := next | throw (IO.userError "expected a full second recovery page")
  require (later.size == 2 && next.key.request == 7) "the second page did not advance past the fault"
  discard <| checkSweep later 3 23 (.settled true)
  discard <| checkSweep later 7 27 (.settled true)
  let (wrapped, tail) ← worker.reconcileManagedPage (some next) 2
  require (wrapped.isNone && tail.isEmpty) "the end of the scope did not wrap the scan"

  available.set true
  let peer := (← openManagedWorker store journal executor).withLaunchCheck check
  let retry ← IO.asTask (prio := .dedicated) (worker.reconcileManagedPage wrapped 2)
  let concurrent ← IO.asTask (prio := .dedicated) (peer.reconcileManagedPage wrapped 2)
  let a ← IO.ofExcept (← IO.wait retry)
  let b ← IO.ofExcept (← IO.wait concurrent)
  let releases := (a.2 ++ b.2).filter fun (handle, result) =>
    match result with
    | .ok (.settled true) => handle.key == oldKey
    | _ => false
  let #[(winner, _)] := releases
    | throw (IO.userError "two workers did not settle the recovered hold exactly once")
  require (winner.dispatch == original.dispatch) "recovery released a different assignment"
  let some prior ← managed.read old.key old.dispatch | throw (IO.userError "missing retained evidence")
  require (decide (prior.identity = identity original) &&
      prior.quiescence == some (evidence (identity original)).evidence)
    "the recovered hold lost its exact closure observation"
  let late ← checkSweep (← replay old.occurrence) 1 20 (.settled false)
  let some kept ← managed.read old.key old.dispatch | throw (IO.userError "late retry erased the receipt")
  require (late.dispatch == original.dispatch && (← attempts.get) == 1 &&
      decide (prior.identity = kept.identity) && prior.quiescence == kept.quiescence &&
      !(← store.held).contains (old.key, old.dispatch.assignment))
    "late retry changed the original settlement"
  require (decide ((← journal.read current.key current.dispatch) = .claimed))
    "the sweeps retired an unretired current claim"
  require ((← store.held).contains (current.key, current.dispatch.assignment))
    "the sweeps released an unretired current claim"
  require ((← store.dispatch oldKey) == some successor.dispatch &&
      (← store.held).contains (oldKey, successor.dispatch.assignment))
    "recovery of a superseded assignment changed its successor's hold"
  IO.println "Bounded recovery continued past a failed occurrence, wrapped, and settled exactly once on concurrent retry."

private def separateLedgers (sqlite db : System.FilePath) : IO Unit := do
  let ordinary ← ReservedSQLite.openStore sqlite db "ordinary" 1
  let evidenced ← ReservedSQLite.openEvidenceStore sqlite db "evidenced" 1
  let journal ← openSQLite sqlite db
  let handle ← grant ordinary oldKey 1
  require (!(← isEvidenceEnabledSQLite sqlite db)) "ordinary activation enabled the evidence ledger"
  let evidenceJournal ← openEvidenceSQLite sqlite db
  require (← isEvidenceEnabledSQLite sqlite db) "evidence activation did not establish its own authority"
  let matching ← grant evidenced oldKey 1
  require (decide (matching = handle)) "fixture needs identical grant records in both ledgers"
  let some managed := journal.managed | throw (IO.userError "missing ordinary managed journal")
  let some evidenceManaged := evidenceJournal.managed | throw (IO.userError "missing evidenced managed journal")
  let ordinaryIdentity := identity handle
  let evidencedIdentity : ExecutionIdentity := { ordinaryIdentity with boundary := "evidenced scope" }
  require (decide ((← managed.claim handle.key handle.dispatch ordinaryIdentity) = .acquired))
    "could not claim ordinary fixture"
  require ((← evidenceManaged.read matching.key matching.dispatch).isNone)
    "evidence journal borrowed an ordinary claim"
  require (decide ((← evidenceManaged.claim matching.key matching.dispatch evidencedIdentity) = .acquired))
    "evidenced claim conflicted with the matching ordinary grant"
  let .committed ← evidenced.resolve matching.key matching.dispatch.claimant matching.dispatch.assignment .failed
    | throw (IO.userError "could not resolve exact evidence fixture")
  require (← evidenceManaged.retireUnsettled matching.key matching.dispatch evidencedIdentity)
    "evidence journal did not retire its own finished dispatch"
  requireProtected evidenced matching
  require (!(← managed.retireUnsettled handle.key handle.dispatch ordinaryIdentity))
    "ordinary journal saw the evidence ledger's resolution"
  require (← evidenceManaged.recordQuiet matching.key matching.dispatch (evidence evidencedIdentity))
    "evidenced quiescence was not retained"
  require (← evidenced.release matching.key matching.dispatch.assignment)
    "evidenced release failed"
  require (!(← evidenced.release matching.key matching.dispatch.assignment))
    "evidenced release replay freed capacity twice"
  let unused ← grant evidenced ⟨2, 1⟩ 2
  let .unused ← evidenceJournal.retire unused.key unused.dispatch
    | throw (IO.userError "unused retirement failed")
  require (← evidenced.release unused.key unused.dispatch.assignment) "unused release failed"
  let direct ← grant evidenced ⟨3, 1⟩ 3
  let .acquired ← evidenceJournal.claim direct.key direct.dispatch
    | throw (IO.userError "direct claim failed")
  -- This direct claimant did no physical work.
  require (← evidenced.release direct.key direct.dispatch.assignment) "direct release failed"
  require ((← evidenceManaged.unsettled evidencedIdentity.boundary).isEmpty)
    "evidenced release stayed in the managed inventory"
  require ((← managed.unsettled ordinaryIdentity.boundary).size == 1)
    "evidenced release cleared the ordinary inventory"
  require ((← ordinary.held).contains (handle.key, handle.dispatch.assignment))
    "evidenced release cleared the matching ordinary hold"
  IO.println "Separated launch authorities for status-only and evidence-retaining SQLite pools"

-- Same numeric occurrence, different immutable dispatch. Check both the
-- cache lookup and the real journal's refusal before the valid launch.
private def exactLaunch (sqlite directory : System.FilePath) : IO Unit := do
  let db := directory / "worker"
  let store ← ReservedSQLite.openStore sqlite db "exact" 1
  let journal ← openSQLite sqlite db
  let some claims := journal.managed | throw (IO.userError "missing managed journal")
  let some pin := store.lineage | throw (IO.userError "missing ledger pin")
  let h ← grant store oldKey 1
  let events ← IO.mkRef (#[] : Array String)
  let note := fun tag => events.modify (·.push tag)
  let observed := { store with lineage := some { pin with verify := note "store" *> pin.verify } }
  let watched := { journal with lineage := journal.lineage.map fun p =>
    { p with verify := note "journal" *> p.verify } }
  let started ← IO.Promise.new (α := Bool)
  let executor := { boundary (fun _ => pure none) with
    pinLedger := fun line => do
      require (line.map (·.identity) == some pin.identity) "wrong ledger at pin"
      note "pin"
    execute := fun id work => started.resolve (id == identity h && work == h) }
  let foreign := { watched with lineage := some { pin with domain := "changed" } }
  require (!(← (openManagedWorker observed foreign executor).toBaseIO).isOk &&
    (← events.get).isEmpty) "mismatched origin reached a verifier or pin"
  require (!(← (openManagedWorker observed { watched with managed := none } executor).toBaseIO).isOk &&
    (← events.get) == #["journal", "store"]) "missing managed capability reached pinning"
  events.set #[]
  let worker ← openManagedWorker observed watched executor
  require ((← events.get) == #["journal", "store", "pin"]) "changed verification or pin order"
  let worker := worker.withLaunchCheck (fun _ => pure true)
  let altered := #[{ h.dispatch with operation := 2 }, { h.dispatch with claimant := 8 },
                   { h.dispatch with descriptor := "other" }]
  for dispatch in altered do
    let wrong : Held := ⟨h.key, dispatch⟩
    require (identity wrong == identity h) "expected an occurrence collision"
    let .refused ← claims.claim h.key dispatch (identity wrong)
      | throw (IO.userError "journal accepted the wrong dispatch")
    let .unavailable ← worker.bind wrong | throw (IO.userError "bound an unrecorded dispatch")
  let .bound ← worker.bind h | throw (IO.userError "valid handle refused")
  let rival ← openManagedWorker store journal executor
  let .bound ← rival.bind h | throw (IO.userError "rival could not bind before claim")
  for dispatch in altered do
    let wrong : Held := ⟨h.key, dispatch⟩
    let .conflict ← worker.bind wrong | throw (IO.userError "accepted a cache collision")
    let .unavailable ← worker.start wrong | throw (IO.userError "posted a different handle")
  let .started ← worker.start h | throw (IO.userError "exact launch refused")
  require (← IO.wait started.result!) "boundary received a different action"
  let .unavailable ← rival.start h | throw (IO.userError "rival relaunched the claim")
  requireProtected store h

-- Bind before a different caller claims. Restoring a snapshot with the
-- same grant and ledger name defeats the single protected history premise.
-- The external claimant performs no physical work in this fixture.
private def pendingRevoke (sqlite directory : System.FilePath) (rollback : Bool) : IO Unit := do
  let db := directory / "store"
  let snapshot := directory / "snapshot"
  let store ← ReservedSQLite.openStore sqlite db "revoke" 1
  let journal ← openSQLite sqlite db
  let some managed := journal.managed | throw (IO.userError "expected managed journal")
  let h ← grant store oldKey 1
  let worker ← openManagedWorker store journal { boundary (fun _ => pure none) with
    execute := fun _ _ => pure () }
  let .bound ← worker.bind h | throw (IO.userError "binding unavailable")
  let some pin := worker.ledgerIdentity | throw (IO.userError "no ledger pin")
  let escaped := snapshot.toString.replace "'" "''"
  discard <| IO.Process.run {
    cmd := sqlite.toString
    args := #["-batch", "-bail", "-init", "/dev/null", "--", db.toString,
      s!"VACUUM INTO '{escaped}';"] }
  let .acquired ← managed.claim h.key h.dispatch (identity h)
    | throw (IO.userError "missing external claim")
  let some .pending ← worker.revoke h | throw (IO.userError "expected deferred revoke")
  let .retiredClaimed ← journal.read h.key h.dispatch | throw (IO.userError "not retired")
  if rollback then IO.FS.rename snapshot db
  let reopened ← ReservedSQLite.openStore sqlite db "revoke" 1
  require (reopened.lineage.map (·.identity) == some pin && (← load reopened) == h &&
    (← reopened.held) == #[(h.key, h.dispatch.assignment)]) "changed ledger pin, dispatch or charge"
  let before := if rollback then Permission.unrecorded else .retiredClaimed
  require (decide ((← journal.read h.key h.dispatch) = before)) "unexpected permission before retry"
  let some pre ← worker.observe h | throw (IO.userError "missing entry")
  require (pre.phase == .pending && pre.reply.isNone) "pending cache changed"
  let result ← worker.start h
  let some post ← worker.observe h | throw (IO.userError "missing observation")
  let after := if rollback then Permission.claimed else .retiredClaimed
  require (decide ((← journal.read h.key h.dispatch) = after)) "unexpected permission after retry"
  if rollback then
    let .started := result | throw (IO.userError "expected fresh start after rollback")
    require (post.phase == .active) "expected active"
  else
    let .unavailable := result | throw (IO.userError "expected refusal")
    require (post.phase == .pending && post.reply.isNone) "expected pending"

def main : List String → IO Unit
  | ["pending-revoke", sqlite] => do
    IO.FS.withTempDir fun dir => exactLaunch sqlite dir
    for rollback in [false, true] do
      IO.FS.withTempDir fun dir => pendingRevoke sqlite dir rollback
  | ["seed", sqlite, database] => seed sqlite database
  | ["claim", sqlite, database] => claim sqlite database
  | ["confirm", sqlite, database] => confirm sqlite database
  | ["settle", sqlite, database] => settle sqlite database
  | ["seed-cold", sqlite, database] => seedCold sqlite database
  | ["recover-cold", sqlite, database] => recoverCold sqlite database false
  | ["retry-cold", sqlite, database] => recoverCold sqlite database true
  | ["paged", sqlite, database] => recoverPaged sqlite database
  | ["namespaces", sqlite, database] => separateLedgers sqlite database
  | _ => throw (IO.userError "expected managed recovery fixture mode, SQLite executable, and database")
