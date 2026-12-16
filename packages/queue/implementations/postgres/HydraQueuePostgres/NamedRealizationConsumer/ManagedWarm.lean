module

public import HydraCompletionApi.ReservedEvidence
public import HydraWorker.LaunchDescriptor.NamedCapacity
public import HydraCompletionPostgres.ResourceReserved.Decision
public import HydraWorker.WorkerDispatch
public import HydraQueuePostgres.HeldRound.Cursor
import all HydraCompletionPostgres.ResourceReserved
import HydraFoundation.EST
import HydraQueue.DurableQueue.RequestRange
import all Init.System.IO
import all Init.System.ST

/-! One bounded observation of pre-existing named realization grants.
Trust the issuer and the authenticated route to the original execution boundary.
The worker alone owns entry, completion and physical release. -/

namespace Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedWarm

open Hydra.Completion Hydra.Agent ResourceReservedPostgres

/-- One protected writer, the existing evidenced reservation handle and a
fixed claimant. The caller checks the execution route and interprets the
worker's named receipt at its own deployment boundary. -/
public structure Owner where
  writer : Hydra.Sql.Postgres.Transaction
  pool : String
  limits : Array ResourceReservation.Limit
  store : ReservedEvidenceStore UInt64 UInt64 String ByteArray
  claimant : UInt64
  /-- Service policy shared by admission and held visits. -/
  supports : LaunchDescriptor.Expected → Bool
  scope : String
  verify : HeldPage.Row → IO Unit
  challenge : IO Bool
  transport : WorkerDispatch.ScopedTransport
  accept : Control.DispatchHandle → ByteArray → Bool

private def Owner.decision (owner : Owner) (pin : LedgerLineage) (row : HeldPage.Row) :=
  Decision.read owner.writer pin owner.pool owner.limits row.call .managedWarm

private def Owner.current (owner : Owner) (pin : LedgerLineage) (row : HeldPage.Row) : IO Unit := do
  let view ← owner.decision pin row
  unless view.entry = .pending (some row.assignment) ∧ view.winner = some ⟨row, true⟩ ∧
      view.receipt = some (.recorded (.granted row.assignment)) ∧ view.charged = some true do
    throw (IO.userError "expected the current held managed warm assignment")

/-- Recheck the supplied dispatch immediately before a scoped command. -/
public def Owner.check (owner : Owner) (pin : LedgerLineage) (row : HeldPage.Row)
    (handle : Control.DispatchHandle) : IO Unit := do
  unless row.call.request.claimant = owner.claimant ∧
      handle = ⟨row.call.key, row.call.operation, owner.claimant, row.assignment, row.call.request.descriptor⟩ do
    throw (IO.userError "changed managed warm dispatch")
  owner.verify row
  owner.current pin row

/-- The last local check preserves every comparison coordinate and the
original named demand. The subsequent worker claim still decides Start. -/
public theorem Owner.checked_winner {owner : Owner} {pin row handle}
    {s t : ST.Internal.Void IO.RealWorld} (ok : owner.check pin row handle s = .ok () t) :
    row.call.request.claimant = owner.claimant ∧
    handle = ⟨row.call.key, row.call.operation, owner.claimant, row.assignment, row.call.request.descriptor⟩ ∧
    ∃ u view, owner.verify row s = .ok () u ∧
      Decision.read owner.writer pin owner.pool owner.limits row.call .managedWarm u = .ok view t ∧
      view.entry = .pending (some row.assignment) ∧ view.winner = some ⟨row, true⟩ ∧
      view.receipt = some (.recorded (.granted row.assignment)) ∧ view.charged = some true := by
  unfold check at ok
  split at ok
  case isFalse => contradiction
  rename_i same
  obtain ⟨_, _, verified, current⟩ := EST.bind_ok.mp ok
  unfold Owner.current at current
  obtain ⟨_, _, observed, result⟩ := EST.bind_ok.mp current
  split at result
  case isFalse => contradiction
  cases result
  exact ⟨same.1, same.2, _, _, verified, observed, by assumption⟩

/-- Challenge the configured route once per visit. The returned client
repeats the route and winner checks for each individual command. -/
public def Owner.connect (owner : Owner) (pin : LedgerLineage) (row : HeldPage.Row)
    (handle : Control.DispatchHandle) : IO WorkerDispatch.Client := do
  owner.check pin row handle
  unless ← owner.challenge do throw (IO.userError "managed warm route challenge failed")
  return ⟨fun h command => do
    if let .error cause ← (owner.check pin row h).toBaseIO then return .error (.unobserved cause)
    owner.transport.send owner.scope h command⟩

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {owner : Owner} {pin : LedgerLineage} {row : HeldPage.Row}
  {handle h : Control.DispatchHandle} {client : WorkerDispatch.Client}
  {s t a b : Token} {command : Control.Command}

/-- Each call uses the state returned by its own check, including
transport failures and refused commands. -/
public theorem Owner.connected (ok : owner.connect pin row handle s = .ok client t) :
    (∃ u, owner.check pin row handle s = .ok () u ∧ owner.challenge u = .ok true t) ∧
    ∀ h cmd q, client.send h cmd q =
      match owner.check pin row h q with
      | .error cause u => ⟨.error (.unobserved cause), u⟩
      | .ok _ u => owner.transport.send owner.scope h cmd u := by
  unfold Owner.connect at ok
  obtain ⟨⟨⟩, u, checked, next⟩ := EST.bind_ok.mp ok
  obtain ⟨decision, v, challenge, done⟩ := EST.bind_ok.mp next
  cases decision <;> cases done
  refine ⟨⟨u, checked, challenge⟩, ?_⟩
  intro h cmd q
  have base {α β} (f : BaseIO α) (g : α → BaseIO β) (q : Token) :
      (f >>= g) q = g (f q).val (f q).state := rfl
  simp only [base, EIO.toBaseIO]
  cases owner.check pin row h q <;> rfl

/-- A client yielding a reply passed the challenge and used a separate
verification and charged winner read at this command. The two checks
can observe different directory revisions and worker instances. -/
public theorem Owner.command_checked {reply : Control.Reply}
    (ok : owner.connect pin row handle s = .ok client t)
    (sent : (client.send h command).toIO a = .ok (.ok reply) b) :
    (∃ u, owner.check pin row handle s = .ok () u ∧ owner.challenge u = .ok true t) ∧
    h = handle ∧ row.call.request.claimant = owner.claimant ∧
    h = ⟨row.call.key, row.call.operation, owner.claimant, row.assignment, row.call.request.descriptor⟩ ∧
    ∃ u v view, owner.verify row a = .ok () u ∧
      Decision.read owner.writer pin owner.pool owner.limits row.call .managedWarm u = .ok view v ∧
      view.entry = .pending (some row.assignment) ∧ view.winner = some ⟨row, true⟩ ∧
      view.receipt = some (.recorded (.granted row.assignment)) ∧ view.charged = some true ∧
      (owner.transport.send owner.scope handle command).toIO v = .ok (.ok reply) b := by
  obtain ⟨⟨x, checked, challenge⟩, run⟩ := connected ok
  change BaseIO.toEIO (client.send h command) a = _ at sent
  unfold BaseIO.toEIO at sent
  rw [run] at sent
  cases again : owner.check pin row h a with
  | error => rw [again] at sent; cases sent
  | ok result v =>
    cases result
    obtain ⟨same, exactHandle, u, view, verified, read, pending, winner, receipt, charged⟩ :=
      Owner.checked_winner again
    have equal := exactHandle.trans (Owner.checked_winner checked).2.1.symm
    refine ⟨⟨x, checked, challenge⟩, equal, same, exactHandle, u, v, view,
      verified, read, pending, winner, receipt, charged, ?_⟩
    rw [again, equal] at sent
    exact sent

/-- If route verification now fails for the challenged dispatch, the
command ends at that verification, before the winner read or transport. -/
public theorem Owner.command_refused {cause : IO.Error}
    (ok : owner.connect pin row handle s = .ok client t)
    (failed : owner.verify row a = .error cause b) :
    client.send handle command a = ⟨.error (.unobserved cause), b⟩ := by
  obtain ⟨⟨_, checked, _⟩, run⟩ := connected ok
  obtain ⟨same, exactHandle, _⟩ := Owner.checked_winner checked
  have stop : owner.check pin row handle a = .error cause b := by
    unfold Owner.check
    simp only [same, exactHandle, and_self, ↓reduceIte]
    erw [EST.bind_apply, failed]
  rw [run, stop]

private inductive Visit where
  | superseded
  | active
  | evidenced

private def visit (owner : Owner) (pin : LedgerLineage) (row : HeldPage.Row) : IO Visit := do
  let view ← owner.decision pin row
  unless view.receipt = some (.recorded (.granted row.assignment)) do
    throw (IO.userError "missing managed warm assignment")
  -- Defer superseded holds. Unused assignments still need separate retirement.
  if view.winner.any (·.row.assignment > row.assignment) then return .superseded
  let (_, work) ← IO.ofExcept (LaunchDescriptor.NamedCapacity.interpret row.call.request.descriptor)
  unless owner.supports work do throw (IO.userError "unsupported managed warm work")
  let .granted grant ← WorkerDispatch.recover owner.store row.call
    | throw (IO.userError "missing original warm grant receipt")
  let handle := grant.handle
  unless handle.dispatch.assignment == row.assignment do throw (IO.userError "changed warm assignment")
  let completed := fun bytes => do
    unless owner.accept handle bytes do throw (IO.userError "invalid named warm completion receipt")
    pure Visit.evidenced
  if let .terminal (.succeeded bytes) ← owner.store.read handle.key then return ← completed bytes
  let client ← owner.connect pin row handle
  let .ok (.observed (some snapshot) start _) ← client.advance grant (fun result =>
      pure (result.derivationPath == work.derivationPath && result.outputName == work.outputName &&
        work.outputPath.all (· == result.outputPath)))
    | throw (IO.userError "unconfirmed managed warm worker command")
  match ← owner.store.read handle.key with
  | .terminal (.succeeded bytes) => completed bytes
  | .pending =>
    owner.current pin row
    unless snapshot.phase == .active && snapshot.localReply.isNone && start != some .unavailable do
      throw (IO.userError "no confirmed managed warm progress")
    return .active
  | _ => throw (IO.userError "unexpected managed warm decision")

/-- Visit one bounded realization inventory. Return the number of observed
active and evidenced completions respectively. No admission or cursor writes.
The deployment must bound the entire realization inventory by the configured
limit. Other claimants remain with their own consumers. -/
public def runOnce (owner : Owner) (limit : Nat) : IO (Nat × Nat) := do
  unless 0 < limit && limit < 1024 do
    throw (IO.userError "expected a managed warm batch in 1 through 1023")
  let some pin := owner.store.lineage | throw (IO.userError "missing warm pool history")
  pin.verify
  let (rows, _) ← HeldPage.read owner.writer pin owner.pool owner.limits
    DurableQueue.firstRealization DurableQueue.lastRealization none (limit + 1) .managedWarm
  unless rows.length ≤ limit do throw (IO.userError "managed warm inventory exceeds visit bound")
  let mut active := 0
  let mut completed := 0
  for row in rows do
    if row.call.request.claimant != owner.claimant then continue
    match ← visit owner pin row with
    | .superseded => continue
    | .evidenced => completed := completed + 1
    | .active => active := active + 1
  return (active, completed)

open DurableQueue

/-- The managed visitor owns one claimant over the selected request interval. -/
public def role (claimant : UInt64) : HeldRound.Role :=
  .realization firstRealization lastRealization #[claimant]

/-- A durable alternative to the bounded whole-inventory visit. The page
decoder checked the charge vector before projecting each grant. Recreate
that vector in canonical order for the independent winner comparison.
The cursor records consideration even when a worker was unavailable. -/
public def runPage (owner : Owner) (batch : Nat) : IO Unit := do
  let some pin := owner.store.lineage | throw (IO.userError "missing warm pool history")
  let s : HeldRound.Postgres.Cursor.Scope :=
    ⟨role owner.claimant, pin, owner.pool, owner.limits, .managedWarm⟩
  let window := HeldPage.window pin owner.pool owner.limits firstRealization lastRealization .managedWarm
  let page ← HeldRound.Postgres.Cursor.openSource owner.writer s batch
  HeldRound.run page (fun grant => do
    if grant.call.request.claimant != owner.claimant then return
    let charges ← IO.ofExcept (chargeVector window.limits grant.call.request.descriptor)
    discard <| visit owner pin ⟨grant.call, grant.assignment, charges⟩) pin.verify true

end Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedWarm
