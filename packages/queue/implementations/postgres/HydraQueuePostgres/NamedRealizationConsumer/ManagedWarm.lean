module

public import HydraCompletionApi.ReservedEvidence
public import HydraWorker.LaunchDescriptor.NamedCapacity
public import HydraCompletionPostgres.ResourceReserved.Decision
public import HydraWorker.WorkerDispatch
public import HydraWorker.WorkerDispatch.Observation
public import HydraWorker.ExecutionAuthority.Observation
public import HydraWorker.Protocol.WorkerControl.Exchange
public import HydraQueuePostgres.HeldRound.Cursor
import all HydraCompletionPostgres.ResourceReserved
import HydraFoundation.EST
import HydraQueue.DurableQueue.RequestRange
import all HydraWorker.WorkerDispatch.Observation
import all HydraWorker.WorkerDispatch
import all HydraWorker.Protocol.WorkerControl.Exchange
import all Init.Control.Except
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

open Hydra.Protocol.WorkerControl
open ExecutionAuthority (Worker)

variable {grant : WorkerDispatch.Grant} {c : Token}

/-- With a pending reply, a route failure at Start returns the verifier's
own failure and final world, independently of the evidence policy. -/
public theorem Owner.start_refused {cause : IO.Error}
    (ok : owner.connect pin row grant.handle s = .ok client t)
    (bound : WorkerDispatch.Sent client grant.handle .bind (.binding .bound) t a)
    (seen : WorkerDispatch.Sent client grant.handle .observe
      (.observation (some ⟨.pending, none⟩)) a b)
    (failed : owner.verify row b = .error cause c) (accept : Control.Evidence → IO Bool) :
    client.advance grant accept t = .ok (.error (.command .start (.unobserved cause))) c := by
  have stop := Owner.command_refused (command := .start) ok failed
  unfold WorkerDispatch.Client.advance
  rw [WorkerDispatch.continue_ok (WorkerDispatch.bind_of_sent bound)]
  simp only [↓reduceIte]
  rw [WorkerDispatch.continue_ok (WorkerDispatch.observe_of_sent seen rfl)]
  simp only [Option.any_some, beq_self_eq_true, ↓reduceIte]
  change EST.bind (WorkerDispatch.Client.call client grant .start).run (ExceptT.bindCont _) b = _
  have refused : (WorkerDispatch.Client.call client grant .start).run b =
      .ok (.error (.command .start (.unobserved cause))) c := by
    change EST.bind (client.send grant.handle .start).toIO
      (fun x => pure (x.mapError (WorkerDispatch.Error.command .start))) b = _
    unfold EST.bind
    have e : (client.send grant.handle .start).toIO b =
        .ok (.error (.unobserved cause)) c := by
      exact congrArg (fun r : ST.Out IO.RealWorld (Except Control.Failure Control.Reply) =>
        EST.Out.ok (ε := IO.Error) r.val r.state) stop
    rw [e]
    rfl
  unfold EST.bind
  rw [refused]
  rfl

/-- Label each round by its own origin. -/
public def PendingExchange (verified : Scoped.Origin → Prop) (first second : Scoped.Origin) : Prop :=
  ∃ finish, (Exchange.network verified).MTr
    (Exchange.initial first first .pending [.bind, .observe])
    (Exchange.labels first .pending [(.bind, .pending)] ++
      Exchange.labels second .pending [(.observe, .pending)]) finish ∧
    Exchange.completed first .pending finish

/-- The last controller reply must still name the first origin. -/
public theorem pending_exchange_iff (verified : Scoped.Origin → Prop) (first second : Scoped.Origin) :
    PendingExchange verified first second ↔ first = second := by
  constructor
  · rintro ⟨finish, run, done⟩
    obtain ⟨front, before, cmd, after, eq, _⟩ := Exchange.last_observation run done.1
    have last := congrArg List.getLast? eq
    simp [Exchange.labels] at last
    exact last.1.symm
  · rintro rfl
    obtain ⟨events, finish, run, done, log, cmds, rfl, _, chain⟩ :=
      Exchange.realizes (verified := verified) (o := first)
        (.cons (.rebound .pending (by decide)) (.cons (.observed .pending) (.nil .pending)))
    rcases log with _ | ⟨⟨x,p⟩, _ | ⟨⟨y,q⟩, _ | _⟩⟩ <;> simp at cmds
    obtain ⟨rfl, rfl⟩ := cmds
    obtain ⟨step, tail⟩ := List.isChain_cons_cons.mp chain
    obtain ⟨next, _⟩ := List.isChain_cons_cons.mp tail
    cases step
    cases next
    exact ⟨finish, run, done⟩

/-- Pair the two actual checked transports with independently witnessed
worker calls. Bind must be a rebind at pending. Attribution of these
calls and protection of their order are deployment premises. -/
public theorem Owner.pending_rebind {Output Decision : Type}
    {first second : Worker UInt64 UInt64 String Output Decision}
    {x y : String} {prior priorEnd i j k l : Token}
    (ok : owner.connect pin row grant.handle s = .ok client t)
    (bound : WorkerDispatch.Sent client grant.handle .bind (.binding .bound) t a)
    (seen : WorkerDispatch.Sent client grant.handle .observe
      (.observation (some ⟨.pending, none⟩)) a b)
    (binding : ∀ v, (owner.transport.send owner.scope grant.handle .bind).toIO v =
        .ok (.ok (.binding .bound)) a →
      first.ledgerIdentity = some x ∧ first.bind grant.handle i = .ok .bound j ∧
      ∃ value, first.observe grant.handle prior = .ok (some value) priorEnd ∧ value.phase = .pending)
    (observing : ∀ v, (owner.transport.send owner.scope grant.handle .observe).toIO v =
        .ok (.ok (.observation (some ⟨.pending, none⟩))) b →
      second.ledgerIdentity = some y ∧
      ∃ value, second.observe grant.handle k = .ok (some value) l ∧ value.phase = .pending)
    (verified : Scoped.Origin → Prop) :
    first.bind grant.handle i = .ok .bound j ∧
    (∃ rows, first.CacheRead prior rows ∧ (grant.handle, .pending) ∈ rows) ∧
    (∃ rows, second.CacheRead k rows ∧ (grant.handle, .pending) ∈ rows) ∧
    (PendingExchange verified (x, grant.handle) (y, grant.handle) ↔
      first.ledgerIdentity = second.ledgerIdentity) := by
  obtain ⟨_, _, _, _, _, v, _, _, _, _, _, _, _, sent⟩ := Owner.command_checked ok bound
  obtain ⟨_, _, _, _, _, w, _, _, _, _, _, _, _, replied⟩ := Owner.command_checked ok seen
  obtain ⟨left, rebound, _, earlier, pending⟩ := binding v sent
  obtain ⟨right, value, read, phase⟩ := observing w replied
  obtain ⟨old, cached, held⟩ := Worker.observe_cache earlier
  rw [pending] at held
  obtain ⟨rows, cache, entry⟩ := Worker.observe_cache read
  rw [phase] at entry
  refine ⟨rebound, ⟨old, cached, held⟩, ⟨rows, cache, entry⟩, ?_⟩
  simp [pending_exchange_iff, left, right]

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

/-- A whole-inventory visit needs one extra held row to detect overflow.
A cursor page can use the full query limit. -/
public def validateInventoryBatch (limit : Nat) : IO Unit := do
  unless 0 < limit && limit + 1 ≤ 1024 do
    throw (IO.userError "expected a managed warm batch in 1 through 1023")

/-- Visit one bounded realization inventory. Return the number of observed
active and evidenced completions respectively. No admission or cursor writes.
The deployment must bound the entire realization inventory by the configured
limit. Other claimants remain with their own consumers. -/
public def runOnce (owner : Owner) (limit : Nat) : IO (Nat × Nat) := do
  validateInventoryBatch limit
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
