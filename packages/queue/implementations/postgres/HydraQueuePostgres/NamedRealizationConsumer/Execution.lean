module

public import HydraQueuePostgres.NamedRealizationConsumer
import all HydraQueuePostgres.NamedRealizationConsumer
import all HydraCompletionPostgres.Evidence.Activation
import all HydraQueue.NamedRealizationConsumer
import HydraFoundation.EST
import all HydraWorker.WorkerDispatch
import all HydraWorker.WorkerDispatch.Observation
import all Init.Control.Except
import all Init.System.IO
import all Init.System.ST

/-! Drive an already bound first grant through the installed managed
worker. Preserve both charges through uncertain effects. Only the worker
releases the managed slot. The named ledger records success separately. -/

namespace Hydra.Controller.NamedRealizationConsumer.Postgres.Execution

open Hydra.Completion Hydra.Agent DurableQueue ResourceReservedPostgres
open Hydra.Completion.Postgres.Evidence (ManagedPool Input)

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

/-- One fixed registration, ordinary issuer and independently activated slot. -/
public structure Job where
  /-- Protected registration reader. -/
  source : Hydra.Sql.Postgres.Transaction
  /-- Named ledger transaction port. -/
  writer : Hydra.Sql.Postgres.Transaction
  /-- Original queue policy and pins. -/
  config : PostgresAdmission.Identity.Config
  /-- Designated worker activation. -/
  target : Target
  /-- Destination slot and launch authority. -/
  pool : ManagedPool
  /-- Original named proposal. -/
  call : Call
  /-- Retained registration and placement. -/
  item : PostgresAdmission.Expected

/-- The executor's provisioned environment checks the derivation before
Start and decodes historical success for the exact destination dispatch. -/
public structure Policy where
  /-- Inspect this exact launch before requesting execution. -/
  prepare : Control.DispatchHandle → IO Unit
  /-- Decode historical bytes for the supplied handle. -/
  accepts : Control.DispatchHandle → ByteArray → Bool

private def Job.scope (j : Job) := PostgresAdmission.Identity.scope j.source j.writer j.config

/-- Open only the destination call pinned to the source enrollment. -/
public def Job.openInput (j : Job) (dst : Call) :=
  (j.target.activation j.scope).reopen j.pool dst (input j.scope j.call j.item)

/-- One exact first slot, including after resolution and release. -/
public def recover (j : Job) (dst : Call) (i : Input dst) : IO WorkerDispatch.Grant := do
  unless (project j.target j.call).toOption = some dst do throw (IO.userError "wrong slot input")
  let .granted grant ← WorkerDispatch.recover i.store dst
    | throw (IO.userError "missing managed receipt")
  unless grant.handle.dispatch.assignment = 0 do throw (IO.userError "replacement assignment")
  return grant

/-- Confirm the original source at a pending or successful cut. Even
historical recovery requires the original selection and managed route. -/
public def original (j : Job) : IO Decision.View := do
  enrollment j.source j.writer j.config j.target j.call j.item
  let v ← decision j.source j.writer j.config j.target j.call
  unless v.receipt = some (.recorded (.granted 0)) ∧
      ((v.entry = .pending (some 0) ∧ v.charged = some true) ∨
        (v.entry = .terminal 0 .succeeded ∧ v.charged.isSome)) do
    throw (IO.userError "unexpected original grant or decision")
  return v

/-- A durable terminal success still needs positive drain evidence for
the same managed occurrence, and confirmation of actual slot release. -/
public def drained (j : Job) (h : Control.DispatchHandle) : IO Recovery.Quiescence := do
  let journal := j.pool.journal
  let .retiredClaimed ← journal.read h.key h.dispatch
    | throw (IO.userError "missing managed retirement")
  let some managed := journal.managed | throw (IO.userError "missing managed journal")
  let some claim ← managed.read h.key h.dispatch | throw (IO.userError "missing managed occurrence")
  let some quiet := claim.quiescence | throw (IO.userError "unconfirmed execution drain")
  return ⟨claim.identity, quiet⟩

/-- Recover a checked success for the actual historical grant. No
dispatch observation or local worker cache value can substitute for it. -/
private def completed (policy : Policy) {dst : Call} (i : Input dst)
    (h : Control.DispatchHandle) : IO ByteArray := do
  let .terminal 0 .succeeded ← i.authority | throw (IO.userError "missing managed success")
  let .terminal (.succeeded bytes) ← i.read | throw (IO.userError "missing managed receipt bytes")
  unless policy.accepts h bytes do throw (IO.userError "wrong managed result")
  return bytes

/-- A success observed after worker settlement. -/
public structure Closed where
  /-- Original managed slot. -/
  handle : Control.DispatchHandle
  /-- Accepted success reference. -/
  receipt : ByteArray
  /-- Retained occurrence and its positive drain evidence. -/
  quiet : Recovery.Quiescence

/-- Reopen the exact protected input. This path works after the active
dispatch and slot have disappeared. -/
public def closed (j : Job) (policy : Policy) : IO Closed := do
  let dst ← IO.ofExcept (project j.target j.call)
  let i ← j.openInput dst
  let grant ← recover j dst i
  let receipt ← completed policy i grant.handle
  let quiet ← drained j grant.handle
  if ← i.held 0 then throw (IO.userError "worker slot remains charged")
  return ⟨grant.handle, receipt, quiet⟩

private def Job.store (j : Job) : IO ResourceReservation.Store :=
  ResourceReservedPostgres.reopen (guarded j.writer j.scope j.target) j.config.pool j.config.limits
    j.config.pin.identity

/-- Transfer only the historical outcome to the named ledger. Retain
the result bytes in the managed authority. Retry across either lost
reply by reading back both authorities before changing any hold. -/
public def settle (j : Job) (policy : Policy) : IO Closed := do
  let result ← closed j policy
  let _ ← original j
  let store ← j.store
  let answer ← store.authority.resolve j.call.key j.target.claimant 0 .succeeded
  unless answer = .committed ∨ answer = .alreadyCommitted do
    throw (IO.userError "source success refused")
  let before ← original j
  unless before.entry = .terminal 0 .succeeded do throw (IO.userError "source success not retained")
  let _ ← store.authority.release j.call.key 0
  let after ← original j
  unless after.entry = .terminal 0 .succeeded ∧ after.charged = some false do
    throw (IO.userError "source remains unsettled")
  return result

private def active (j : Job) (grant : WorkerDispatch.Grant) :=
  recheck j.source j.writer j.config j.target j.pool j.call j.item grant

private def worker (j : Job) (grant : WorkerDispatch.Grant)
    (transport : WorkerDispatch.ScopedTransport) : WorkerDispatch.Client where
  send h command := do
    match command with
    | .start | .complete _ =>
      if let .error e ← (active j grant).toBaseIO then return .error (.unobserved e)
    | _ => pure ()
    transport.send j.target.token h command

private def commandName : Control.Command → String
  | .bind => "Bind"
  | .start => "Start"
  | .observe => "Observe"
  | .revoke => "Revoke"
  | .confirmQuiescence => "ConfirmQuiescence"
  | .complete _ => "Complete"
  | .settle => "Settle"

private def unavailable : WorkerDispatch.Error → String
  | .command c (.unobserved e) => s!"managed {commandName c} unobserved ({e})"
  | .command c .launchRejected => s!"managed {commandName c} refused launch"
  | .command c .scopeRejected => s!"managed {commandName c} refused scope"
  | .command c (.invalidRequest _) => s!"managed {commandName c} invalid request"
  | .unexpectedReply c _ => s!"managed {commandName c} unexpected reply"
  | .evidencePolicy e => s!"managed evidence check failed ({e})"

private def advance (j : Job) (policy : Policy) (client : WorkerDispatch.Client)
    (grant : WorkerDispatch.Grant) : IO Unit := do
  let (_, work) ← IO.ofExcept (LaunchDescriptor.NamedCapacity.interpret j.call.request.descriptor)
  active j grant
  policy.prepare grant.handle
  active j grant
  match ← client.advance grant (fun evidence => do
    unless agrees work evidence do return false
    active j grant
    return true) with
  | .ok (.observed _ (some .unavailable) _) => throw (IO.userError "managed Start refused")
  | .ok (.observed none _ _) => throw (IO.userError "missing managed Observe snapshot")
  | .ok (.observed (some snapshot) _ completion) =>
    match snapshot.localReply, completion with
    | some (.error ()), _ => throw (IO.userError "worker reported local failure without a success decision")
    | some (.ok _), some (.decided .committed)
    | some (.ok _), some (.decided .alreadyCommitted) =>
      IO.eprintln s!"managed request {j.call.key.request} pending settlement"
    | none, none =>
      IO.eprintln s!"managed request {j.call.key.request} awaiting result ({repr snapshot.phase})"
    | _, _ => throw (IO.userError "unconfirmed managed completion")
  | .ok (.unbound binding) => throw (IO.userError s!"managed Bind failed ({repr binding})")
  | .error e => throw (IO.userError (unavailable e))

/-- Interpret the worker reply against the exact hold read *after* Retire.
A missing hold permits the independent checks in `closed` even when worker
recovery released it concurrently. A positive wait is distinct from a lost
reply or refusal. -/
public def retirement (held : Bool) (reply : Except WorkerDispatch.Error WorkerDispatch.Retirement) :
    Except String Bool :=
  if !held then .ok true else
  match reply with
  | .ok (.unconfirmed (some .held)) | .ok (.unconfirmed (some .pending))
  | .ok (.unconfirmed (some .active)) | .ok (.unconfirmed (some .stopping))
  | .ok (.settlement .busy) => .ok false
  | .ok (.unconfirmed (some .quiescent)) | .ok (.unconfirmed (some .settled)) =>
    .error "missing worker settlement reply"
  | .ok (.unconfirmed none) | .ok (.settlement .unknown) =>
    .error "worker retirement unconfirmed"
  | .ok (.settlement (.settled _)) => .error "worker reported settlement with a retained slot"
  | .ok (.unbound _) => .error "worker refused retirement binding"
  | .error e => .error (unavailable e)

/-- No command result by itself is sufficient to begin checking closure. -/
public theorem retirement_ready {held reply} :
    retirement held reply = .ok true ↔ held = false := by
  cases held
  · exact iff_of_true rfl rfl
  · simp only [retirement, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split <;> simp

/-- Waiting for a held slot requires an observed phase or a busy reply. -/
public theorem retirement_wait {held reply} (wait : retirement held reply = .ok false) :
    held = true ∧ ((∃ phase, reply = .ok (.unconfirmed (some phase)) ∧
      phase ≠ .quiescent ∧ phase ≠ .settled) ∨
      reply = .ok (.settlement .busy)) := by
  unfold retirement at wait
  split at wait
  · cases wait
  · refine ⟨by simpa using ‹¬(!held) = true›, ?_⟩
    split at wait <;> first | contradiction | exact .inl ⟨_, rfl, by decide, by decide⟩ | exact .inr rfl

/-- Recheck the pinned slot independently of any success, refusal or lost reply. -/
public def afterRetire {dst : Call} (i : Input dst)
    (reply : Except WorkerDispatch.Error WorkerDispatch.Retirement) : IO Bool := do
  IO.ofExcept (retirement (← i.held 0) reply)

/-- Even a positive worker reply cannot override a retained charge. -/
public theorem afterRetire_ready {dst : Call} {i : Input dst} {reply a b}
    (ok : afterRetire i reply a = .ok true b) : i.held 0 a = .ok false b := by
  unfold afterRetire at ok
  obtain ⟨held, _, seen, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨ready, rfl⟩ := PostgresCursor.ofExcept_ok.mp ok
  rwa [retirement_ready.mp ready] at seen

/-- Drive only the worker. A positive answer permits checking for
settlement independently of a concurrent worker-side reconciliation. -/
public def drive (j : Job) (policy : Policy) (transport : WorkerDispatch.ScopedTransport) :
    IO Bool := do
  let dst ← IO.ofExcept (project j.target j.call)
  let i ← j.openInput dst
  let grant ← recover j dst i
  let client := worker j grant transport
  match ← i.authority with
  | .pending (some 0) =>
    advance j policy client grant
    return false
  | .terminal 0 .succeeded =>
    if ← i.held 0 then
      discard <| completed policy i grant.handle
      check j.source j.writer j.config j.target j.call j.item
      let released ← afterRetire i (← client.retire grant)
      unless released do IO.eprintln s!"worker retirement pending for request {dst.key.request}"
      return released
    return true
  | .terminal 0 .failed => throw (IO.userError "managed child failed, source recovery required")
  | .terminal 0 .cancelled => throw (IO.userError "managed child cancelled, source recovery required")
  | _ => throw (IO.userError "managed grant unavailable")


/-- One bounded visit. A missing reply or pending visit never justifies
settlement. A historical success must pass the same checks on replay.
The deployment keeps routes fixed through each authenticated operation. -/
public def visit (j : Job) (policy : Policy) (transport : WorkerDispatch.ScopedTransport) :
    IO (Option Closed) := do
  if ← drive j policy transport then some <$> settle j policy else return none

variable {a b : ST.Internal.Void IO.RealWorld} {j : Job} {policy : Policy} {result : Closed}

/-- Recovery yields an exact winning comparison at assignment zero. -/
public theorem recovered {dst : Call} {i : Input dst} {grant}
    (ok : recover j dst i a = .ok grant b) :
    i.receipt a = .ok (some (.recorded (.granted 0))) b ∧
      grant.handle = ⟨dst.key, ⟨dst.operation, dst.request.claimant, 0, dst.request.descriptor⟩⟩ := by
  unfold recover at ok
  split at ok
  case isFalse => contradiction
  obtain ⟨_, _, saved, ok⟩ := EST.bind_ok.mp ok
  split at ok
  case h_2 => contradiction
  split at ok
  case isFalse => contradiction
  rename_i original
  cases ok
  obtain ⟨n, receipt, handle⟩ := (WorkerDispatch.recover_iff i.store dst grant).mp saved
  rw [handle] at original
  change n = 0 at original
  subst n
  exact ⟨receipt, handle⟩

/-- The managed authority identifies the occurrence and the positive
drain observation for this retired claim. -/
public theorem quiet {h evidence}
    (ok : drained j h a = .ok evidence b) :
    ∃ u managed claim,
      j.pool.journal.read h.key h.dispatch a = .ok .retiredClaimed u ∧
      j.pool.journal.managed = some managed ∧
      managed.read h.key h.dispatch u = .ok (some claim) b ∧
      claim.identity = evidence.identity ∧ claim.quiescence = some evidence.evidence := by
  unfold drained at ok
  obtain ⟨_, _, retired, ok⟩ := EST.bind_ok.mp ok
  split at ok
  case h_2 => contradiction
  cases configured : j.pool.journal.managed with
  | none => rw [configured] at ok; contradiction
  | some m =>
    rw [configured] at ok
    obtain ⟨_, _, seen, ok⟩ := EST.bind_ok.mp ok
    split at ok
    case h_2 => contradiction
    rename_i claim
    cases yes : claim.quiescence with
    | none => rw [yes] at ok; contradiction
    | some quiet =>
      rw [yes] at ok
      cases ok
      exact ⟨_, _, _, retired, rfl, seen, rfl, yes⟩

private theorem accepted {dst : Call} {i : Input dst} {h bytes}
    (ok : completed policy i h a = .ok bytes b) :
    ∃ u, i.authority a = .ok (.terminal 0 .succeeded) u ∧
      i.read u = .ok (.terminal (.succeeded bytes)) b ∧ policy.accepts h bytes := by
  unfold completed at ok
  obtain ⟨_, _, win, ok⟩ := EST.bind_ok.mp ok
  split at ok
  case h_2 => contradiction
  obtain ⟨_, _, seen, ok⟩ := EST.bind_ok.mp ok
  split at ok
  case h_2 => contradiction
  split at ok
  case isFalse => contradiction
  cases ok
  exact ⟨_, win, seen, by assumption⟩

/-- One chain of destination observations suffices even after a crash
has destroyed all local worker state. The actual receipt validator and
the managed provider's quiescence evidence remain explicit. -/
public theorem closure (ok : closed j policy a = .ok result b) :
    ∃ dst, ∃ i : Input dst, ∃ u grant v w x y,
      project j.target j.call = .ok dst ∧ j.openInput dst a = .ok i u ∧
      recover j dst i u = .ok grant v ∧ result.handle = grant.handle ∧
      i.authority v = .ok (.terminal 0 .succeeded) w ∧
      i.read w = .ok (.terminal (.succeeded result.receipt)) x ∧
      policy.accepts result.handle result.receipt ∧
      drained j result.handle x = .ok result.quiet y ∧ i.held 0 y = .ok false b := by
  unfold closed at ok
  obtain ⟨dst, _, mapped, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨projected, rfl⟩ := PostgresCursor.ofExcept_ok.mp mapped
  obtain ⟨_, _, opened, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨_, _, recovered, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨_, _, success, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨_, decided, seen, accepted⟩ := accepted success
  obtain ⟨_, _, retired, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨held, _, released, ok⟩ := EST.bind_ok.mp ok
  cases held
  · cases ok
    exact ⟨_, _, _, _, _, _, _, _, projected, opened, recovered, rfl,
      decided, seen, accepted, retired, released⟩
  · contradiction

/-- Successful guarded reopening of the original named store. -/
public def Opened (j : Job) (store : ResourceReservation.Store) (a b : ST.Internal.Void IO.RealWorld) : Prop :=
  j.store a = .ok store b

/-- The destination receipt, quiescence and release precede the
original decision. A second terminal read precedes source release,
and the final read confirms both success and absence of the charge. -/
public theorem settled (ok : settle j policy a = .ok result b) :
    ∃ u before v, ∃ store : ResourceReservation.Store, ∃ w answer x terminal y released z after,
      closed j policy a = .ok result u ∧ original j u = .ok before v ∧ Opened j store v w ∧
      store.authority.resolve j.call.key j.target.claimant 0 .succeeded w = .ok answer x ∧
      (answer = .committed ∨ answer = .alreadyCommitted) ∧
      original j x = .ok terminal y ∧ terminal.entry = .terminal 0 .succeeded ∧
      store.authority.release j.call.key 0 y = .ok released z ∧ original j z = .ok after b ∧
      after.entry = .terminal 0 .succeeded ∧ after.charged = some false := by
  unfold settle at ok
  obtain ⟨_, _, done, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨_, _, source, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨_, _, opened, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨_, _, marked, ok⟩ := EST.bind_ok.mp ok
  split at ok
  case isFalse => contradiction
  rename_i reply
  obtain ⟨_, _, seen, ok⟩ := EST.bind_ok.mp ok
  split at ok
  case isFalse => contradiction
  rename_i terminal
  obtain ⟨_, _, released, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨_, _, final, ok⟩ := EST.bind_ok.mp ok
  split at ok
  case isFalse => contradiction
  cases ok
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, done, source, opened, marked, reply,
    seen, terminal, released, final, by assumption⟩


/-- The controller's exact Start exchange at the last local check. -/
public def Started (j : Job) (grant : WorkerDispatch.Grant) (tr : WorkerDispatch.ScopedTransport)
    (reply : Control.Reply) (a b : ST.Internal.Void IO.RealWorld) : Prop :=
  ((worker j grant tr).send grant.handle .start).toIO a = .ok (.ok reply) b

/-- An observed successful Start reply requires a fresh verification on
the command path, after Bind and Observe, before the scoped transport. -/
public theorem started {grant tr reply} (ok : Started j grant tr reply a b) :
    ∃ u, recheck j.source j.writer j.config j.target j.pool j.call j.item grant a = .ok () u ∧
      (tr.send j.target.token grant.handle .start).toIO u = .ok (.ok reply) b := by
  unfold Started worker at ok
  let f : Except IO.Error Unit → BaseIO (Except Control.Failure Control.Reply) := fun x => match x with
    | .error e => pure (.error (.unobserved e))
    | _ => tr.send j.target.token grant.handle .start
  change BaseIO.toIO (ST.bind (active j grant).toBaseIO f) a = _ at ok
  have toIo {α} (x : BaseIO α) (u : ST.Internal.Void IO.RealWorld) :
      x.toIO u = .ok (x u).val (x u).state := rfl
  erw [toIo] at ok
  unfold ST.bind EIO.toBaseIO active at ok
  cases checked : recheck j.source j.writer j.config j.target j.pool j.call j.item grant a with
  | error e u =>
    erw [checked] at ok
    change EST.Out.ok (.error (.unobserved e) : Except Control.Failure Control.Reply) u = _ at ok
    cases ok
  | ok checkedUnit u =>
    cases checkedUnit
    erw [checked] at ok
    exact ⟨u, rfl, ok⟩

local notation "World" => ST.Internal.Void IO.RealWorld

private theorem failedStep {x : ExceptT WorkerDispatch.Error IO α}
    {f : α → ExceptT WorkerDispatch.Error IO β} {why} {s t : World}
    (failed : x.run s = .ok (.error why) t) :
    (x >>= f).run s = .ok (.error why) t := by
  change EST.bind x.run (ExceptT.bindCont f) s = _
  unfold EST.bind
  rw [failed]
  rfl

-- The transport can change its world before losing the reply. Follow its
-- returned token, including when permission may already have been consumed.
private theorem failedBind {client : WorkerDispatch.Client} {grant : WorkerDispatch.Grant}
    {accept : Control.Evidence → IO Bool} {why : Control.Failure} {s t : World}
    (lost : (client.send grant.handle .bind).toIO s = .ok (.error why) t) :
    client.advance grant accept s = .ok (.error (.command .bind why)) t := by
  unfold WorkerDispatch.Client.advance
  apply failedStep
  unfold WorkerDispatch.Client.bind
  apply failedStep
  change EST.bind (client.send grant.handle .bind).toIO
    (fun r => pure (r.mapError (WorkerDispatch.Error.command .bind))) s = _
  unfold EST.bind
  rw [lost]
  rfl

/-- Reconstruct the exact first Bind from a pending destination after a
controller restart. Preparation separates two authorization checks. If
the scoped transport fails at Bind, this visit ends at its returned state.
This says nothing about the effect at the receiver or a later page advance. -/
public theorem pending_bind {dst : Call} {i : Input dst} {grant : WorkerDispatch.Grant}
    {u v w x y z : World} (tr : WorkerDispatch.ScopedTransport)
    (choice : project j.target j.call = .ok dst)
    (opened : j.openInput dst a = .ok i u)
    (saved : recover j dst i u = .ok grant v)
    (pending : i.authority v = .ok (.pending (some 0)) w)
    (before : recheck j.source j.writer j.config j.target j.pool j.call j.item grant w = .ok () x)
    (prepared : policy.prepare grant.handle x = .ok () y)
    (after : recheck j.source j.writer j.config j.target j.pool j.call j.item grant y = .ok () z) :
    i.receipt u = .ok (some (.recorded (.granted 0))) v ∧
    ∃ inner work, LaunchDescriptor.NamedCapacity.interpret j.call.request.descriptor = .ok (inner, work) ∧
      grant.handle = ⟨j.call.key, ⟨j.call.operation, 0, 0, inner⟩⟩ ∧
      ∀ why t, (tr.send j.target.token grant.handle .bind).toIO z = .ok (.error why) t →
        ∃ cause, visit j policy tr a = .error cause t := by
  obtain ⟨receipt, handle⟩ := recovered saved
  obtain ⟨_, _, _, _, inner, work, parsed, same, _⟩ := projected choice
  refine ⟨receipt, inner, work, parsed, ?_, ?_⟩
  · rw [handle, same]
  intro why t lost
  have sent : ((worker j grant tr).send grant.handle .bind).toIO z = .ok (.error why) t := lost
  have stopped : advance j policy (worker j grant tr) grant w =
      .error (IO.userError (unavailable (.command .bind why))) t := by
    unfold advance
    rw [parsed]
    apply EST.bind_error.mpr
    refine .inr ⟨(inner, work), w, rfl, ?_⟩
    apply EST.bind_error.mpr
    refine .inr ⟨(), x, before, ?_⟩
    apply EST.bind_error.mpr
    refine .inr ⟨(), y, prepared, ?_⟩
    apply EST.bind_error.mpr
    refine .inr ⟨(), z, after, ?_⟩
    apply EST.bind_error.mpr
    exact .inr ⟨_, t, failedBind sent, rfl⟩
  refine ⟨IO.userError (unavailable (.command .bind why)), ?_⟩
  unfold visit
  apply EST.bind_error.mpr
  refine .inl ?_
  unfold drive
  rw [choice]
  apply EST.bind_error.mpr
  refine .inr ⟨dst, a, rfl, ?_⟩
  apply EST.bind_error.mpr
  refine .inr ⟨i, u, opened, ?_⟩
  apply EST.bind_error.mpr
  refine .inr ⟨grant, v, saved, ?_⟩
  apply EST.bind_error.mpr
  refine .inr ⟨_, w, pending, ?_⟩
  apply EST.bind_error.mpr
  exact .inl stopped

private theorem guardedStart {answer} {grant : WorkerDispatch.Grant} {tr : WorkerDispatch.ScopedTransport}
    {s t u : World}
    (guard : recheck j.source j.writer j.config j.target j.pool j.call j.item grant s = .ok () t)
    (sent : (tr.send j.target.token grant.handle .start).toIO t = .ok answer u) :
    ((worker j grant tr).send grant.handle .start).toIO s = .ok answer u := by
  unfold worker
  let f : Except IO.Error Unit → BaseIO (Except Control.Failure Control.Reply) := fun x => match x with
    | .error e => pure (.error (.unobserved e))
    | _ => tr.send j.target.token grant.handle .start
  change BaseIO.toIO (ST.bind (active j grant).toBaseIO f) s = _
  have toIo {α} (x : BaseIO α) (v : World) : x.toIO v = .ok (x v).val (x v).state := rfl
  erw [toIo] at sent ⊢
  unfold ST.bind EIO.toBaseIO active
  erw [guard]
  exact sent

/-- One successful bounded pending visit. The transport answers on this
activation and handle, including the final check just before Start. An
active worker with no result leaves settlement to another visit. -/
public theorem pending_started {dst : Call} {i : Input dst} {grant : WorkerDispatch.Grant}
    {u v w x y z bound seen checked issued reported : World} (tr : WorkerDispatch.ScopedTransport)
    (choice : project j.target j.call = .ok dst)
    (opened : j.openInput dst a = .ok i u)
    (saved : recover j dst i u = .ok grant v)
    (pending : i.authority v = .ok (.pending (some 0)) w)
    (before : recheck j.source j.writer j.config j.target j.pool j.call j.item grant w = .ok () x)
    (prepared : policy.prepare grant.handle x = .ok () y)
    (after : recheck j.source j.writer j.config j.target j.pool j.call j.item grant y = .ok () z)
    (binding : (tr.send j.target.token grant.handle .bind).toIO z = .ok (.ok (.binding .bound)) bound)
    (read : (tr.send j.target.token grant.handle .observe).toIO bound =
      .ok (.ok (.observation (some ⟨.pending, none⟩))) seen)
    (guard : recheck j.source j.writer j.config j.target j.pool j.call j.item grant seen = .ok () checked)
    (sent : (tr.send j.target.token grant.handle .start).toIO checked = .ok (.ok (.start .started)) issued)
    (running : (tr.send j.target.token grant.handle .observe).toIO issued =
      .ok (.ok (.observation (some ⟨.active, none⟩))) reported)
    (logged : IO.eprintln s!"managed request {j.call.key.request} awaiting result ({repr Hydra.WorkerExecution.Phase.active})"
      reported = .ok () b) :
    i.receipt u = .ok (some (.recorded (.granted 0))) v ∧
    (∃ inner work, LaunchDescriptor.NamedCapacity.interpret j.call.request.descriptor = .ok (inner, work) ∧
      grant.handle = ⟨j.call.key, ⟨j.call.operation, 0, 0, inner⟩⟩) ∧
    Started j grant tr (.start .started) seen issued ∧
    visit j policy tr a = .ok none b := by
  have start : Started j grant tr (.start .started) seen issued := guardedStart guard sent
  obtain ⟨_, _, _, _, inner, work, parsed, same, _⟩ := projected choice
  refine ⟨(recovered saved).1, ⟨inner, work, parsed, ?_⟩, start, ?_⟩
  · rw [(recovered saved).2, same]
  have step (accept : Control.Evidence → IO Bool) :
      (worker j grant tr).advance grant accept z =
        .ok (.ok (.observed (some ⟨.active, none⟩) (some .started) none)) reported := by
    apply WorkerDispatch.advance_observed_iff.mpr
    exact ⟨rfl, bound, issued, reported, binding, ⟨⟨.pending, none⟩, seen, rfl, rfl, read, start⟩,
      running, rfl, rfl⟩
  have positive : advance j policy (worker j grant tr) grant w = .ok () b := by
    unfold advance
    rw [parsed]
    apply EST.bind_ok.mpr
    refine ⟨(inner, work), w, rfl, ?_⟩
    apply EST.bind_ok.mpr
    refine ⟨(), x, before, ?_⟩
    apply EST.bind_ok.mpr
    refine ⟨(), y, prepared, ?_⟩
    apply EST.bind_ok.mpr
    refine ⟨(), z, after, ?_⟩
    apply EST.bind_ok.mpr
    exact ⟨_, reported, step _, logged⟩
  unfold visit
  apply EST.bind_ok.mpr
  refine ⟨false, b, ?_, rfl⟩
  unfold drive
  rw [choice]
  apply EST.bind_ok.mpr
  refine ⟨dst, a, rfl, ?_⟩
  apply EST.bind_ok.mpr
  refine ⟨i, u, opened, ?_⟩
  apply EST.bind_ok.mpr
  refine ⟨grant, v, saved, ?_⟩
  apply EST.bind_ok.mpr
  refine ⟨_, w, pending, ?_⟩
  apply EST.bind_ok.mpr
  exact ⟨(), b, positive, rfl⟩

/-- A later successful visit for the same job must settle the recovered
handle. Its own reads witness an accepted receipt, drain of that handle,
slot release and the final uncharged named success. This does not assume
that charge observations alone imply a continuous hold. -/
public theorem recovered_settlement {dst : Call} {i : Input dst} {grant : WorkerDispatch.Grant}
    {u v : World} {tr : WorkerDispatch.ScopedTransport}
    (choice : project j.target j.call = .ok dst)
    (saved : recover j dst i u = .ok grant v)
    (done : visit j policy tr a = .ok (some result) b) :
    result.handle = grant.handle ∧ policy.accepts grant.handle result.receipt ∧
    ∃ issued retired observed finished view,
      settle j policy issued = .ok result b ∧
      drained j grant.handle retired = .ok result.quiet observed ∧
      original j finished = .ok view b ∧ view.entry = .terminal 0 .succeeded ∧
      view.charged = some false := by
  unfold visit at done
  obtain ⟨ready, issued, _, done⟩ := EST.bind_ok.mp done
  cases ready
  · cases done
  have completed : settle j policy issued = .ok result b := by
    change (settle j policy >>= fun r => pure (some r)) issued = .ok (some result) b at done
    obtain ⟨_, _, checked, done⟩ := EST.bind_ok.mp done
    cases done
    exact checked
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, closed, _, _, _, _, _, _, _, final, success, free⟩ :=
    settled completed
  obtain ⟨dst', _, _, _, _, _, _, _, same, _, again, handle, _, _, accepted, drain, _⟩ :=
    closure closed
  rw [choice] at same
  cases same
  have exactHandle := handle.trans ((recovered again).2.trans (recovered saved).2.symm)
  rw [exactHandle] at accepted drain
  exact ⟨exactHandle, accepted, _, _, _, _, _, completed, drain, final, success, free⟩

/-- A visit's own retained input, successful preparation and authorization
checks through a positive Bind. Different visits can use different clients
and world states, including while an earlier command is outstanding. -/
public def Bound (j : Job) (policy : Policy) (tr : WorkerDispatch.ScopedTransport)
    (grant : WorkerDispatch.Grant) (a z b : World) : Prop :=
  ∃ dst, ∃ i : Input dst, ∃ u v w x y,
    project j.target j.call = .ok dst ∧
    j.openInput dst a = .ok i u ∧
    recover j dst i u = .ok grant v ∧
    i.authority v = .ok (.pending (some 0)) w ∧
    recheck j.source j.writer j.config j.target j.pool j.call j.item grant w = .ok () x ∧
    policy.prepare grant.handle x = .ok () y ∧
    recheck j.source j.writer j.config j.target j.pool j.call j.item grant y = .ok () z ∧
    (tr.send j.target.token grant.handle .bind).toIO z = .ok (.ok (.binding .bound)) b

variable {grant : WorkerDispatch.Grant} {tr : WorkerDispatch.ScopedTransport}
  {z bound : World}

private theorem failedStart {client : WorkerDispatch.Client}
    {accept : Control.Evidence → IO Bool} {why : Control.Failure} {seen : World}
    (binding : (client.send grant.handle .bind).toIO z = .ok (.ok (.binding .bound)) bound)
    (read : (client.send grant.handle .observe).toIO bound =
      .ok (.ok (.observation (some ⟨.pending, none⟩))) seen)
    (lost : (client.send grant.handle .start).toIO seen = .ok (.error why) b) :
    client.advance grant accept z = .ok (.error (.command .start why)) b := by
  unfold WorkerDispatch.Client.advance
  rw [WorkerDispatch.continue_ok (WorkerDispatch.bind_of_sent binding)]
  simp only [↓reduceIte]
  rw [WorkerDispatch.continue_ok (WorkerDispatch.observe_of_sent read rfl)]
  simp only [Option.any_some, beq_self_eq_true, ↓reduceIte]
  apply failedStep
  change EST.bind (client.send grant.handle .start).toIO
    (fun r => pure (r.mapError (WorkerDispatch.Error.command .start))) seen = _
  unfold EST.bind
  rw [lost]
  rfl

/-- A successful last recheck followed by a lost response from the
actual scoped transport. The visit ends at the state of that send. -/
public theorem Bound.lost_start {seen checked : World} {cause : IO.Error}
    (prior : Bound j policy tr grant a z bound)
    (read : (tr.send j.target.token grant.handle .observe).toIO bound =
      .ok (.ok (.observation (some ⟨.pending, none⟩))) seen)
    (guard : recheck j.source j.writer j.config j.target j.pool j.call j.item grant seen = .ok () checked)
    (lost : (tr.send j.target.token grant.handle .start).toIO checked =
      .ok (.error (.unobserved cause)) b) :
    ∃ failure, visit j policy tr a = .error failure b := by
  obtain ⟨dst, i, u, v, w, x, y, choice, opened, saved, pending, before, prepared, after, binding⟩ := prior
  obtain ⟨_, _, _, _, inner, work, parsed, _⟩ := projected choice
  have step (accept : Control.Evidence → IO Bool) :
      (worker j grant tr).advance grant accept z =
        .ok (.error (.command .start (.unobserved cause))) b :=
    failedStart binding read (guardedStart guard lost)
  have stopped : advance j policy (worker j grant tr) grant w =
      .error (IO.userError (unavailable (.command .start (.unobserved cause)))) b := by
    unfold advance
    rw [parsed]
    refine EST.bind_error.mpr (.inr ⟨(inner, work), w, rfl, ?_⟩)
    refine EST.bind_error.mpr (.inr ⟨(), x, before, ?_⟩)
    refine EST.bind_error.mpr (.inr ⟨(), y, prepared, ?_⟩)
    refine EST.bind_error.mpr (.inr ⟨(), z, after, ?_⟩)
    exact EST.bind_error.mpr (.inr ⟨_, b, step _, rfl⟩)
  refine ⟨IO.userError (unavailable (.command .start (.unobserved cause))), ?_⟩
  unfold visit
  refine EST.bind_error.mpr (.inl ?_)
  unfold drive
  rw [choice]
  refine EST.bind_error.mpr (.inr ⟨dst, a, rfl, ?_⟩)
  refine EST.bind_error.mpr (.inr ⟨i, u, opened, ?_⟩)
  refine EST.bind_error.mpr (.inr ⟨grant, v, saved, ?_⟩)
  refine EST.bind_error.mpr (.inr ⟨_, w, pending, ?_⟩)
  exact EST.bind_error.mpr (.inl stopped)

/-- The peer has its own observations through Bind. It sees an active
worker with no output on its first Observe, and logs the resulting wait. -/
public def Watching (j : Job) (policy : Policy) (tr : WorkerDispatch.ScopedTransport)
    (grant : WorkerDispatch.Grant) (a b : World) : Prop :=
  ∃ z bound seen, Bound j policy tr grant a z bound ∧
    (tr.send j.target.token grant.handle .observe).toIO bound =
      .ok (.ok (.observation (some ⟨.active, none⟩))) seen ∧
    IO.eprintln s!"managed request {j.call.key.request} awaiting result ({repr Hydra.WorkerExecution.Phase.active})"
      seen = .ok () b

/-- The actual advance between the authorization and the active
observation. No control request for launch or completion is needed. -/
public def ObservedActive (j : Job) (policy : Policy) (tr : WorkerDispatch.ScopedTransport)
    (grant : WorkerDispatch.Grant) (a : World) : Prop :=
  ∃ z bound seen, Bound j policy tr grant a z bound ∧
    (tr.send j.target.token grant.handle .observe).toIO bound =
      .ok (.ok (.observation (some ⟨.active, none⟩))) seen ∧
    ∀ accept, (worker j grant tr).advance grant accept z =
      .ok (.ok (.observed (some ⟨.active, none⟩) none none)) seen

/-- Every such peer recovers the same slot-zero handle as the original
visit. Its control advance stops at Observe without Start or Complete.
The visit returns without settling. No order between peers is required. -/
public theorem Bound.watching {t : World} (prior : Bound j policy tr grant a z bound)
    {peerPolicy peerTransport peerGrant s}
    (peer : Watching j peerPolicy peerTransport peerGrant s t) :
    peerGrant.handle = grant.handle ∧
    ObservedActive j peerPolicy peerTransport peerGrant s ∧
    visit j peerPolicy peerTransport s = .ok none t := by
  obtain ⟨dst, _, _, _, _, _, _, choice, _, saved, _⟩ := prior
  obtain ⟨start, bound', seen, ready, observed, logged⟩ := peer
  have active := ready
  obtain ⟨dst', i, u, v, w, x, y, chosen, opened, retained, pending, before, prepared, after, binding⟩ := ready
  rw [choice] at chosen
  cases chosen
  have step (accept : Control.Evidence → IO Bool) :
      (worker j peerGrant peerTransport).advance peerGrant accept start =
        .ok (.ok (.observed (some ⟨.active, none⟩) none none)) seen := by
    apply WorkerDispatch.advance_observed_iff.mpr
    exact ⟨rfl, bound', bound', seen, binding, ⟨by decide, rfl⟩, observed, rfl, rfl⟩
  refine ⟨(recovered retained).2.trans (recovered saved).2.symm, ⟨_, _, _, active, observed, step⟩, ?_⟩
  obtain ⟨_, _, _, _, inner, work, parsed, _⟩ := projected choice
  have positive : advance j peerPolicy (worker j peerGrant peerTransport) peerGrant w = .ok () t := by
    unfold advance
    rw [parsed]
    refine EST.bind_ok.mpr ⟨(inner, work), w, rfl, ?_⟩
    refine EST.bind_ok.mpr ⟨(), x, before, ?_⟩
    refine EST.bind_ok.mpr ⟨(), y, prepared, ?_⟩
    refine EST.bind_ok.mpr ⟨(), start, after, ?_⟩
    exact EST.bind_ok.mpr ⟨_, seen, step _, logged⟩
  unfold visit
  refine EST.bind_ok.mpr ⟨false, t, ?_, rfl⟩
  unfold drive
  rw [choice]
  refine EST.bind_ok.mpr ⟨dst, s, rfl, ?_⟩
  refine EST.bind_ok.mpr ⟨i, u, opened, ?_⟩
  refine EST.bind_ok.mpr ⟨peerGrant, v, retained, ?_⟩
  refine EST.bind_ok.mpr ⟨_, w, pending, ?_⟩
  exact EST.bind_ok.mpr ⟨(), t, positive, rfl⟩

/-- A delayed Start may overlap any number of independently scheduled
peers. All peers that see an active attempt wait on the original handle.
A separate successful close must accept the same handle and read both
its drain evidence and uncharged named success. No token from a peer
is required to follow the state of the delayed transport. -/
public theorem Bound.interrupted {seen checked : World} {cause : IO.Error}
    (prior : Bound j policy tr grant a z bound)
    (read : (tr.send j.target.token grant.handle .observe).toIO bound =
      .ok (.ok (.observation (some ⟨.pending, none⟩))) seen)
    (guard : recheck j.source j.writer j.config j.target j.pool j.call j.item grant seen = .ok () checked)
    (lost : (tr.send j.target.token grant.handle .start).toIO checked =
      .ok (.error (.unobserved cause)) b) :
    (∃ failure, visit j policy tr a = .error failure b) ∧
    (∀ p transport g s t, Watching j p transport g s t →
      g.handle = grant.handle ∧ ObservedActive j p transport g s ∧
      visit j p transport s = .ok none t) ∧
    ∀ p transport s t closed, visit j p transport s = .ok (some closed) t →
      closed.handle = grant.handle ∧ p.accepts grant.handle closed.receipt ∧
      ∃ retired observed finished view,
        drained j grant.handle retired = .ok closed.quiet observed ∧
        original j finished = .ok view t ∧ view.entry = .terminal 0 .succeeded ∧
        view.charged = some false := by
  refine ⟨prior.lost_start read guard lost, fun _ _ _ _ _ peer => prior.watching peer, ?_⟩
  intro p transport s t closed done
  obtain ⟨_, _, _, _, _, _, _, choice, _, saved, _⟩ := prior
  obtain ⟨handle, accepted, _, _, _, _, _, _, quiet, final⟩ := recovered_settlement choice saved done
  exact ⟨handle, accepted, _, _, _, _, quiet, final⟩

end Hydra.Controller.NamedRealizationConsumer.Postgres.Execution
