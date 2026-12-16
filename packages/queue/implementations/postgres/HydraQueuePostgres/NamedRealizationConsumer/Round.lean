module

public import HydraQueuePostgres.NamedRealizationConsumer.Execution
public import HydraQueuePostgres.HeldRound.Cursor
import all HydraQueuePostgres.NamedRealizationConsumer
import all HydraQueuePostgres.NamedRealizationConsumer.Execution
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! One bounded visit to the named holds of a dedicated worker. Recover
the work from the original proposal, including after slot release. -/

namespace Hydra.Controller.NamedRealizationConsumer.Postgres

open Hydra.Completion DurableQueue
open Hydra.Completion.Postgres.Evidence (ManagedPool)

/-- One configured owner. The issuer supplies an authenticated transport
to this activation and an execution policy for its work. -/
public structure Round where
  /-- Protected registration reader. -/
  source : Hydra.Sql.Postgres.Transaction
  /-- Ordinary named writer. -/
  writer : Hydra.Sql.Postgres.Transaction
  /-- Original issuer and ledger pins. -/
  config : PostgresAdmission.Identity.Config
  /-- One immutable binding at the issuer. -/
  target : Target
  /-- Independent worker grant and launch history. -/
  pool : ManagedPool
  /-- Preparation and receipt checks for this worker. -/
  policy : Execution.Policy
  /-- Scoped command port. -/
  transport : WorkerDispatch.ScopedTransport

namespace Round

/-- Include this cursor in the original held observer installation.
The roster identifies the cursor. Every wake still needs a claimant check. -/
public def role (t : Target) : HeldRound.Role :=
  .realization firstRealization lastRealization #[t.claimant]

variable (r : Round)

/-- A wake on the ordinary named ledger, before effect authorization. -/
public abbrev Wake := HeldRound.Grant (role r.target) r.config.pin

private def scope := PostgresAdmission.Identity.scope r.source r.writer r.config

/-- Pair this wake with its recovered enrollment and the configured destination. -/
public def job (row : r.Wake) (item : PostgresAdmission.Expected) : Execution.Job :=
  ⟨r.source, r.writer, r.config, r.target, r.pool, row.call, item⟩

private def ensure (j : Execution.Job) (dst : Hydra.GrantProposal.Call UInt64 UInt64 String) :
    IO Unit := do
  let s := PostgresAdmission.Identity.scope j.source j.writer j.config
  let i ← (j.target.activation s).retain j.pool dst (input s j.call j.item)
  match ← i.receipt with
  | none => discard <| reserve j.source j.writer j.config j.target j.pool j.call j.item
  | some (.recorded (.granted 0)) => pure ()
  | _ => throw (IO.userError "unexpected original worker comparison")

/-- Only a charged pending origin can initiate a destination comparison.
A historical worker success needs its original receipt even after release.
An already successful origin can only recover settlement. -/
public def visit (row : r.Wake) : IO Unit := do
  unless row.assignment = 0 do throw (IO.userError "replacement named assignment")
  let dst ← IO.ofExcept (project r.target row.call)
  let some item ← PostgresAdmission.Identity.recover r.source r.writer r.config row.call
    | throw (IO.userError "missing named enrollment")
  unless item.worker = r.target.worker do throw (IO.userError "wrong worker owner")
  let j := r.job row item
  let v ← Execution.original j
  unless v.charged = some true do throw (IO.userError "named grant no longer held")
  if v.entry = .pending (some 0) then
    ensure j dst
    discard <| Execution.visit j r.policy r.transport
  else
    discard <| Execution.settle j r.policy

/-- Check both protected endpoints before opening and after joining.
The worker input also checks the full activation inside each slot effect. -/
public def verify : IO Unit := do
  r.scope.binding.verify
  let some pin := r.pool.pool.store.lineage | throw (IO.userError "missing slot history")
  unless pin.identity = r.target.history ∧ (← r.pool.readActivation) = r.target.token do
    throw (IO.userError "changed managed destination")

/-- Open the scoped observer through the same worker guard used for
the origin comparison. Every marker write rechecks that binding. -/
public def openSource (batch : Nat) : IO (HeldRound.Source (role r.target) r.config.pin) :=
  HeldRound.Postgres.Cursor.openSource (guarded r.writer r.scope r.target)
    ⟨role r.target, r.config.pin, r.config.pool, r.config.limits, .ordinary⟩ batch

/-- The common round reports any failed visit, even after advancing. -/
public def runOnce (batch : Nat) : IO Unit := do
  r.verify
  let held ← r.openSource batch
  HeldRound.run held r.visit r.verify true

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

/-- The first slot was recovered from retained evidence, or an absent
comparison was followed by a successful exact reservation. -/
public def Prepared (j : Execution.Job) (dst : Call) (a b : Token) : Prop :=
  let s := PostgresAdmission.Identity.scope j.source j.writer j.config
  ∃ i u, (j.target.activation s).retain j.pool dst (input s j.call j.item) a = .ok i u ∧
    (i.receipt u = .ok (some (.recorded (.granted 0))) b ∨
      ∃ v grant, i.receipt u = .ok none v ∧
        reserve j.source j.writer j.config j.target j.pool j.call j.item v = .ok grant b)

private theorem ensured {j dst a b} (ok : ensure j dst a = .ok () b) : Prepared j dst a b := by
  unfold ensure at ok
  obtain ⟨i, u, kept, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨receipt, v, seen, ok⟩ := EST.bind_ok.mp ok
  refine ⟨i, u, kept, ?_⟩
  split at ok
  · obtain ⟨grant, _, saved, ok⟩ := EST.bind_ok.mp ok
    cases ok
    exact .inr ⟨v, grant, seen, saved⟩
  · cases ok
    exact .inl seen
  · contradiction

/-- The source and reverse binding were checked before reading the exact
activation on the configured slot history. These are separate observations. -/
public theorem verified {a b : Token} (ok : r.verify a = .ok () b) :
    ∃ u pin, (PostgresAdmission.Identity.scope r.source r.writer r.config).binding.verify a = .ok () u ∧
      r.pool.pool.store.lineage = some pin ∧ pin.identity = r.target.history ∧
      r.pool.readActivation u = .ok r.target.token b := by
  unfold verify at ok
  obtain ⟨⟨⟩, u, pre, ok⟩ := EST.bind_ok.mp ok
  cases hp : r.pool.pool.store.lineage with
  | none =>
    rw [hp] at ok
    contradiction
  | some pin =>
    rw [hp] at ok
    dsimp only at ok
    obtain ⟨token, v, seen, ok⟩ := EST.bind_ok.mp ok
    split at ok
    case isFalse => contradiction
    rename_i h
    cases ok
    rw [h.2] at seen
    exact ⟨u, pin, pre, rfl, h.1, seen⟩

private theorem original_decision {j view a b} (ok : Execution.original j a = .ok view b) :
    view.receipt = some (.recorded (.granted 0)) ∧
    (view.entry = .pending (some 0) ∨ view.entry = .terminal 0 .succeeded) := by
  unfold Execution.original at ok
  obtain ⟨⟨⟩, _, _, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨_, _, _, ok⟩ := EST.bind_ok.mp ok
  split at ok
  case isFalse => contradiction
  rename_i h
  cases ok
  exact ⟨h.1, h.2.imp And.left And.left⟩

/-- An individual successful visit uses the retained owner, original
charge and exact projected work, even when the worker has released its slot. -/
public theorem visited {row : r.Wake} {a b : Token} (ok : r.visit row a = .ok () b) :
    row.assignment = 0 ∧ row.call.request.claimant = r.target.claimant ∧
    ∃ dst item u view v,
      project r.target row.call = .ok dst ∧
      PostgresAdmission.Identity.recover r.source r.writer r.config row.call a = .ok (some item) u ∧
      item.worker = r.target.worker ∧
      Execution.original (r.job row item) u = .ok view v ∧ view.charged = some true ∧
      view.receipt = some (.recorded (.granted 0)) ∧
      ((view.entry = .pending (some 0) ∧ ∃ w result, Prepared (r.job row item) dst v w ∧
        Execution.visit (r.job row item) r.policy r.transport w = .ok result b) ∨
       (view.entry = .terminal 0 .succeeded ∧ ∃ result,
        Execution.settle (r.job row item) r.policy v = .ok result b)) := by
  unfold visit at ok
  split at ok
  case isFalse => contradiction
  obtain ⟨dst, _, valid, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨choice, rfl⟩ := PostgresCursor.ofExcept_ok.mp valid
  obtain ⟨item, u, saved, ok⟩ := EST.bind_ok.mp ok
  cases item with
  | none => contradiction
  | some item =>
    dsimp only at ok
    split at ok
    case isFalse => contradiction
    obtain ⟨view, v, original, ok⟩ := EST.bind_ok.mp ok
    split at ok
    case isFalse => contradiction
    refine ⟨by assumption, (projected choice).2.2.2.1, dst, item, u, view, v,
      choice, saved, by assumption, original, by assumption, (original_decision original).1, ?_⟩
    split at ok
    · obtain ⟨⟨⟩, w, pre, ok⟩ := EST.bind_ok.mp ok
      obtain ⟨result, _, sent, ok⟩ := EST.bind_ok.mp ok
      cases ok
      exact .inl ⟨by assumption, w, result, ensured pre, sent⟩
    · obtain ⟨result, _, done, ok⟩ := EST.bind_ok.mp ok
      cases ok
      exact .inr ⟨(original_decision original).2.resolve_left (by assumption), result, done⟩

/-- The installed reader and common round use the same owner and verify
the same endpoints before opening and after joining all visits. -/
public theorem reopened {batch a b} (ok : r.runOnce batch a = .ok () b) :
    ∃ u held v tx, r.verify a = .ok () u ∧
      r.openSource batch u = .ok held v ∧
      HeldRound.Postgres.Cursor.openSource tx
        ⟨role r.target, r.config.pin, r.config.pool, r.config.limits, .ordinary⟩ batch u = .ok held v ∧
      HeldRound.run held r.visit r.verify true v = .ok () b := by
  unfold runOnce at ok
  obtain ⟨⟨⟩, _, hv, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨_, _, opened, ran⟩ := EST.bind_ok.mp ok
  exact ⟨_, _, _, guarded r.writer r.scope r.target, hv, opened, opened, ran⟩

end Round
end Hydra.Controller.NamedRealizationConsumer.Postgres
