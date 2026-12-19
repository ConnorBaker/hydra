module

public import HydraQueuePostgres.NamedRealizationConsumer.Execution
public import HydraQueuePostgres.HeldRound.Cursor
import all HydraQueuePostgres.NamedRealizationConsumer
import all HydraQueuePostgres.NamedRealizationConsumer.Execution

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

end Round

end Hydra.Controller.NamedRealizationConsumer.Postgres
