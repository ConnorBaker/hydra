module

public import HydraQueueSQLite.JointRealizationConsumer.Binding
import HydraQueue.DurableQueue.RegistrationAdmission
import HydraAdmissionSQLite.GrantProposalJournal

/-! One unit of an existing evidenced pool for one complete family.
The caller chooses an original enrollment. No scalar offer or grant is
created, consumed or combined here. -/

namespace Hydra.Controller.JointRealizationConsumer

open Hydra.Completion Hydra.Agent.NixExecutionBoundary
open Hydra.Protocol.WorkerControl.Joint
open DurableQueue.RegistrationAdmission
open Lean (Json toJson fromJson?)

/-- Only the tagged object selects this profile. Reject mixed configurations. -/
public def parse (json : Json) : Except String (Option Config) := do
  let some value := (← json.getObj?).get? "jointRealization" | return none
  let c : Config ← fromJson? value
  unless json == Json.mkObj [("jointRealization", toJson c)] do
    throw "expected only the canonical jointRealization profile"
  return some c

/-- Let the existing planner consider one registered offer. Recheck the
same enrollment before preparing, retrying, and granting. The unit ledger
compares its own capacity and wins the grant in a single transaction. -/
public def reconcile (config : Config) : IO Unit := do
  let b ← Binding.open config true
  let journal ← SQLiteGrantProposalJournal.openJournal config.sqlite config.database b.journalScope
  let call := b.offer.firstCall b.key
  let check := fun candidate => do
    b.verify
    return candidate == call
  let inventory := do
    b.verify
    return (⟨b.journalScope, #[⟨b.key, .realization, #[b.offer]⟩]⟩ : LiveAdmission.Inventory UInt64 UInt64 String)
  let observe := fun observations => do
    for o in (observations : Array (AdmissionLoop.Observation UInt64 UInt64 String)) do
      if let some cause := o.unavailable then throw cause
  discard <| LiveAdmission.run journal (guardGrant check b.authority) config.unitPool config.slots.toNat
    inventory (fun snapshot => pure snapshot.plan) (authorizeUsing check) (pure .stop) observe
    (routes := pure (· == call))

public def valid (q : Request ByteArray) (r : ByteArray) : Bool :=
  r.size ≤ SQLiteHistory.referenceLimit && NamedDemand.valid q r

public abbrev Connect := (Request ByteArray → ByteArray → Bool) →
  (Request ByteArray → ByteArray → ByteArray → Bool) → Port ByteArray ByteArray

/-- Visit the installed worker through the supplied typed transport.
No new grant and no setup of the binding are allowed in this path. -/
public def execute (config : Config) (connect : Connect) : IO (Result ByteArray ByteArray) := do
  let b ← Binding.open config false
  let t := b.target
  let retained := NamedDemand.retained t.destination t.directory
  let client : Client ByteArray ByteArray := {
    authority := b.authority
    route := ⟨t.history, t.scope, t.boundary, t.claimant⟩
    port := connect valid retained
    valid, retained
    verify := b.verify
    save := b.save
    saved := b.saved }
  client.visit (b.offer.firstCall b.key)

end Hydra.Controller.JointRealizationConsumer
