module

public import Hydra.Evaluator.Journal
public import Lean.Data.Json
import Hydra.Completion.Sql

/-! The producer journal identity persisted by the authority when assigning a
scope. Deployments resolve its authority through their configured routes. -/

namespace Hydra.Controller.ShardAuthority.JournalBinding

open Lean
open Hydra.Completion.Sql (encodeBlob decodeBlob)
open Hydra.Evaluator.Journal (Attempt)

/-- One provisioned evaluator journal and artifact origin. The journal's source
binding represents its exact input, scope, and execution context. The authority
identifies the configured journal service independently of its network address. -/
public structure Identity where
  /-- The provisioned journal authority, independently of its address. -/
  authority : String
  /-- The invocation recorded by this authority. -/
  invocation : UInt64
  /-- The attempt number within that invocation. -/
  attempt : UInt64
  /-- The provisioned origin for artifacts reported by this journal. -/
  originStore : String
  /-- The canonical hexadecimal binding for the source and evaluation context. -/
  binding : String
  deriving DecidableEq, Repr, FromJson, ToJson

public def Identity.ofAttempt (authority : String) (attempt : Attempt) (originStore : String)
    (source : ByteArray) : Identity :=
  ⟨authority, attempt.invocation, attempt.number, originStore, encodeBlob source⟩

/-- The authority persists this canonical value as the assignment's worker. -/
public def Identity.worker (identity : Identity) : String :=
  (toJson identity).compress

public def Identity.producerAttempt (identity : Identity) : Attempt :=
  ⟨identity.invocation, identity.attempt⟩

public def Identity.source (identity : Identity) : Option ByteArray :=
  decodeBlob identity.binding

/-- Require the exact serialized identity supplied at provisioning. -/
public def Identity.parse (worker : String) : Except String Identity := do
  let identity : Identity ← Json.parse worker >>= fromJson?
  let some source := identity.source | throw "invalid producer journal binding"
  unless identity.worker == worker && encodeBlob source == identity.binding do
    throw "noncanonical producer journal identity"
  return identity

end Hydra.Controller.ShardAuthority.JournalBinding
