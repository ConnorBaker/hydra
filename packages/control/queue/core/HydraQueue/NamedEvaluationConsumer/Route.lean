module

public import Lean.Data.Json

namespace Hydra.Controller.NamedEvaluationConsumer

open Lean (FromJson)

/-- A route to the trusted evaluator journal that owns an enrolled profile. -/
public structure Route where
  /-- Stable journal label retained in the evaluator descriptor. -/
  authority : String
  /-- The claimant admitted to this route. -/
  claimant : UInt64
  /-- IPv4 evaluator endpoint. -/
  host : String
  /-- Native evaluator port. -/
  port : Nat
  /-- Per-call deadline in milliseconds. -/
  timeoutMs : Option Nat := none
  /-- Explicit trust in successful exit of a direct, non-managed producer
  as whole-attempt evidence for this route. -/
  trustDirectSuccess : Option Bool := none
  /-- Permit atomic refusal of superseded unused attempts. Requires unique
  journal attempts across all grants and a matching evaluator authority. -/
  enablePrelaunch : Option Bool := none
  /-- Optional absolute path to this authority's protected SQLite history.
  Read committed refusals locally when the scheduler has read-only access. -/
  prelaunchJournal : Option System.FilePath := none
  /-- Reader budget for reconstructing one report from ranges. Independent of
  the server's budget, the deadline and the retained attempt identity. -/
  reportReconstructionBytes : Option Nat := none
  deriving FromJson

/-- Whether prelaunch refusal is enabled on this route. -/
@[expose] public def Route.prelaunchEnabled (route : Route) : Bool :=
  route.enablePrelaunch.getD false

end Hydra.Controller.NamedEvaluationConsumer
