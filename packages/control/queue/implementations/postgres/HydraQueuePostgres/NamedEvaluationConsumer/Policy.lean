module

public import HydraQueuePostgres.RegistrationAdmission.Identity
public import HydraQueue.NamedEvaluationConsumer

namespace Hydra.Controller.NamedEvaluationConsumer.Postgres

open Hydra.Completion RemoteEvaluationWork

/-- Interpret an ordinary registration or require its explicit accepted rule. -/
public inductive PolicyMode where
  | legacy
  | retained

/-- The initial explicitly accepted rules for a joined evaluator failure. -/
public inductive FailureRule where
  | oneShot
  | abstain
  deriving DecidableEq

/-- Encode the accepted rule independently of the worker placement. -/
public def FailureRule.field (rule : FailureRule) : String × Lean.Json :=
  ("evaluationFailurePolicy", .str (match rule with | .oneShot => "oneShot" | .abstain => "abstain"))

/-- Decode a present marker strictly. Absence represents a legacy registration only. -/
public def FailureRule.read (binding : ByteArray) : Except String (Option FailureRule) := do
  let some raw := String.fromUTF8? binding | throw "invalid evaluator registration binding"
  let fields ← (← Lean.Json.parse raw).getObj?
  match fields.get? "evaluationFailurePolicy" with
  | none => return none
  | some (.str "oneShot") => return some .oneShot
  | some (.str "abstain") => return some .abstain
  | some _ => throw "invalid retained evaluator failure policy"

/-- Interpret the accepted rule through the receipt-bound port.
The common consumer separately recovers the receipt and the attributed seal. -/
public def FailureRule.port (rule : FailureRule) : FailurePolicy call assignment := fun _ =>
  pure (match rule with | .oneShot => .definitive | .abstain => .abstain)

/-- Compare one exact accepted row under the ledger and registration pins
before choosing a policy. The legacy path only serves registrations without
an explicit rule. Missing marked policy cannot select the legacy default. -/
public def policyAt (source writer : Hydra.Sql.Postgres.Transaction) (c : DurableQueue.PostgresAdmission.Identity.Config)
    (call : GrantCall) (assignment : Authorized.Assignment) (mode : PolicyMode) :
    IO (Option (FailurePolicy call assignment)) := do
  let some item ← DurableQueue.PostgresAdmission.Identity.checkedEnrollment source writer c call
    | throw (IO.userError "unconfirmed original evaluation enrollment")
  let .evaluation _ _ binding _ := item.entry
    | throw (IO.userError "expected original evaluator registration")
  let rule ← IO.ofExcept (FailureRule.read binding)
  match mode, rule with
  | .legacy, none => return none
  | .retained, some rule => return some rule.port
  | .legacy, some _ => throw (IO.userError "retained evaluator policy requires a policy-aware consumer")
  | .retained, none => throw (IO.userError "missing retained evaluator failure policy")

end Hydra.Controller.NamedEvaluationConsumer.Postgres
