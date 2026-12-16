module

public import HydraQueuePostgres.RegistrationAdmission.Identity
public import HydraQueue.NamedEvaluationConsumer
import all Init.System.IO
import all Init.System.ST
import HydraFoundation.EST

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

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- Successful policy selection inspected the exact raw binding returned by
the guarded enrollment read. The mode cannot substitute a current default. -/
public theorem policy_selected {source writer : Hydra.Sql.Postgres.Transaction}
    {c : DurableQueue.PostgresAdmission.Identity.Config} {call assignment mode selected} {s t : Token}
    (ok : policyAt source writer c call assignment mode s = .ok selected t) :
    ∃ item scope request binding attempt u,
      DurableQueue.PostgresAdmission.Identity.checkedEnrollment source writer c call s = .ok (some item) u ∧
      item.entry = .evaluation scope request binding attempt ∧
      (mode = .legacy ∧ FailureRule.read binding = .ok none ∧ selected.isNone ∨
        ∃ rule, mode = .retained ∧ FailureRule.read binding = .ok (some rule) ∧ selected = some rule.port) := by
  unfold policyAt at ok
  obtain ⟨item, u, enrollment, body⟩ := EST.bind_ok.mp ok
  cases item with
  | none => cases body
  | some item =>
    dsimp only at body
    cases entry : item.entry with
    | realization => rw [entry] at body; cases body
    | evaluation scope request binding attempt =>
      rw [entry] at body
      obtain ⟨rule, _, parsed, decided⟩ := EST.bind_ok.mp body
      obtain ⟨decoded, rfl⟩ := DurableQueue.PostgresCursor.ofExcept_ok.mp parsed
      refine ⟨item, scope, request, binding, attempt, u, enrollment, entry, ?_⟩
      cases mode <;> cases rule <;> cases decided
      · exact .inl ⟨rfl, decoded, rfl⟩
      · exact .inr ⟨_, rfl, decoded, rfl⟩

end Hydra.Controller.NamedEvaluationConsumer.Postgres
