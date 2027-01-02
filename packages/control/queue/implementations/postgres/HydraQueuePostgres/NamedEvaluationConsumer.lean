module

public import HydraQueuePostgres.RegistrationAdmission
public import HydraQueuePostgres.HeldRound
public import HydraQueue.NamedEvaluationConsumer
import all HydraQueuePostgres.RegistrationAdmission
import HydraFoundation.Distinct

namespace Hydra.Controller.NamedEvaluationConsumer.Postgres

open Hydra.Evaluator Hydra.Completion Hydra.Controller.DurableQueue RemoteEvaluationWork

local notation "Config" => PostgresAdmission.Identity.Config
local notation "Tx" => Hydra.Sql.Postgres.Transaction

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
  let fields ← (← Lean.Json.parse (← Hydra.Sql.decodeUtf8 "invalid evaluator registration binding" binding)).getObj?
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
public def policyAt (source writer : Tx) (c : Config)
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

/-- One fixed roster of protected evaluator endpoints. -/
public def role (routes : Array (Endpoint ε)) : HeldRound.Role :=
  .evaluation lastEvaluation (routes.map fun endpoint => (endpoint.authority, toString endpoint.claimant))

/-- Require one protected endpoint per authority before opening the held cursor. -/
public def validate (routes : Array (Endpoint ε)) : IO Unit := do
  unless !routes.isEmpty && routes.allDistinctBy Endpoint.authority do
    throw (IO.userError "configure distinct protected evaluator authorities")
  for endpoint in routes do
    let .bound _ := endpoint | throw (IO.userError "a protected evaluator endpoint is required")

private def guarded (source writer : Tx) (c : Config) : Tx :=
  PostgresAdmission.Identity.enrolledLedger source writer c

/-- Install the evaluation observer once on this ordinary named ledger.
The installation may include other roles that also need held cursors. -/
public def provision (source writer : Tx) (c : Config) (routes : Array (Endpoint ε))
    (others : Array HeldRound.Role := #[]) : IO Unit := do
  validate routes
  (PostgresAdmission.Identity.scope source writer c).binding.verify
  HeldRound.Postgres.Cursor.provision (guarded source writer c) c.pin c.pool c.limits
    (others.push (role routes))

/-- Even an enrolled explicit placement can name a different attempt.
First grants must address the registered invocation and generation. -/
public def select (routes : Array (Endpoint ε)) (call : GrantCall) (assignment : Nat) :
    Except String (Endpoint ε) := do
  let work ← PostgresEnrollment.evaluationWork call
  unless assignment = 0 do throw "expected the original evaluation assignment"
  let some endpoint := routes.find? (·.authority == work.authority)
    | throw "missing evaluator route"
  let .bound _ := endpoint | throw "unprotected evaluator"
  unless endpoint.claimant = call.request.claimant do throw "wrong evaluator claimant"
  return endpoint

/-- Recheck the retained enrollment and its source before any journal
effect. The common consumer confirms the receipt and current dispatch
before Start and requires positive quiescence before ordinary release. -/
public def visitWithPolicy (source writer : Tx) (c : Config) (routes : Array (Endpoint ε))
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool) (store : ResourceReservation.Store)
    (row : HeldRound.Grant (role routes) c.pin) (mode : PolicyMode) (probeBoundOpen := false) : IO Unit := do
  let endpoint ← IO.ofExcept (select routes row.call row.assignment)
  let policy ← policyAt source writer c row.call row.assignment mode
  advanceWithPolicy decode store endpoint row.call row.assignment quiescent false policy (probeBoundOpen := probeBoundOpen)

/-- Advance a legacy enrollment with the original one-shot interpretation. -/
public def visit (source writer : Tx) (c : Config) (routes : Array (Endpoint ε))
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool) (store : ResourceReservation.Store)
    (row : HeldRound.Grant (role routes) c.pin) : IO Unit :=
  visitWithPolicy source writer c routes decode quiescent store row .legacy

/-- Reopen the same store and held cursor for one bounded evaluation
round. Failed visits report an error even if the marker has advanced. -/
public def runOnceWithPolicy (source writer : Tx) (c : Config) (routes : Array (Endpoint ε))
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool) (batch : Nat) (mode : PolicyMode) : IO Unit := do
  validate routes
  let verify := (PostgresAdmission.Identity.scope source writer c).binding.verify
  verify
  let tx := guarded source writer c
  let held ← HeldRound.Postgres.Cursor.openSource tx ⟨role routes, c.pin, c.pool, c.limits, .ordinary⟩ batch
  let store ← ResourceReservedPostgres.openWith tx c.pool c.limits
  HeldRound.run held (fun row => visitWithPolicy source writer c routes decode quiescent store row mode) verify true

/-- Run the legacy round for registrations carrying no explicit policy. -/
public def runOnce (source writer : Tx) (c : Config) (routes : Array (Endpoint ε))
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool) (batch : Nat) : IO Unit :=
  runOnceWithPolicy source writer c routes decode quiescent batch .legacy

end Hydra.Controller.NamedEvaluationConsumer.Postgres
