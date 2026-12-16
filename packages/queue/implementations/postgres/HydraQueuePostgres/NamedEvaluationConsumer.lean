module

public import HydraQueuePostgres.NamedEvaluationConsumer.Policy
public import HydraQueuePostgres.HeldRound.Cursor
import all HydraQueuePostgres.RegistrationAdmission.Identity
import all HydraQueue.NamedEvaluationConsumer
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

namespace Hydra.Controller.NamedEvaluationConsumer.Postgres

open Hydra.Evaluator Hydra.Completion Hydra.Controller.DurableQueue RemoteEvaluationWork

local notation "Config" => PostgresAdmission.Identity.Config
local notation "Tx" => Hydra.Sql.Postgres.Transaction

/-- One fixed roster of protected evaluator endpoints. -/
public def role (routes : Array (Endpoint ε)) : HeldRound.Role :=
  .evaluation lastEvaluation (routes.map fun endpoint => (endpoint.authority, toString endpoint.claimant))

/-- Require one protected endpoint per authority before opening the held cursor. -/
public def validate (routes : Array (Endpoint ε)) : IO Unit := do
  let names := routes.toList.map Endpoint.authority
  unless !names.isEmpty && names.eraseDups.length == names.length do
    throw (IO.userError "configure distinct protected evaluator authorities")
  for endpoint in routes do
    let .bound _ := endpoint | throw (IO.userError "a protected evaluator endpoint is required")

private def guarded (source writer : Tx) (c : Config) : Tx :=
  let s := PostgresAdmission.Identity.scope source writer c
  PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer s) s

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
    (row : HeldRound.Grant (role routes) c.pin) (mode : PolicyMode) : IO Unit := do
  let endpoint ← IO.ofExcept (select routes row.call row.assignment)
  let policy ← policyAt source writer c row.call row.assignment mode
  advanceWithPolicy decode store endpoint row.call row.assignment quiescent false policy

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

/-- Selection recovers a protected route in the roster, matching the
authority and claimant of this first assignment. -/
public theorem selected {routes : Array (Endpoint ε)} {call assignment endpoint}
    (ok : select routes call assignment = .ok endpoint) :
    ∃ work id, ∃ route : Protected ε id, PostgresEnrollment.evaluationWork call = .ok work ∧
      assignment = 0 ∧ endpoint ∈ routes ∧ endpoint = .bound route ∧
      endpoint.authority = work.authority ∧ endpoint.claimant = call.request.claimant := by
  unfold select at ok
  cases checked : PostgresEnrollment.evaluationWork call with
  | error _ => rw [checked] at ok; contradiction
  | ok work =>
    rw [checked] at ok
    simp only [bind, Except.bind] at ok
    split at ok
    case isFalse => contradiction
    split at ok
    case h_2 => contradiction
    rename_i found
    split at ok
    case h_2 => contradiction
    split at ok
    case isFalse => contradiction
    rename_i claimant
    cases ok
    exact ⟨work, _, _, rfl, by assumption, Array.mem_of_find?_eq_some found, rfl,
      by have matched := Array.find?_some found; exact eq_of_beq matched, claimant⟩

/-- Every successful visit compared the retained registration immediately
before invoking the common consumer on the identical call and assignment. -/
public theorem visited {source writer : Tx} {c : Config} {routes : Array (Endpoint ε)}
    {decode quiescent store row mode a b}
    (ok : visitWithPolicy source writer c routes decode quiescent store row mode a = .ok () b) :
    ∃ endpoint policy u, select routes row.call row.assignment = .ok endpoint ∧
      policyAt source writer c row.call row.assignment mode a = .ok policy u ∧
      advanceWithPolicy decode store endpoint row.call row.assignment quiescent false policy u = .ok () b := by
  unfold visitWithPolicy at ok
  obtain ⟨endpoint, _, valid, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨choice, rfl⟩ := PostgresCursor.ofExcept_ok.mp valid
  obtain ⟨policy, u, same, sent⟩ := EST.bind_ok.mp ok
  exact ⟨endpoint, policy, u, choice, same, sent⟩

/-- After retained enrollment, a waiting or settled seal ends the actual
visit at the common settlement call. Neither branch attempts Start. -/
public theorem sealed_visit {source writer : Tx} {c : Config} {routes : Array (Endpoint ε)}
    {decode quiescent store row mode policy endpoint settlement s u t}
    (chosen : select routes row.call row.assignment = .ok endpoint)
    (enrolled : policyAt source writer c row.call row.assignment mode s = .ok policy u)
    (observed : NamedCapacity.settleSupersededWithPolicy decode store endpoint row.call row.assignment quiescent false policy u =
      .ok (.ok settlement) t)
    (sealed : settlement ≠ .open) :
    visitWithPolicy source writer c routes decode quiescent store row mode s = .ok () t := by
  unfold visitWithPolicy
  rw [chosen]
  refine EST.bind_ok.mpr ⟨endpoint, s, rfl, ?_⟩
  refine EST.bind_ok.mpr ⟨policy, u, enrolled, ?_⟩
  unfold advanceWithPolicy
  refine EST.bind_ok.mpr ⟨_, t, observed, ?_⟩
  cases settlement with
  | «open» => exact (sealed rfl).elim
  | awaitingQuiescence | withheldDecision | settled => rfl

/-- A rejected selection stops before reading either history or contacting
an evaluator, including for a mismatched invocation in a held row. -/
public theorem refused {source writer : Tx} {c : Config} {routes : Array (Endpoint ε)}
    {row : HeldRound.Grant (role routes) c.pin} {reason}
    (bad : select routes row.call row.assignment = .error reason)
    (decode quiescent store mode) :
    visitWithPolicy source writer c routes decode quiescent store row mode = throw (IO.userError reason) := by
  unfold visitWithPolicy
  rw [bad]
  rfl

/-- If policy selection fails after route selection, no evaluator visit
starts and the error retains the state returned by that observation. -/
public theorem policy_refused {source writer : Tx} {c : Config} {routes : Array (Endpoint ε)}
    {decode quiescent store row mode endpoint cause s t}
    (chosen : select routes row.call row.assignment = .ok endpoint)
    (unavailable : policyAt source writer c row.call row.assignment mode s = .error cause t) :
    visitWithPolicy source writer c routes decode quiescent store row mode s = .error cause t := by
  unfold visitWithPolicy
  rw [chosen]
  refine EST.bind_error.mpr (.inr ⟨endpoint, s, rfl, ?_⟩)
  exact EST.bind_error.mpr (.inl unavailable)

/-- A successful pass checked the source and reverse binding before
opening the original evaluation cursor and pool through one ledger adapter.
The shared round verifies the binding again after joining its visits. -/
public theorem reopened {source writer : Tx} {c : Config} {routes : Array (Endpoint ε)}
    {decode quiescent batch mode a b}
    (ok : runOnceWithPolicy source writer c routes decode quiescent batch mode a = .ok () b) :
    ∃ tx u v held w store x,
      validate routes a = .ok () u ∧
      (PostgresAdmission.Identity.scope source writer c).binding.verify u = .ok () v ∧
      HeldRound.Postgres.Cursor.openSource tx ⟨role routes, c.pin, c.pool, c.limits, .ordinary⟩ batch v =
        .ok held w ∧
      ResourceReservedPostgres.openWith tx c.pool c.limits w = .ok store x ∧
      HeldRound.run held (fun row => visitWithPolicy source writer c routes decode quiescent store row mode)
        (PostgresAdmission.Identity.scope source writer c).binding.verify true x = .ok () b := by
  unfold runOnceWithPolicy at ok
  obtain ⟨⟨⟩, _, configured, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨⟨⟩, _, verified, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨_, _, opened, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨_, _, pool, ran⟩ := EST.bind_ok.mp ok
  exact ⟨_, _, _, _, _, _, _, configured, verified, opened, pool, ran⟩

end Hydra.Controller.NamedEvaluationConsumer.Postgres
