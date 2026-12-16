module

/-!
A role-local session for one assignment and its worker report. The identity can
include both the request generation and the assignment. Querying or replaying a
recorded result observes the terminal phase. Credentials, assignment replacement,
and durability belong to the protocols interpreting this exchange.
-/

namespace Hydra.Protocol.CompletionSession

/-- The states of the session before assignment, during work, and after its report. -/
public inductive Phase (Identity : Type u) (Outcome : Type v) where
  /-- The session awaits an assignment. -/
  | ready
  /-- The issued assignment awaits its worker report. -/
  | assigned (identity : Identity)
  /-- The matching worker report supplies the terminal outcome. -/
  | completed (identity : Identity) (outcome : Outcome)

variable {Identity : Type u} {Outcome : Type v}

/-- Issuing an assignment and accepting its report are the two local transitions. -/
public inductive Message : Phase Identity Outcome → Phase Identity Outcome → Type (max u v) where
  /-- Issue an assignment with the identity used to correlate its report. -/
  | assign (identity : Identity) : Message .ready (.assigned identity)
  /-- Accept a terminal report for the issued assignment's identity. -/
  | complete (identity : Identity) (outcome : Outcome) :
      Message (.assigned identity) (.completed identity outcome)

end Hydra.Protocol.CompletionSession
