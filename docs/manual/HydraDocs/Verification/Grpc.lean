import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"

#doc (Manual) "Completion over native gRPC" =>

`lean-denotation` connects an independent protobuf client to a native Lean server on another guest. The {bpref "worker-completion-session"}[local session type] governs issued assignments and accepted reports.

:::table +header
* * History
  * Recovery check
* * In memory
  * Reconnect to the running server. Identical retries return the recorded result. Conflicts leave it intact.
* * {bpref "postgres-recoverable-grants"}[PostgreSQL] on a third guest
  * Kill the server between grant commit and reply. Its replacement on the same port recovers the descriptor from the same writer. Exact retry returns the original receipt. Changed arguments or claimant fail.
:::

Durable checks also cover replacement, historical receipt or refusal replay, superseded report rejection and winning terminal decision replay after reconnect. The fixture trusts claimant identities. Authentication, eventual dispatch and {bpref "completion-session-refinement"}[asynchronous correspondence] remain open.
