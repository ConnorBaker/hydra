import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal


#doc (Manual) "Completion over native gRPC" =>

`lean-denotation` connects an independent protobuf client to a native Lean server on another guest. The in-memory server records issued assignments and accepted reports with the {bpref "recover-committed-completion"}[local session type]. The durable server decodes a typed report and checks the assignment against PostgreSQL.

:::table +header
* * History
  * Recovery check
* * In memory
  * Reconnect to the running server. Identical retries return the recorded result. Conflicts leave it intact.
* * {bpref "sql-completion-adapters"}[PostgreSQL] on a third guest
  * Kill the server between grant commit and reply. Its replacement on the same port recovers the descriptor from the same writer. Exact retry returns the original receipt. Changed arguments or claimant fail.
:::

Durable checks also cover replacement, historical receipt or refusal replay, superseded report rejection and winning terminal decision replay after reconnect. The fixture trusts claimant identities. The {bpref "recover-committed-completion"}[asynchronous correspondence theorem] is proved in Lean under its stated assumptions; authentication and eventual dispatch remain outside this fixture.
