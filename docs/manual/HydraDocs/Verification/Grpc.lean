import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"

#doc (Manual) "Completion over native gRPC" =>

One `lean-denotation` scenario runs a native Lean server and an independent protobuf client on separate guests. The server uses the {bpref "worker-completion-session"}[local session type] for issued assignments and accepted reports. The client reconnects to the same running server and checks that an identical retry returns its recorded result and that a conflicting retry leaves that decision intact. This variant stores its history in memory.

The durable scenario uses the {bpref "postgres-recoverable-grants"}[PostgreSQL grant adapter] on a third guest. The test kills the server after a grant commits and before the client receives its reply. A replacement process on the same port recovers the dispatch descriptor from the same writer. An exact retry retrieves the original receipt. Changes to the supplied arguments or asserted claimant are rejected.

The test also checks replacement, replay of a historical receipt or refusal, rejection of a superseded report, and replay of the winning terminal decision after reconnect. The fixture supplies trusted claimant identities. Authentication, eventual dispatch, and the {bpref "completion-session-refinement"}[general asynchronous correspondence] remain open.
