import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"

#doc (Manual) "Durable registration and split-store realization" =>

`evaluator-registration` tests whether a committed intent survives controller loss before acknowledgement. Native Iets, controller and worker run in three NixOS guests. The driver relays assignments and results as JSON.

:::table +header
* * Interruption or boundary
  * Required observation
* * The third expression blocks Iets on a FIFO. The controller dies after two SQLite commits, before the second receipt or cursor advance.
  * Its replacement enumerates ungranted intents, recovers both keys by replay and grants work.
* * The worker imports derivations from a signed HTTP cache into a separate local store.
  * `ci.first^out` and `ci.second^debug` have the selected bytes and reference closure. Neither output exists in the evaluator store.
* * Both guarded decisions commit before FIFO release.
  * The late diagnostic leaves the original registrations and receipts recoverable.
:::

The result assumes the configured authority and stores. A two-guest probe also exercised the signed cache during evaluation.

# Repeating a missed publication

`PublicationRepair.lean` checks {bpref "producer-publication-repair"}[repair] against a protected origin and cache.

:::table +header
* * Case
  * Expected result
* * A positive report commits without the signing key.
  * Repair fails until key restoration.
* * A second SQLite history replaces the open reader’s history. Report and attempt match.
  * Reject the substitution. Also reject a changed token, executable, derivation or output, a diagnostic, a mismatched page or an origin store override in the citation.
* * Restart the evaluator with the key and a changed profile source.
  * The cache stays empty.
* * Restore the original profile on the open journal.
  * Scan past 63 reports without operation tokens, a malformed row and a diagnostic. Warn on the malformed row. Export the sole eligible report beyond row 64 exactly once, with two metadata files and unchanged journal bytes.
* * Retry manually, then repeat after a failed producer exit.
  * Verify the signed derivation and dependency. Signed metadata and retained journal remain unchanged.
:::

The {ref "scheduled-web-checks"}[scheduled web cases] check independent worker import.
