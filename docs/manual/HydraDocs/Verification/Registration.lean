import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"

#doc (Manual) "Durable registration and split-store realization" =>

The `evaluator-registration` fixture runs a native Iets evaluator, a replaceable controller, and a worker in separate guests. After the first two reports, the third job's expression imports a FIFO, which blocks the evaluator itself. The controller commits two SQLite registrations and is killed before the second receipt or cursor advance. A new process enumerates the ungranted intents, recovers the exact keys through replay, and grants work.

The test driver relays assignments and results as JSON. The worker stages each derivation from a signed HTTP cache into its separate local store and builds `ci.first^out` and `ci.second^debug`. The fixture checks the selected bytes and reference closure, confirms neither output exists in the evaluator's store, and commits both guarded decisions before writing to the FIFO. Releasing the evaluator produces a late per-job diagnostic, and the test recovers the original registrations and receipts.

The three-guest NixOS fixture covers registration failure and handoff at the configured authority and store boundaries. A separate two-guest probe exercised the signed cache with evaluation still open.

# Repeating a missed publication

`PublicationRepair.lean` withholds the signing key while a positive report commits. The {bpref "producer-publication-repair"}[repair] must still fail until the key is restored. Two SQLite histories carry the same report at the same attempt. Substituting the other history after opening the reader must fail. Other cases change the token, executable, derivation or output, supply a diagnostic or a mismatched page, or add an origin store override to the citation.

With the key restored, the fixture starts the evaluator against the open journal. A changed profile source must leave the cache empty. With the original profile the scan must reach the sole eligible positive beyond the first 64 rows. It passes 63 reports without an operation token, a malformed row and a diagnostic. The driver requires a warning for the malformed row, exactly one verified export, two cache metadata files and unchanged journal bytes.

The fixture checks the signed derivation and dependency on manual retry. It then records a failed producer exit and repeats the repair. The signed metadata and retained journal must survive the retry unchanged. This local check assumes a protected origin and cache. The {ref "scheduled-web-checks"}[scheduled web cases] exercise the worker's independent import.
