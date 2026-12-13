import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"

#doc (Manual) "Transports" =>
%%%
tag := "transport-implementations"
%%%

The {ref "lean-web-deployment"}[local web app] starts the site and gateway. By default the gateway coordinates work in process and uses the Nix daemon.

:::table +header
* * Boundary
  * Transport
  * What crosses it
* * {ref "jobset-gateway-protocol"}[Web site to gateway]
  * HTTP with JSON on loopback
  * Jobset queries, triggers and run observations
* * {ref "one-shot-controller"}[One-shot roles]
  * Lean calls within the controller or JSON on standard input and output for `hydra-run`
  * Reports, admissions and realization results
* * {ref "lean-grpc-endpoints"}[Lean service RPCs]
  * Unary Protobuf messages over native Lean gRPC on cleartext HTTP/2
  * Registration, evaluation, report pages, planning, worker control and measurements
* * {ref "iets-evaluator-adapter"}[Evaluators]
  * `iets` or `nix-eval-jobs` subprocess
  * JSON Lines with jobs and diagnostics
* * {ref "highs-placement-deployment"}[External planner]
  * HiGHS subprocess
  * Model and solution files. Lean checks the candidate.
* * {ref "sql-completion-adapter"}[Database clients]
  * `sqlite3` or `psql`
  * Grant and completion queries and transactions
* * {ref "nix-store-adapter"}[Store clients]
  * `nix` and `nix-store` with a store selector
  * Build requests, queries and closure copies
* * {ref "nix-grpc-store-deployment"}[Remote Nix store]
  * Optional `nix-grpc-store` plugin and server
  * Store operations over `grpc://` using the Linux web or worker variants
:::

# Receipts and artifact bytes
%%%
tag := "transport-artifacts"
%%%

Nix can stage {ref "evaluator-input-staging-deployment"}[evaluator inputs] and fetch {ref "producer-cache-deployment"}[derivation closures] from a configured cache.

For {ref "named-delivery-deployment"}[retained outputs], {bpref "named-delivery-echo"}[`Reconcile`] carries the order, worker receipt and reply. When the receiver needs the closure, the sender publishes it to a separate cache. The {ref "scheduled-niks3-checks"}[niks3 example] uses an S3-compatible backend. The receiver checks the closure and records {ref "named-receipt-deployment"}[local retention].

The standalone `hydra-nar-transfer` tool packs and verifies NAR chunks. Its caller moves the files. See {ref "legacy-store-transfers"}[Rust Hydra transfers] separately.
