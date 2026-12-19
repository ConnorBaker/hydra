import HydraWorkerRpcLaws.Grpc.Routes
import HydraWorkerRpc.WorkerDispatch.Grpc
import HydraPlacementRpc.Grpc
import HydraTransportLaws.Grpc.Reply
import HydraTransport.Grpc.Routes
import HydraTransportLaws.Grpc.Routes
import VersoBlueprint
import VersoManual
import HydraPlacementRpcLaws.Grpc
import HydraWorkerRpcLaws.WorkerDispatch.Grpc

open Verso.Genre Manual
open Informal

set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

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

# Native gRPC
%%%
tag := "native-unary-transport"
%%%

:::group "service-transport"
Service transport
:::

:::definition "native-grpc-endpoints" (parent := "service-transport") (lean := "Hydra.Transport.Grpc.AddressResolver, Hydra.Transport.Grpc.systemResolve, Hydra.Transport.Grpc.Endpoint.authority, Hydra.Transport.Grpc.Endpoint.deadline, Hydra.Transport.Grpc.Endpoint.withConnectionBefore, Hydra.Transport.Grpc.Endpoint.callBefore, Hydra.Transport.Grpc.boundedUnaryResponse, Hydra.Transport.Grpc.listenH2c")
Clients that open their own connections use literal IPs or system DNS, preserving the host and bracketing IPv6 in HTTP authority. One monotonic deadline covers resolution, TCP attempts, HTTP/2 handshake and call. TCP failure permits another address. After connection the client runs at most one action, closes on exit and leaves ambiguous replay to callers.

Trigger registry, evaluator journal reads and protected writes, scheduler and worker control share a fragmented unary receive loop. Its step budget allows one per wire byte plus a completion check. `Endpoint.callBefore` sets an 8 MiB receive budget including handshake, HTTP/2 framing and control traffic. Callers of `Endpoint.withConnectionBefore` choose whether to set a wire limit. A {bpref "unary-reused-connection"}[caller-owned channel] uses the library’s receive loop.

Listeners bind numeric IPv4 or IPv6 addresses subject to application restrictions. All routes must preserve the intended authority and history.
:::

:::theorem "unary-request-cardinality" (parent := "service-transport") (uses := "native-grpc-endpoints, unary-request-session") (lean := "Hydra.Transport.Grpc.registerUnary, Hydra.Transport.Grpc.oneRequest, Hydra.Transport.Grpc.oneRequest_session, Hydra.Transport.Grpc.oneRequest_singleton, Hydra.Transport.Grpc.oneRequest_rejected, Hydra.Transport.Grpc.oneRequest_ok")
The adapter submits the complete batch of decoded messages to the {bpref "unary-request-session"}[session receiver]. A sole message, even an empty payload, gives the original handler action with all its effects and errors. Zero or multiple messages return invalid argument without calling the application handler.
:::

The pinned unary dispatcher substitutes empty bytes for an absent message and drops later messages. Hydra uses buffered dispatch at half-close to preserve the distinction. The {bpref "native-registration-handler"}[registry] installs this adapter on Register. Correct routing and complete frame decoding remain transport obligations.

:::theorem "unary-reply-observation" (parent := "service-transport") (uses := "native-grpc-endpoints, unary-reply-session") (lean := "Hydra.Transport.Grpc.unaryBody, Hydra.Transport.Grpc.unaryResult, Hydra.Transport.Grpc.Decoded, Hydra.Transport.Grpc.unaryBody_decoded, Hydra.Transport.Grpc.unaryResult_session, Hydra.Transport.Grpc.unaryResult_answered")
If the adapter returns OK, one decoder call on the full data buffer returns the exact payload with no remainder. This holds at the adapter’s IO boundaries with the supplied size limit. A returned failure status requires absent data. One empty message differs from absence.

For an OK result, a projected exchange explains that payload exactly when the chosen relation permits it for the request. The decoder’s framing contract and attribution to the actual service remain assumptions.
:::

:::definition "unary-reused-connection" (parent := "service-transport") (uses := "unary-reply-observation") (lean := "Hydra.Transport.Grpc.UnaryChannel, Hydra.Transport.Grpc.UnaryChannel.call, Hydra.Agent.Grpc.callOn, Hydra.Controller.WorkerDispatch.Client.onChannel, Hydra.Scheduler.Grpc.planOn")
Worker and planner callers can reuse an h2c connection one call at a time. The caller supplies the HTTP authority and owns the connection. Each call checks the whole response before selecting a payload.
:::

:::theorem "grpc-method-lookup" (parent := "service-transport") (uses := "unary-request-cardinality") (lean := "Hydra.Transport.Grpc.Routes.path, Hydra.Transport.Grpc.Routes.Unique, Hydra.Transport.Grpc.Routes.lookup, Hydra.Transport.Grpc.Routes.Unique.resolves, Hydra.Transport.Grpc.Routes.shadow, Hydra.Agent.Grpc.Routes.base, Hydra.Agent.Grpc.Routes.Probes, Hydra.Agent.Grpc.Routes.ordinary, Hydra.Agent.Grpc.Routes.evidenced, Hydra.Agent.Grpc.Routes.activities")
The pinned server selects the first matching `/service/method` path. With distinct paths, lookup returns each registered handler at its own path. Service `A/B` with method `C` shadows service `A` with method `B/C` if registered first.

Health, optional footprint probes and either worker control variant have distinct paths in the checked compositions. Each enabled probe resolves to its own guarded callback. Adding the optional activity reader preserves ordinary control lookup and resolves the new path to the scoped handler.
:::

:::theorem "worker-check-lookup" (parent := "service-transport") (uses := "grpc-method-lookup, worker-route-check-exchange") (lean := "Hydra.Agent.Grpc.Routes.Checks, Hydra.Agent.Grpc.Routes.direct_checked, Hydra.Agent.Grpc.Routes.CheckRan, Hydra.Agent.Grpc.Routes.checked_exchange")
For a direct named worker with ordinary control, install {bpref "worker-route-response"}[`WorkerRoute.Check`] after Control and before the optional activity reader. With or without the footprint probes, the paths remain distinct. Check resolves to the worker’s pinned history and configured authority. Control retains its handler.

A positive native check supplies the verified challenge and an accepted reply before the caller’s deadline. Suppose the registered Check handler returns those bytes with OK status and its first request message is that challenge. Its batch then consists of exactly that message. The same events project from a completed service exchange. The worker’s pin and claimant match the requested route and its authority read reports the requested history and scope.
:::

The listener must install this table and supply the request path. A receipt can recur if the same challenge is replayed. Matching bytes alone cannot attribute the read to the current invocation or establish that the worker can accept work.

# Receipts and artifact bytes
%%%
tag := "transport-artifacts"
%%%

Nix can stage {ref "evaluator-input-staging-deployment"}[evaluator inputs] and fetch {ref "producer-cache-deployment"}[derivation closures] from a configured cache.

For {ref "named-delivery-deployment"}[retained outputs], {bpref "named-delivery-echo"}[`Reconcile`] carries the order, worker receipt and reply. When the receiver needs the closure, the sender publishes it to a separate cache. The {ref "scheduled-niks3-checks"}[niks3 example] uses an S3-compatible backend. The receiver checks the closure and records {ref "named-receipt-deployment"}[local retention].

The standalone `hydra-nar-transfer` tool packs and verifies NAR chunks. Its caller moves the files. See {ref "legacy-store-transfers"}[Rust Hydra transfers] separately.
