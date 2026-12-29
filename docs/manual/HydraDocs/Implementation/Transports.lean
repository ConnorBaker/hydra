import HydraWorkerRpcLaws.Grpc.Routes
import HydraTransportLaws.Grpc.Unary
import HydraTransportLaws.Proto.ProtoSchema.DecodeStrict
import VersoBlueprint
import VersoManual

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
  * In-process `libsqlite3` (`HydraSqlSQLiteFfi`) and `libpq` (`HydraSqlPostgresFfi`) pooled C-FFI clients (with explicit `Transaction` injection and `ServiceTarget`)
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

:::definition "native-grpc-endpoints" (parent := "service-transport") (lean := "Hydra.Transport.Grpc.AddressResolver, Hydra.Transport.Grpc.listenH2c, Hydra.Transport.Grpc.UnaryChannel")
Clients that open their own connections use literal IPs or system DNS, preserving the host and bracketing IPv6 in HTTP authority. One monotonic deadline covers resolution, TCP attempts, HTTP/2 handshake and call. TCP failure permits another address. After connection the client runs at most one action, closes on exit and leaves ambiguous replay to callers.

Trigger registry, evaluator journal reads and protected writes, scheduler and worker control share a fragmented unary receive loop whose step budget allows one per wire byte plus a completion check. `Endpoint.callBefore` sets an 8 MiB receive budget including handshake, HTTP/2 framing and control traffic; callers of `Endpoint.withConnectionBefore` choose whether to set a wire limit. Worker (`Hydra.Agent.Grpc.callOn`, `Hydra.Controller.WorkerDispatch.Client.onChannel`) and planner (`Hydra.Scheduler.Grpc.planOn`) callers can also reuse an h2c `UnaryChannel` one call at a time, supplying the HTTP authority and checking the whole response before selecting a payload.

Listeners bind numeric IPv4 or IPv6 addresses subject to application restrictions. All routes must preserve the intended authority and history.
:::

:::theorem "strict-field-projection" (parent := "service-transport") (uses := "native-grpc-endpoints") (lean := "Hydra.Transport.Proto.ProtoSchema.decodeStrict_fields, Hydra.Transport.Proto.ProtoSchema.MessageIso.interpret_strict, Hydra.Transport.Proto.ProtoSchema.MessageIso.decodeDense_eq")
For dense singular schemas, decoding once gives the same result, including the first error, as checking the wire and then decoding the original bytes. A successful strict pass retains the generic parser’s fields in order within the checked range. Interpreting those fields agrees with the generated decoder when that range covers every schema tag. Journal envelopes defer text checks until framing succeeds and distinguish an explicitly empty boundary from omission. The scheduler permits well-formed extensions; worker control does not. Neither equivalence implies canonical bytes or replaces nested message checks.
:::

:::theorem "unary-reply-observation" (parent := "service-transport") (uses := "native-grpc-endpoints, authority-call-retry") (lean := "Hydra.Transport.Grpc.oneRequest_session, Hydra.Transport.Grpc.unaryBody_decoded, Hydra.Transport.Grpc.unaryResult_answered")
On the server side, the adapter submits the complete batch of decoded messages to the {bpref "authority-call-retry"}[session receiver]. A sole message, even an empty payload, gives the original handler action with all its effects and errors, whereas zero or multiple messages return invalid argument without calling the handler (using buffered dispatch at half-close rather than substituting empty bytes).

On the client side, if the adapter returns OK, one decoder call on the full data buffer returns the exact payload with no remainder at the adapter’s IO boundaries under the supplied size limit, while a returned failure status requires absent data (distinguishing an empty message from absence). For an OK result, a projected exchange explains that payload exactly when the chosen relation permits it for the request; framing, routing and attribution to the actual service remain transport assumptions.
:::

:::theorem "grpc-method-lookup" (parent := "service-transport") (uses := "unary-reply-observation, worker-control-exchange") (lean := "Hydra.Transport.Grpc.Routes.Unique.resolves, Hydra.Agent.Grpc.Routes.direct_checked, Hydra.Agent.Grpc.Routes.checked_exchange")
The gRPC server selects the first matching `/service/method` path: distinct paths resolve each registered handler to its own path, whereas service `A/B` with method `C` shadows service `A` with method `B/C` if registered first. Health, optional footprint probes, ordinary or evidenced worker control, and optional activity reader routes have distinct paths in the checked compositions.

For a direct named worker with ordinary control, {bpref "grpc-worker-control"}[`WorkerRoute.Check`] is installed after Control and before the optional activity reader, preserving distinct paths and resolving to the worker’s pinned history and configured authority:

* A positive native check supplies the verified challenge and an accepted reply before the caller’s deadline.
* When the registered Check handler returns those bytes with OK status on a batch consisting solely of that challenge, the same events project from a completed service exchange matching the worker’s pin, claimant, history and scope.
* Matching bytes alone cannot rule out challenge replay, attribute the read to the current invocation, or establish worker acceptance.
:::

# Receipts and artifact bytes
%%%
tag := "transport-artifacts"
%%%

Nix can stage {ref "evaluator-input-staging-deployment"}[evaluator inputs] and fetch {ref "producer-cache-deployment"}[derivation closures] from a configured cache.

For {ref "named-delivery-deployment"}[retained outputs], {bpref "named-sender-delivery"}[`Reconcile`] carries the order, worker receipt and reply. When the receiver needs the closure, the sender publishes it to a separate cache. The {ref "scheduled-niks3-checks"}[niks3 example] uses an S3-compatible backend. The receiver checks the closure and records {ref "named-receipt-deployment"}[local retention].

The standalone `hydra-nar-transfer` tool packs and verifies NAR chunks. Its caller moves the files. See {ref "legacy-store-transfers"}[Rust Hydra transfers] separately.
