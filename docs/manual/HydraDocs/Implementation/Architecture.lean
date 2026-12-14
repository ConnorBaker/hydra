import HydraDocs.Diagrams.Local
import HydraDocs.Diagrams.Replicated
import HydraDocs.Diagrams.Scheduled
import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"
set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "System architecture" =>
%%%
tag := "system-architecture"
%%%

These deployments implement different parts of the {ref "hydra"}[jobset flow]. Each box links to a responsibility or an open obligation. The arrows describe the wiring in the named example. The {ref "protocols"}[session diagrams] specify the allowed message sequences.

:::table +header
* * Deployment
  * Evaluators
  * Builders
  * Shared decisions
* * {ref "local-system-map"}[One host]
  * One evaluator with two profiles
  * One local worker
  * SQLite registry and ledger
* * {ref "two-host-system-map"}[Workstation and worker]
  * One remote
  * On the evaluator’s host
  * SQLite registry and ledger on the workstation
* * {ref "scheduled-system-map"}[Three hosts]
  * Two remote
  * Two remote
  * Registry and ledger on the controller
* * {ref "replicated-system-map"}[Four K3s guests]
  * One evaluator with one SQLite journal
  * Two on separate hosts
  * PostgreSQL writer and two standbys
* * {ref "split-system-map"}[Four guests with separate evaluators]
  * Two evaluators with separate SQLite journals
  * Two on separate hosts
  * Same replication policy
:::

# How executors are found
%%%
tag := "executor-discovery"
htmlSplit := .never
%%%

A worker can evaluate, build or do both. Operators configure which workers can serve each request. A connection alone never enrolls a new worker. The direct gateway can use a local store or a configured backend. In the scheduled queue, three decisions determine where work runs.

* *Placement.* Evaluation enrollment and build policy supply alternatives for their respective phases. The planner can propose one of them. The {bpref "named-realization-eligibility-adapter"}[optional eligibility check] compares a build’s required system with the configured worker. Only the grant authority can commit capacity.
* *Routing.* Named consumers read routes at startup. They poll for {bpref "current-grant-discovery-interface"}[granted work] and check authority before launch. The {bpref "headless-named-realization-consumer"}[named build consumer] can resolve a hostname on each gRPC call. Its evaluation counterpart accepts IPv4 or `localhost`. A missing route can leave work waiting with capacity still charged.
* *Replacement.* A Kubernetes Service can route to a new Pod for an existing worker. The optional {ref "warm-worker-deployment"}[scaler] checks readiness and binds the Pod UID before the first claim. In the {ref "warm-worker-checks"}[replacement test], a new Pod can claim an unused grant after admission. Replacing the Pod alone leaves an unresolved claim charged.

An optional {bpref "executor-directory"}[directory] records an address and a worker lifetime for each enrolled role. The {bpref "executor-registration"}[registration protocol] compares the last observed revision, even when the address is unchanged. A {bpref "kubernetes-executor-refresh"}[Kubernetes observer] can refresh an enrolled builder’s Pod identity.

In the named queue, an {ref "executor-operator"}[operator] can enroll {bpref "fixed-executor-admission"}[configured endpoints] in a {bpref "postgres-executor-directory"}[shared directory]. The scheduler {bpref "named-executor-routes"}[filters offers] and rechecks the route before submission. Changing the directory leaves running consumers on their configured routes.

# One host
%%%
tag := "local-system-map"
htmlSplit := .never
%%%

{flow_chart HydraDocs.Local.diagram "One Linux host running the scheduled evaluator comparison"}

The {ref "local-hydra-deployment"}[supervisor] starts the web pair, one evaluator, one worker and three independent `hydra-scheduler` processes. Configuration fixes the routes. The numbers mark HTTP and gRPC ports on loopback.

* `reconcile` reads triggers and build requests from `registry.sqlite` and plans inline. It checks capacity in `ledger.sqlite`, which allows one evaluation slot and one build slot.
* `execute-evaluations` follows grants, starts the selected Iets or `nix-eval-jobs` profile and registers requested outputs as reports arrive. A build can enter the queue before evaluation ends.
* `execute-realizations` sends granted work to the worker. The evaluator and worker share the existing Nix daemon.

The UI shows the evaluator’s reported path when known. Follow the {ref "local-scheduled-comparison"}[scheduled comparison] to run `examples/evaluator-comparison/scheduled.json` and check the output in the store.

# Workstation and worker
%%%
tag := "two-host-system-map"
htmlSplit := .never
%%%

In the {ref "two-host-deployment"}[two-machine example], the UI and gateway listen on the workstation’s loopback interface. Three groups of gRPC calls cross the network.

:::table +header
* * Caller
  * Service
  * Exchange
* * Workstation
  * Evaluator on the worker, port 18060
  * Start evaluation and read reports.
* * Workstation
  * Builder on the worker, port 18070
  * Request a build and observe its result.
* * Builder
  * Launch authority on the workstation, port 18075
  * Claim the grant and record completion.
:::

The evaluator writes the derivation to the worker’s Nix store. The builder uses that same store. The {ref "check-jobset-commands"}[two-host test] checks that the workstation displays the output path while its store contains neither the derivation nor the output.

# Scheduling on three hosts
%%%
tag := "scheduled-system-map"
htmlSplit := .never
%%%

In the {ref "scheduled-host-competition"}[three-host check], the controller runs the site, gateway, scheduler commands and two worker authorities. Its SQLite registry holds triggers and build requests. A separate SQLite ledger records grants, launch claims and decisions.

{flow_chart HydraDocs.Scheduled.diagram "Arrows point from callers to the services, stores and local functions they use. Each remote host runs one evaluator, report journal, build worker and Nix daemon."}

The gateway registers triggers and reads results. The test runs three scheduler commands. For the first jobset, `reconcile` uses the inline planner shown above. For the second, it asks a HiGHS service on the controller for placements over gRPC. It submits each selection to the ledger. `execute-evaluations` and `execute-realizations` drive the remote services over gRPC. Each worker calls its authority on the controller to claim work and report completion.

The first jobset evaluates on A and builds on B. The second reverses the roles. Both evaluators create the same derivation locally before either build starts. The outputs stay on the workers. The test stops A’s worker. The second run still shows success, but its {bpref "scheduled-worker-result"}[worker result] disappears even though B holds the same path.

# Replicated gateways and databases
%%%
tag := "replicated-system-map"
htmlSplit := .never
%%%

Three K3s servers each host a PostgreSQL instance. The writer streams its write-ahead log (WAL) to two standbys and waits for one acknowledgement. Each standby host also runs a web Pod serving both jobsets and a {bpref "kubernetes-managed-builder-endpoints"}[managed builder] dedicated to one. Each jobset has its own database. Both share one evaluator and its SQLite journal on the fourth guest.

{flow_chart HydraDocs.Replicated.diagram "Control and replication paths before the replying frontend and the PostgreSQL writer go offline."}

Before starting each builder, the test copies its derivation closure from the evaluator host’s signed cache to the builder’s local Nix store.

The elected Envoy controller runs on the writer host. Its peer runs on the evaluator host. The two proxies carry browser requests through the {ref "kubernetes-helm-deployment"}[Helm release’s routes]. The {ref "check-concurrent-gateways"}[combined outage test] removes the answering frontend, then powers off the writer host with the reply unread. After promotion and controller takeover, retry through the same ingress returns the original run ID. The test keeps the evaluator disk and both builders.

# Two evaluators and two builders
%%%
tag := "split-system-map"
htmlSplit := .never
%%%

The {ref "check-split-evaluators"}[builder-loss test] gives each jobset its own evaluator. The specific host that runs the writer can vary. Three PostgreSQL members share one writer role. The test chooses a standby for the power cut.

:::table +header
* * Guest
  * Hydra role
  * Database
* * `kube1`
  * Builder A
  * PostgreSQL member
* * `kube2`
  * Evaluator for the jobset whose builder stays online
  * PostgreSQL member and a local SQLite report journal
* * `kube3`
  * Builder B
  * PostgreSQL member
* * `kube4`
  * Evaluator for the other jobset
  * Local SQLite report journal
:::

The {ref "kubernetes-helm-deployment"}[chart] uses `web.evaluator` by default. One jobset overrides it with `evaluatorRoute` and points to a second Helm release. Each builder fetches the derivation closure from its evaluator’s signed cache.

Before the cut, both builders must hold work while each evaluator still has an open report stream. One jobset finishes before the cut and its success must reappear by the test deadline. The lost builder’s claim stays charged until there is evidence of completion and release. The two evaluator journals serve different requests. Neither can take over the other’s history.
