import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"

#doc (Manual) "Follow a request" =>
%%%
tag := "component-guide"
file := "Request"
%%%

Start with the observation your caller needs. The {ref "semantics"}[request semantics] explain what counts as evidence. The {ref "interfaces"}[contracts] say what a replacement must preserve. A {ref "protocols"}[choreography] describes a global exchange. Where available, its projections describe each participant’s session. Check the scope of each handler proof. Showing that deployed adapters {bpref "backend-substitution"}[preserve those observations together] remains open.

Try the {ref "local-scheduled-comparison"}[scheduled greeting] in a browser or the {ref "headless-admission-deployment"}[fixed headless build] with a pre-evaluated derivation. The {ref "external-realization-ingress"}[external submission API] is a proposal. The {ref "service-lifecycle"}[Rust and Perl services] have a separate deployment.

* *Which run did I request?* Keep the {tech}[project], {tech}[jobset], scoped trigger and submission across retries. The {bpref "scoped-jobset-registration"}[registration contract] and {ref "jobset-gateway-protocol"}[gateway sessions] explain why a {bpref "typed-gateway-registration"}[durable gateway] can confirm registration before execution. See the {ref "scheduled-web-checks"}[browser tests].
* *What did evaluation discover?* Keep the attempt, source and report position. The {ref "evaluation-journal-interface"}[journal] and {ref "remote-evaluation-protocol"}[page exchange] allow early selection. {bpref "absence-requires-coverage"}[Absence needs coverage]. Compare {ref "local-evaluator-comparison"}[Iets and nix-eval-jobs] on {ref "evaluator-comparison-check"}[matching snapshots].
* *What entered the queue?* For streamed evaluation, tie each {bpref "selection-registration-interface"}[named intent] to its accepted report. The {bpref "ordered-runtime-page"}[ordered session] tracks replies and callbacks up to a checkpoint. See {bpref "open-report-materialization"}[streaming registration] and the {ref "local-injected-checks"}[interrupted page tests].
* *Who may start?* A {ref "placement-snapshots"}[feasible plan] from a {ref "local-planner-deployment"}[planner] proposes work. Follow the {ref "reservation-grant-protocol"}[grant exchange] through {bpref "durable-queue-admission"}[reservation] and the {bpref "named-instance-claim"}[launch claim]. The {ref "warm-jobset-checks"}[cold worker test] separates those steps.
* *What finished?* Check the {ref "realization-interface"}[selected outputs] and the {ref "completion-interfaces"}[decision history] separately. Even after a {ref "worker-control-protocol"}[worker reply], releasing a {tech}[capacity hold] needs {bpref "worker-settlement-quiescence"}[quiescence evidence]. Compare {ref "sql-completion-adapter"}[SQL adapters] and {ref "kubernetes-failure-checks"}[failure tests].
* *How do I send one retained output?* In the paired SQLite setup, {ref "named-order-deployment"}[issue an order] for the exact run, segmented job name and output. Keep the local `.issuance` record. The order alone cannot establish {bpref "named-delivery-deployment-refinement"}[which job produced the output]. Provision the same trusted order at the worker and the independent receiver. Run the {ref "named-delivery-deployment"}[delivery command] on the worker. If a reply is lost, retry that order. The {bpref "named-delivery-session"}[sender] can recover a confirmation without another upload.
* *Can I fetch the result?* Specify the {ref "artifact-store-interface"}[destination and lifetime]. Two {ref "receipt-handoff"}[individual receipts] can reflect different times. To infer availability from the {bpref "joint-capture-transfer"}[joint check], establish that the captured rows describe one coherent store observation. The {bpref "job-output-to-store"}[link from the reported job to usable outputs] remains open. Follow {ref "named-receipt-deployment"}[receiver commands] and {ref "scheduled-receiver-checks"}[collection tests].
* *Who was notified?* Track each {bpref "notification-contract"}[subscriber obligation] independently. The {bpref "notification-reconciliation-runner"}[runner] and {bpref "notification-inbox-replay"}[inbox exchange] can establish acceptance. The {ref "local-injected-checks"}[inbox tests] exercise lost replies. Sending mail needs separate evidence and {bpref "notification-backend-refinement"}[backend recovery] remains open.
