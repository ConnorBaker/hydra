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

You choose *Evaluate jobset* on `demo/main`. The browser loses the reply. Did Hydra register the run? The {ref "scheduled-cross-host-checks"}[gated cross-host test] drops the redirect after registration, then restarts the web service.

*Recover the run*

With durable registration, replay the original form submission to the same project and jobset, including the hidden `triggerId`. A fresh form can carry a different token. If registration committed, an exact retry against the same {bpref "scoped-jobset-registration"}[registry history] recovers the original run. Otherwise the retry can register it for the first time. Keep the run ID from the {ref "jobset-gateway-protocol"}[registration confirmation]. The page can already show a newer run. Registration alone says nothing about build success.

On scheduled jobsets, {bpref "scheduled-linked-restart"}[*Request restart as a new run*] asks for a separate run linked to its parent. Use the original submission to recover a lost reply.

The {ref "lean-web-deployment"}[in-memory gateway] joins an active run but ignores the token. Once local observation ends, resubmitting the form can start another run while earlier work continues.

*Follow one output*

The evaluator reports a job while its sibling is still waiting. The queue {bpref "open-report-materialization"}[registers the selection] of `dev` against that report. Keep the exact name. `["early.job"]` and `["early","job"]` identify different jobs.

A plan proposes work. The scheduler must {bpref "durable-queue-admission"}[reserve capacity] and the worker must claim the launch. With a separate build slot, `dev` can finish before evaluation ends. If evaluation holds the only slot, the build waits. Release requires evidence that {bpref "worker-settlement-quiescence"}[active work has stopped] and {bpref "settlement-covers-pending-starts"}[no delayed start can still use it].

The evaluator can leave the path unknown. With {bpref "scheduled-result-reader"}[worker inspection] enabled, the page may show the realized path. The path alone gives no {bpref "store-retention-versus-closure"}[guarantee that the output survives garbage collection].

*Send a retained output*

Delivery is a separate operator action. The {ref "scheduled-niks3-checks"}[opt-in niks3 test] sends the first retained `dev` from the original run. By then a newer run has finished. Use the original trigger, run ID, job segments and worker retention evidence to {ref "named-order-deployment"}[issue an order]. Keep the local `.issuance` record. The order alone cannot establish which job produced the output.

Provision that order at the worker and receiver. Run the {ref "named-delivery-deployment"}[delivery command] on the worker and {bpref "named-delivery-session"}[retry the same order] if the reply is lost. At the destination, {ref "named-receipt-deployment"}[recheck the receiving receipt]. The {ref "scheduled-receiver-checks"}[collection test] shows why readable bytes alone cannot establish ongoing protection.
