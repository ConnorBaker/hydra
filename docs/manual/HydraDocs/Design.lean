import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"
set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Denotational design" =>
%%%
tag := "design"
%%%

An evaluator reports a {tech}[job] called `compiler` while it is still looking for other jobs. A client asks for two outputs, `out` and `dev`, at a receiving store. The worker finishes. The connection breaks before the client learns whether the receiver installed the result. What can the client safely do next?

A *denotation* gives a request its meaning in terms of the answers and effects a caller can observe. Start with the {ref "design-questions"}[caller’s question], find the evidence that {ref "design-together"}[makes the answers fit together], then test the design by {ref "design-recovery"}[losing a reply or replacing a backend].

This is a design example. The {ref "scheduled-cross-host-checks"}[cross-host checks] exercise parts of the workflow. Even the {bpref "web-jobset-publication"}[end-to-end proof for one selected output] remains open.

# Scope
%%%
tag := "design-questions"
%%%

## Caller observations
%%%
tag := "design-observations"
%%%

The client needs the compiler executable and the development files that go with it. A successful answer must identify the job at this revision, supply a compatible pair from one realization and establish that both outputs and their dependencies are usable together at the requested destination. If the client needs them through tomorrow’s tests, the request must also specify how long protection lasts.

These questions have different answers even for one run.

* *Can work start?* A positive report can support {bpref "early-job-admission"}[admission of one selected output] while evaluation is open. Admitting two builds separately would leave the compatibility of their results to prove. The scheduler still needs authorization, usable inputs, an eligible worker and capacity.
* *Did the run succeed?* The {ref "design-completion"}[request policy] determines which evidence justifies a decision. An early report for `compiler` leaves the outcome of the rest of the jobset open.
* *Can I use the result now?* A recorded success can survive {bpref "publication-without-retention"}[loss of the outputs]. The answer needs current evidence or a guarantee covering this use.

Nix determines how inputs evaluate, which derivations can supply the requested artifacts and what constitutes a valid store object. Hydra must preserve the evidence linking those observations across controllers, local or remote workers and stores.

## Which differences can a caller detect?

Imagine one evaluator sends `compiler` on the first page and another sends it on the second. After receiving both pages, a caller asking only for the job at that name may see the same answer. A scheduler deciding what to do after page one can distinguish them. Waiting for the final job list would hide precisely the difference that makes early execution useful.

Two representations are *observationally equivalent* for an interface when substituting one for the other preserves the observations available to every permitted client of that interface. Include what clients can do next. For example, two readers can show the same jobs even though one has received a terminal marker and is waiting for a missing report. Deliver the missing report to both. Only the reader with the marker and sufficient coverage can now establish that an unreported job is absent. This {bpref "evaluation-replay-ablations"}[counterexample] explains why a recovery checkpoint must retain more than the visible job list.

The same distinction matters for timing. A reader can observe `compiler` before the caller receives a reply to its Start request. An {bpref "evaluation-report-before-start-reply"}[admission reply] may still describe the original successful begin. A later begin that sees the protected history behind the report must observe the existing binding if it succeeds. Reply order alone cannot tell the cases apart.

# When two answers belong together
%%%
tag := "design-together"
%%%

## Delay the choice of realization

Suppose two allowed realizations yield the pairs `(out₁, dev₁)` and `(out₂, dev₂)`. Choosing the fastest successful answer independently for each name could give `(out₁, dev₂)`. Neither realization supplied it. The {bpref "mixed-output-counterexample"}[mixed pair] explains why keeping only the alternatives for each name loses information.

Keep the pairing until the client’s full selection is known. In a variant where the client initially asks only for `out`, either first component may be admissible. If it later asks for the matching `dev` while retaining `out₁`, check whether an allowed realization supplies *both* that earlier answer and the added output. The {bpref "restrict-realization-witness"}[restriction law] explains why reducing a selection is easier than extending one.

## Compose the evidence

Now fix one realization and one observation of the receiving store. Under those two shared assumptions the {bpref "publication-establishes-usability"}[publication law] gives a useful equation.

```
published({out, dev})  ↔  published({out}) and published({dev})
```

Derive the receiver’s check from the right side. Look up each requested name in the same bundle. Follow its references in the same destination view and require every reachable artifact to be usable there. Both sides require exactly the union of those closures, so the receiver can check a shared dependency once. This argument works before we choose how to transfer any bytes.

Drop the common view. The receiver has only `out` on Monday and only `dev` on Tuesday. Each transfer succeeds, yet {bpref "named-output-set-transfer"}[neither observation supplies the pair]. Each {bpref "receipt-handoff-session"}[single-output acknowledgement] can match its subject and reference. Neither establishes simultaneous use.

For the stronger question the {bpref "joint-observation-exchange"}[joint exchange] carries the entire selection. The caller retains the mapping from names to artifacts and checks the proposed certificate against the requested destination and roots. The {bpref "joint-capture-transfer"}[receiving check] also compares dependencies with the origin. Even matching labels on two receipts cannot establish that the receiver had both closures at once. The provider must justify that common observation.

## Decide what must be coordinated

The shared observation is essential. A store might expose a coherent snapshot. Another route is to keep each closure protected over overlapping intervals and establish that its contents and references remained stable. Separate clients that need only one output apiece can proceed independently.

The same test applies to admission. Suppose `compiler` and another job compete for the last slot. Either grant is legal alone. {bpref "last-slot-history"}[No shared history] can justify both at once. The grant authority must coordinate the claims on that slot, including claims whose replies were lost. This creates no requirement to put independent worker pools in one global queue.

# Recovery and substitution
%%%
tag := "design-recovery"
%%%

## Lose the receipt

Consider one step in the transfer of `compiler`. The receiver is asked to protect `out`. The caller sees a request followed by a broken connection. The same {bpref "receipt-handoff-retry"}[interrupted exchange] is possible just before the receiver installs the binding and just afterwards. Treating silence as success fails in the first case. Treating it as proof that nothing changed fails in the second.

Retry the same request against the same authority. If the receiver retained the binding, the retry can recover its reference. With that reference the caller can ask for a current observation. An old reply may still match the request after availability has changed. Before promising the pair, check the joint evidence again. Before releasing the worker’s protection, establish the receiving guarantee required by the caller.

A replacement controller also needs to look up the {bpref "request-evidence-guard"}[decision] for the original {tech}[request generation]. All competing decisions for that generation must agree with one authoritative history. Recording failure on a timeout could turn a pending request into a permanent failure, even when the assignment check passes.

A choreography makes the shared request and reply explicit. A projected session constrains what a participant can send or accept. The receiver still needs a way to substantiate its answer. To check the boundary, follow the {bpref "named-receipt-recovery"}[single-output receiver] through a lost reply, then try the same operation after the binding has been released.

## Reuse a result without changing the question

A {ref "design-standing"}[standing policy] determines which changes trigger new work, how fresh a result must be and who must receive it. Suppose a second trigger asks for the same compiler. Which work can Hydra avoid?

The {bpref "reuse-accepted-evidence"}[reuse laws] let a caller supply accepted facts in two batches or as their union. Supplying the facts before composing discovery with realization gives the same remaining demand as supplying them to both stages. The stages must still agree on the {bpref "compose-finite-evidence"}[intermediate job].

First check that the earlier facts are admissible for this request. A matching specification, effective input and evaluation context can permit {bpref "evaluation-reuse"}[reuse of discovery] with the original citation. Keep that citation. Even identical input observations can belong to {bpref "input-does-not-identify-membership"}[distinct invocation histories]. A policy requiring a {bpref "request-freshness-distinction"}[new execution] may still require a new build.

## Change the backend

Try substituting an import for a local build. If each qualifies under the same policy and supplies the same selected artifacts, the {bpref "accepted-realization-substitution"}[set of selected answers] is unchanged. A caller asking who built them can distinguish the two. A matching path alone can hide {bpref "same-address-insufficient"}[a stale trusted observation and a fresh untrusted one].

When several answers are allowed, a replacement can *refine* the specification by choosing among them. Show that every visible history it produces is permitted, including the answers to retries. The {bpref "finite-backend-substitution"}[finite substitution result] explains how such a comparison carries through a client. Even {bpref "trace-equivalence-allows-deadlock"}[equal finite traces] can hide a request that will never receive a reply. A promise of eventual service also needs a {ref "design-progress"}[progress argument].

Choose an external check that could expose a difference. For compatibility with {ref "design-review"}[Rust and Perl Hydra], ask both systems for the compiler job at the original invocation after a newer run has finished. If the promise also covers cost, state the {ref "design-measurements"}[measurements] and {ref "design-accounting"}[accounting rules] for reused work.

Use {ref "semantics"}[Request semantics] to find the exact law for the observation you need. The {ref "component-guide"}[component guide] connects those laws to interfaces, sessions, adapters and tests. The {ref "roadmap-workflow"}[end-to-end workflow] identifies the remaining proof obligations.
