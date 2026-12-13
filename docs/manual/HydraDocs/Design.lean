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
file := "Design"
htmlSplit := .never
%%%

Hydra derives work from jobset policies and explicit requests. Its denotation relates input histories to the histories each caller can observe.

Fix a policy $`P` and a history $`u` of commands and input changes. Let $`H_P(u)` be the service histories whose inputs are $`u` and whose evidence, effects and failures satisfy the contracts under $`P`. For a family of callers $`c`, $`\pi_c` retains the ordered stream of events visible to that family.

$$`\mathcal D_{P,c}(u)=\{\,\pi_c(h)\mid h\in H_P(u)\,\}`

Each caller sees a projection of the same stream. A grant for the {bpref "last-slot-history"}[last slot] may look valid to either of two callers. No legal history grants it to the second while the first still holds it.

This specification combines separate Lean models. The {bpref "web-jobset-publication"}[end-to-end correspondence] and {bpref "replicated-jobset-service"}[continued service after failure] remain open.

# Scope
%%%
tag := "design-questions"
%%%

## Caller observations
%%%
tag := "design-observations"
%%%

$`P` fixes authority, triggers, freshness, admissible evidence, resource limits, publication and delivery promises, and the failures covered. The evaluation and realization relations and the rules for accepting store objects are parameters of the model.

Observation types assume fixed policy and evidence. $`\mathcal P` denotes the powerset.

:::table +header
* * Responsibility
  * Domain
  * Result
* * {ref "design-standing"}[Outstanding requests]
  * Triggers and results
  * $`\mathcal P(\mathrm{Request})`
* * {ref "design-evaluation"}[Discovery]
  * $`\mathrm{Run}\times\mathrm{Name}`
  * Job, diagnostic, absent or unknown
* * {ref "design-realization"}[Realization]
  * Derivation and selection $`S`
  * $`\mathcal P(S\to\mathrm{Artifact})`
* * {ref "design-admission"}[Admission]
  * Work and allocation state
  * Grant or refusal
* * {ref "design-completion"}[Decision]
  * $`\mathrm{Id}\times\mathrm{Generation}`
  * Unknown, pending, succeeded, failed or cancelled
* * {ref "design-publication"}[Usability]
  * Roots and store view
  * Proposition
* * {bpref "dispatch-obligation"}[Pending deliveries]
  * Occurrences and acknowledgements
  * $`\mathcal P(\mathrm{Event})`
* * {ref "design-accounting"}[Usage]
  * Scope, window and events
  * Amount per resource
:::

An {tech}[input observation] carries an identity, effective inputs and provenance. Each {tech}[request generation] fixes a principal, intent and optional cutoffs for input and execution. {bpref "request-freshness-distinction"}[Input freshness] alone does not establish execution freshness.

## Evidence and demand

A {bpref "evidence-demand"}[demand] $`D` maps accepted facts $`E\subseteq F` to justified answers $`D(E)\subseteq A`.

$$`\mathrm{Demand}(F,A)=\mathcal P(F)\to\mathcal P(A)`

A continuation $`K:A\to\mathrm{Demand}(F,B)` selects the next demand from an earlier answer. Both stages use the same facts.

$$`(D\mathbin{\triangleright} K)(E)=\bigcup_{a\in D(E)}K(a)(E).`

{bpref "reuse-accepted-evidence"}[Supplying facts early] gives $`D_X(E)=D(X\cup E)`. {bpref "finite-support-monotonicity"}[Finite positive supports] imply monotonicity while the acceptance context stays fixed.

# When two answers belong together
%%%
tag := "design-together"
%%%

## Discovery and selection

At a given observation of invocation $`i`, $`R_i` maps segmented {tech}[job] names to accepted reports. $`C_i` contains the names with certified coverage. Reports carry jobs or diagnostics.

$$`L_i(n)=\begin{cases}
R_i(n)& n\in\operatorname{dom}R_i\\
\mathrm{absent}& n\in C_i\setminus\operatorname{dom}R_i\\
\mathrm{unknown}& \text{otherwise.}
\end{cases}`

A positive job report can enable {bpref "early-job-admission"}[early admission] while other names remain unknown. A terminal marker can arrive before all reports. {bpref "absence-requires-coverage"}[Absence needs coverage], and a {bpref "evaluation-replay-ablations"}[checkpoint] must retain enough evidence to recover it. When {bpref "shard-assembly-with-history"}[combining shards], each new answer and each covered omission needs a witness.

{bpref "evaluation-reuse"}[Discovery reuse] preserves the original citation. Equal effective inputs can belong to {bpref "input-does-not-identify-membership"}[different invocations].

## Realization and publication

For a citation $`(i,n)`, a chain of generated derivations $`p` and selected names $`S`, an {bpref "attributed-job-publication"}[attributed publication] of $`a:S\to\mathrm{Artifact}` at view $`v` requires exactly these witnesses.

1. Historical lookup returns source $`x` and job $`j` at $`(i,n)`.
2. One interpretation $`r` allowed for $`(x,j,E)` resolves $`p` from the job’s derivation to $`d` and satisfies $`r(d,s)=a(s)` for every $`s\in S`.
3. One {bpref "addressed-closure-certificate"}[certificate] $`B` satisfies $`\operatorname{range}(a)\subseteq B\subseteq\mathrm{accepted}_v`. Every address declared by a member of $`B` resolves in $`v` to a member of $`B`.

{bpref "restrict-realization-witness"}[Restriction] preserves the witness. Extending a selection requires checking all outputs together. Allowed pairs $`(a,b)` and $`(c,d)` need not admit the {bpref "mixed-output-counterexample"}[mixed pair] $`(a,d)`.

Fix the interpretation, derivation and destination view. Write $`\mathrm{Pub}(S)` when every output in $`S` is defined and usable there. Then {bpref "publication-establishes-usability"}[publication distributes over union].

$$`\mathrm{Pub}(S\cup T)\iff\mathrm{Pub}(S)\land\mathrm{Pub}(T).`

Two {bpref "receipt-handoff-session"}[receipts] can each match its request while the first root disappears before the second arrives. {bpref "joint-capture-transfer"}[Joint verification] needs one coherent view. {bpref "publication-retention-contract"}[Retention] requires a permitted route supplying *all* roots at each promised observation. The route may vary over time.

## Jobsets and subscribers

Under the {bpref "finite-jobset-verdict"}[finite all-required policy], success has support exactly when discovery is accounted for and every required selection is satisfied. A {bpref "aggregate-judgments"}[published release] must cover the exact declared inventory, exclude fatal diagnostics and supply one admissible answer per required job in a common destination view.

Standing policies map input changes to requests. At fixed policy, {bpref "standing-policy-reconciliation"}[outstanding requests] are active requests without a qualifying result. If publication is required, {bpref "standing-release"}[one invocation] must supply both the permitted source and the release. A later fatal report can {bpref "release-eligibility-across-cuts"}[invalidate the selection].

Shared work remains due while any {bpref "authorized-demand-withdrawal"}[reason] survives. For delivery events keyed by subscriber generation and occurrence,

$$`\mathrm{pending}=\mathrm{occurred}\setminus\mathrm{acknowledged}.`

One {bpref "standing-delivery-recovery"}[subscriber’s receipt] leaves the others’ obligations intact. Withdrawal alone gives no authority to stop active work.

# Recovery and substitution
%%%
tag := "design-recovery"
%%%

## Effects

Each configuration pairs the current state with the ordered results so far. A plan $`p` relates its starting and ending configurations by $`R_p`. For {bpref "plan-execution-refinement"}[consecutive plans] $`p,q`,

$$`(x,z)\in R_{p\,q}\iff\exists y.\;(x,y)\in R_p\land(y,z)\in R_q.`

Both plans must agree on the intermediate state and the entire ordered sequence of results.

## Admission and accounting

Each grant needs eligibility evidence and a feasible reservation. Let $`\mathrm{holds}` be the finite set of {bpref "scoped-reservation"}[held allocations] in the current state, including those awaiting launch. For every scoped resource $`r` with current bound $`\mathrm{limit}(r)`,

$$`\sum_{h\in\mathrm{holds}}\mathrm{charge}(h,r)\leq\mathrm{limit}(r).`

Two proposals can each fit the {bpref "last-slot-history"}[last slot]. Their grants must agree on one allocation history even when a reply is lost. Independent pools need no common queue. Releasing a hold requires {bpref "settlement-covers-pending-starts"}[evidence covering delayed starts] as well as active executions.

{ref "design-measurements"}[Measured usage] counts physical events. For finite sets and fixed CPU increments,

$$`C(A\cup B)+C(A\cap B)=C(A)+C(B).`

The {bpref "scoped-cpu-accounting"}[intersection] corrects double counting. Replay preserves event identity. Re-execution creates distinct events.

## Decisions and retries

A guarded commit requires both a {bpref "request-evidence-guard"}[policy-admitted proposal] and current authority for its claimant and assignment. A definitive refusal can justify failure before launch. An unconfirmed observation supplies no decision. {bpref "completion-preserves-decisions"}[Terminal outcomes persist] for a generation even when the {bpref "publication-without-retention"}[outputs disappear].

An {bpref "receipt-handoff-retry"}[interrupted exchange] can hide either a lost call or a committed effect. Recovery must preserve the identities, receipts and outstanding obligations the interface promises. A {ref "protocols"}[projected session] constrains messages. Its provider must justify the corresponding effects.

## Finite observations
%%%
tag := "design-traces"
%%%

Let $`\mathrm{Traces}_{I,c}(u)` be the finite prefixes visible to callers $`c` in runs of implementation $`I` on input $`u`. Take prefixes of the joint stream before projecting individual views. For every permitted $`c` and $`u`,

$$`\mathrm{Traces}_{I,c}(u)\subseteq\mathrm{Pref}(\mathcal D_{P,c}(u)).`

Here $`\mathrm{Pref}` takes finite prefixes. Equality gives equivalence for finite observations.

The {bpref "finite-backend-substitution"}[substitution theorem] lifts finite trace inclusion through a fixed synchronized client and observation map. Each finite public trace has a matching specification run. At every prefix, some prefix of that same run explains all callers’ views together.

Let $`S(u)` be the specification’s finite public traces. Each must extend to $`\pi_c(h)` for some $`h\in H_P(u)`. A check by {bpref "observation-key-soundness"}[input key] $`\kappa` accepts at $`u` any trace in some $`S(v)` with $`\kappa(v)=\kappa(u)`. It is sound for every implementation language exactly when

$$`\kappa(u)=\kappa(v)\implies S(v)\subseteq\mathrm{Pref}(\mathcal D_{P,c}(u)).`

A request number alone can {bpref "generation-swap"}[confuse two generations].

## Deriving a backend contract

Fix the input and policy. Let $`C_c` be the set of finite traces of a client representing callers $`c`. Write $`s` for the shared interface actions, $`p_c` for public events and $`\preceq` for the prefix relation. The {bpref "backend-contract"}[greatest safe prefix-closed backend language] is

$$`B_c=\{t\mid \forall x\in C_c,\;s(x)\preceq t\Rightarrow p_c(x)\in\mathrm{Pref}(\mathcal D_{P,c}(u))\}.`

A backend from a fixed state meets every configured client’s finite trace constraint exactly when its traces lie in $`\bigcap_c B_c`. Include callers that share authority in a joint client. {bpref "separate-charge-checks"}[Separate checks] can miss a violation.

A build and an import may give the {bpref "accepted-realization-substitution"}[same selected artifacts] under the same policy. A client observing provenance or cost can distinguish them. Earlier discovery can change admission even when final job lists agree.

## Progress

Even {bpref "trace-equivalence-allows-deadlock"}[equal finite traces] can conceal permanent blocking. A service promise must specify the failures, authority recovery, capacity opportunities and retry fairness it assumes. Under those conditions every maximal execution must meet the promised response or fulfillment condition. {bpref "scheduler-progress"}[Scheduler progress] and {bpref "backend-substitution"}[deployed substitution] require separate proofs.
