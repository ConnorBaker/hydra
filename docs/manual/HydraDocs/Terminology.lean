import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"

#doc (Manual) "Terminology" =>
%%%
tag := "terminology"
%%%

A job name identifies a task within an evaluation. To recover a decision, look up the request generation. To find who may still act, check the assignment. See {ref "hydra-vocabulary"}[Hydra vocabulary] for projects, jobsets and jobs.

# Evidence and identity

## Which evaluation reported the job?

* An {deftech}[input observation] records effective inputs with an identity and provenance. Several observations can have the same effective inputs. See the {bpref "discovery-observation"}[discovery model] and {bpref "evaluation-reuse"}[evidence reuse].
* An {deftech}[evaluation invocation] is one evaluation with its own report history. Two invocations can use the same {tech}[input observation] and report different jobs. See the {bpref "input-does-not-identify-membership"}[membership counterexample].
* An {deftech}[evaluator attempt] names a possible run in the {bpref "durable-evaluation-journal"}[evaluation journal]. The journal can record this identity before any physical {tech}[attempt] starts.
* A {deftech}[prelaunch receipt] records the result of a {bpref "prelaunch-receipt"}[request to prevent an evaluator from starting]. Creation or exact replay confirms that the request won the race with ordinary admission. A preparation failure after admission can leave an {bpref "prelaunch-omissions"}[identical journal marker].

## Which work may a worker perform?

* A {deftech}[request generation] is the unit of completion. Reads, commits, and retries address a pair consisting of the request identity and its generation. See the {bpref "sequential-completion-history"}[completion model].
* An {deftech}[assignment] grants authority scoped to one pending {tech}[request generation] in the guarded workflow. A worker proposing the first terminal decision needs the current assignment. See {bpref "guarded-completion-history"}[guarded completion].
* A {deftech}[grant receipt] records the result of one assignment comparison. An {bpref "grant-receipt-replay"}[exact replay] can recover an earlier result after the assignment changes.
* A {deftech}[capacity hold] counts a grant against the available pool. The {bpref "unit-reserved-completion-store"}[reservation interface] can keep a hold after a terminal decision until settlement releases it.
* A {deftech}[dispatch] identifies the work and the authority to act on it. Check the {bpref "current-dispatch-recovery"}[current dispatch] before acting on a recovered grant.
* A physical {deftech}[attempt] is one execution of work. Retried dispatch may cause another attempt for the same assignment. See the {bpref "dispatch-obligation"}[dispatch obligation] and {bpref "usage-conservation"}[usage accounting].

## Where can I use an output?

* The {deftech}[reference closure] of selected artifacts contains them and every artifact reachable by following references in one interpretation. A usability certificate must resolve every declared reference in the closure. See the {bpref "reference-closure"}[closure model] and the {bpref "addressed-closure-certificate"}[certificate for declared addresses].
* {deftech}[Publication] establishes that all selected outputs and their {tech}[reference closure] are usable together in one destination observation. See {bpref "resolved-store-observation"}[destination observations] and {bpref "store-retention-versus-closure"}[retention].
* {deftech}[Retention] requires the selected artifacts to remain usable at each promised observation. A {bpref "completion-without-publication"}[past success] alone cannot establish current availability. See the {ref "artifact-store-interface"}[store interface].

# Hydra vocabulary
%%%
tag := "hydra-vocabulary"
%%%

* A {deftech}[job] is a named CI task. Evaluation reports its payload, which can include a derivation and named outputs. The {bpref "job-membership"}[historical membership model] uses the invocation and name to look up the reported payload and its source input observation.
* A {deftech}[jobset] is a named CI configuration for what to evaluate, how to select inputs, and when to request evaluation. Current Hydra scopes jobset names to a {tech}[project]. The {bpref "standing-evaluation-evidence"}[standing evaluation model] starts with a supplied policy and specifies which evidence discharges its requests.
* In current Hydra, a {deftech}[project] is a namespace for jobsets with shared administrative policy, such as ownership. The {bpref "configuration-edit-composition"}[configuration and authorization obligation] remains open.
