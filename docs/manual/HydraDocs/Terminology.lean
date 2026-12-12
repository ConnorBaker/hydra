import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"

#doc (Manual) "Terminology" =>
%%%
tag := "terminology"
%%%

# Evidence and identity

* An {deftech}[input observation] records effective inputs with an identity and provenance. Several observations can have the same effective inputs. See the {bpref "discovery-observation"}[discovery model] and {bpref "evaluation-reuse"}[evidence reuse].
* An {deftech}[evaluation invocation] is one evaluation with its own report history. Two invocations can use the same {tech}[input observation] and report different jobs. See the {bpref "input-does-not-identify-membership"}[membership counterexample].
* The {deftech}[reference closure] of selected artifacts contains them and every artifact reachable by following references in one interpretation. A usability certificate must resolve every declared reference in the closure. See the {bpref "reference-closure"}[closure model] and the {bpref "addressed-closure-certificate"}[certificate for declared addresses].
* {deftech}[Publication] establishes that all selected outputs and their {tech}[reference closure] are usable together in one destination observation. See {bpref "resolved-store-observation"}[destination observations] and {bpref "store-retention-versus-closure"}[retention].
* A {deftech}[request generation] is the unit of completion. Reads, commits, and retries address a pair consisting of the request identity and its generation. See the {bpref "sequential-completion-history"}[completion model].
* An {deftech}[assignment] grants authority scoped to one pending {tech}[request generation] in the guarded workflow. A worker proposing the first terminal decision needs the current assignment. See {bpref "guarded-completion-history"}[guarded completion].
* A physical {deftech}[attempt] is one execution of work. Retried dispatch may cause another attempt for the same assignment. See the {bpref "dispatch-obligation"}[dispatch obligation] and {bpref "usage-conservation"}[usage accounting].
* An evaluator {tech}[attempt] identifies a possible run in the journal. The journal can record this identity before any producer starts.
* A {deftech}[prelaunch receipt] records the result of a {bpref "prelaunch-receipt"}[request to prevent an evaluator from starting]. Creation or exact replay confirms that the request won the race with ordinary admission. A preparation failure after admission can leave an {bpref "prelaunch-omissions"}[identical journal marker].

# Hydra vocabulary

* A {deftech}[job] is a named CI task. Evaluation reports its payload, which can include a derivation and named outputs. The {bpref "job-membership"}[historical membership model] uses the invocation and name to look up the reported payload and its source input observation.
* A {deftech}[jobset] is a named CI configuration for what to evaluate, how to select inputs, and when to request evaluation. Current Hydra scopes jobset names to a {tech}[project]. The {bpref "standing-evaluation-evidence"}[standing evaluation model] starts with a supplied policy and specifies which evidence discharges its requests.
* In current Hydra, a {deftech}[project] is a namespace for jobsets with shared administrative policy, such as ownership. The {bpref "configuration-edit-composition"}[configuration and authorization obligation] remains open.
