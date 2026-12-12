import HydraDocs.Deployment
import HydraDocs.Design
import HydraDocs.DistributionStudy
import HydraDocs.Implementation
import HydraDocs.Interfaces
import HydraDocs.Protocols
import HydraDocs.Publishing.SourcePages
import HydraDocs.Review
import HydraDocs.Roadmap
import HydraDocs.Terminology
import HydraDocs.Verification
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary

open Verso.Genre Manual
open Informal

#doc (Manual) "Hydra Denotational Design" =>
%%%
tag := "hydra"
%%%

Hydra coordinates discovery, realization, and publication of software artifacts. Its denotational design starts from what a caller can establish. The semantics give those observations mathematical meaning and laws for composing them. Interfaces state the observations each operation must supply. Protocols describe the legal exchanges that carry them, with global choreographies and local session types. Implementation correspondence relates concrete executions to those meanings and exchanges under a stated deployment and failure model.

Read a Blueprint entry’s status alongside its declaration panel. A complete entry has checked Lean declarations. The panel links their signatures and sources. Whether those declarations capture the intended guarantee and whether a running service meets the stated assumptions require separate review. A claim can remain open after all its prerequisites are complete. For example, the `job-output-to-store` argument describes what the adapters must establish. A block headed *Proof* can outline the work still to do. Check the claim’s own status before relying on it.

On Linux with flakes and a running Nix daemon, try one job from the checkout root.

```
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix run .#hydra -- ./examples/local/deployment.json
```

Open [local/hello](http://127.0.0.1:3000/jobset/local/hello) and choose *Evaluate jobset*. Refresh until the run and the `greeting` build both show `succeeded`. In the output directory shown on the page, run `cat greeting.txt` and expect `Hello from Hydra!`. Press Ctrl+C to stop Hydra. This example uses the local daemon directly and loses run status on restart. To try scheduling, follow {ref "local-scheduled-comparison"}[the queued comparison].

* {ref "completion-plan"}[Completion plan] gives the order of work and acceptance checks. {ref "status"}[Status and roadmap] tracks the checked design, runnable pieces and open proofs.
* {ref "local-hydra-deployment"}[Run Hydra as local services] gives the Linux bundle. {ref "local-evaluator-comparison"}[Compare two evaluators locally] runs the same greeting job with Iets and `nix-eval-jobs`. {ref "lean-web-deployment"}[Run the web app] gives the standalone gateway and jobset configuration.
* {ref "design"}[Request semantics] gives the design questions, mathematical models, and laws.
* {ref "interfaces"}[Interfaces] specifies what interchangeable components must supply.
* {ref "protocols"}[Protocols and sessions] gives the choreographies, endpoint types, and generated diagrams.
* {ref "implementations"}[Implementations] describes Lean orchestration, backend adapters, and choices such as placement and worker supervision.
* {ref "verification"}[Verification] records the tested NixOS executions and how to reproduce them.
* {ref "deployment"}[Deployment and failover] states the fault assumptions needed by deployments.
* {ref "design-review"}[Design review] documents current Hydra behavior and why it informs the design.
* {ref "distribution-study"}[Distributed evaluation and execution backends] compares sharding, profiling, and data movement in concrete backends.
* {ref "terminology"}[Terminology] links recurring concepts and Hydra vocabulary to their definitions.

{include 0 HydraDocs.Roadmap}

{include 0 HydraDocs.Design}
{include 0 HydraDocs.Interfaces}
{include 0 HydraDocs.Protocols}
{include 0 HydraDocs.Implementation}
{include 0 HydraDocs.Verification}
{include 0 HydraDocs.Deployment}
{include 0 HydraDocs.Review}

{include 0 HydraDocs.DistributionStudy}
{include 0 HydraDocs.Terminology}

# Blueprint index

Open *Dependency Graph* from the table of contents. The graph points from each prerequisite to the claim that uses it. Use the View menu to browse all claims, the group overview, or a single group. The group overview combines links across claims. Use an individual view to follow exact prerequisite edges. The separate *Blueprint Summary* page reports which claims have checked Lean declarations and which remain open.

{blueprint_graph (direction := LR) (pack := true)}
{blueprint_summary}
