import HydraDocs.Background
import HydraDocs.Deployment
import HydraDocs.Design
import HydraDocs.DistributionStudy
import HydraDocs.Guide
import HydraDocs.Implementation
import HydraDocs.Interfaces
import HydraDocs.Protocols
import HydraDocs.Publishing.SourcePages
import HydraDocs.Review
import HydraDocs.Roadmap
import HydraDocs.Semantics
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

Hydra discovers jobs in Nix projects and builds selected outputs. A job can start before evaluation finishes. If a controller then fails, how can you tell which work ran and whether you can still fetch the result? {ref "component-guide"}[Follow a request across components] from the first trigger to the receiving store.

*Try one job.* On Linux with flakes and a running Nix daemon, run the {ref "local-hydra-deployment"}[launcher] as a regular user from the checkout root.

```
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix run .#hydra -- ./examples/local/deployment.json
```

Open [local/hello](http://127.0.0.1:3000/jobset/local/hello) and choose *Evaluate jobset*. Refresh until the run and the `greeting` build both show `succeeded`. Read `greeting.txt` in the displayed output directory and expect `Hello from Hydra!`. Press Ctrl+C to stop Hydra. This example uses the local daemon directly and loses run status on restart.

*Choose your next task.*

* *Compare evaluators.* Run {ref "local-evaluator-comparison"}[Iets and nix-eval-jobs] on the same input, then reuse the configuration link for the {ref "local-scheduled-comparison"}[queued comparison]. The {ref "remote-evaluator-deployment"}[jobset profile] picks the evaluator program. The scheduler can choose among {ref "evaluation-alternatives"}[services running that profile].
* *Change placement.* Try the {ref "local-planner-deployment"}[reference or HiGHS planner]. Choose {ref "placement-evidence-deployment"}[scheduling inputs] based on the measurements you have.
* *Choose an entry point.* Configure the {ref "lean-web-deployment"}[web app and jobsets] or {ref "headless-admission-deployment"}[queue a fixed build without the browser].
* *Replace a backend.* Follow the {ref "contracts"}[contracts] from the caller’s question to the exchanges a new {ref "implementations"}[adapter] must support.
* *Check a guarantee.* Compare the {ref "deployment"}[deployment and failure assumptions] with the {ref "verification"}[reproducible tests]. Use the {ref "blueprint-index"}[Blueprint index] to inspect a proof. The {ref "status"}[roadmap] identifies open obligations and the {ref "completion-plan"}[completion plan] gives acceptance checks.

{include 0 HydraDocs.Guide}
{include 0 HydraDocs.Deployment}

# Contracts
%%%
tag := "contracts"
%%%

A worker finishes, but the controller loses the reply. Can the caller retry safely, and are the outputs still available?

* Follow a compiler build in {ref "design"}[Denotational design] to identify what the caller can observe after the interruption.
* Use {ref "semantics"}[Request semantics] to check which {ref "design-laws"}[laws] let you combine separate observations into one answer.
* Consult {ref "interfaces"}[Interfaces] for the operations a replacement backend must preserve, including what a retry can recover.
* Trace the messages in {ref "protocols"}[Protocols and sessions] to see what each participant can learn from the exchange.

{include 2 HydraDocs.Design}
{include 2 HydraDocs.Semantics}
{include 2 HydraDocs.Interfaces}
{include 2 HydraDocs.Protocols}

{include 0 HydraDocs.Implementation}
{include 0 HydraDocs.Verification}
{include 0 HydraDocs.Roadmap}

# Reference
%%%
tag := "reference"
%%%

Look up a term in the {ref "terminology"}[glossary]. To trace a design choice, compare the {ref "design-review"}[review of existing Hydra behavior] with the {ref "distribution-study"}[study of distributed backends]. For restart and transfer behavior, see {ref "service-store-background"}[Service and store background]. To check the evidence behind a particular claim, use the {ref "blueprint-index"}[Blueprint index].

{include 2 HydraDocs.Terminology}
{include 2 HydraDocs.Review}
{include 2 HydraDocs.DistributionStudy}
{include 2 HydraDocs.Background}

## Blueprint index
%%%
tag := "blueprint-index"
%%%

Open *Dependency Graph* from the table of contents. Each arrow points from a prerequisite to a claim that uses it. A group can span chapters. For example, *Job to publication* connects the {ref "roadmap-workflow"}[workflow] to the {ref "nix-store-adapter"}[Nix store adapter].

Use *Full Graph* to trace dependencies across groups. Selecting a single group shows only its internal dependencies. *Group View* summarizes links between groups, averages the colors of their members and hides individual warning markers.

*Blueprint Summary* reports which claims have checked Lean declarations and which remain open. Check a claim’s own status even if every prerequisite is complete. A *Proof* block can outline unfinished work. Expand *Lean* below a claim to inspect its declarations and follow links to their sources. Verify that they express the guarantee you need and that your deployment meets their assumptions.

{blueprint_graph (direction := LR) (pack := true)}
{blueprint_summary}
