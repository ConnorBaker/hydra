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

Hydra discovers jobs in Nix projects and builds selected outputs. A job can start before evaluation finishes. If a controller then fails, how can you tell which work ran and whether you can still fetch the result? {ref "component-guide"}[Follow a request across components] from the first trigger to the receiving store.

*Try one job.* On Linux with flakes and a running Nix daemon, run the {ref "local-hydra-deployment"}[launcher] as a regular user from the checkout root.

```
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix run .#hydra -- ./examples/local/deployment.json
```

Open [local/hello](http://127.0.0.1:3000/jobset/local/hello) and choose *Evaluate jobset*. Refresh until the run and the `greeting` build both show `succeeded`. Read `greeting.txt` in the displayed output directory and expect `Hello from Hydra!`. Press Ctrl+C to stop Hydra. This example uses the local daemon directly and loses run status on restart.

*Choose your next task.*

* *Compare evaluators.* Run {ref "local-evaluator-comparison"}[Iets and nix-eval-jobs] on the same input. Keep the configuration link for the {ref "local-scheduled-comparison"}[queued comparison], where the scheduler places evaluations and builds.
* *Choose an entry point.* Configure the {ref "lean-web-deployment"}[web app and jobsets] or {ref "headless-admission-deployment"}[queue a fixed build without the browser].
* *Replace a backend.* Start with a {ref "design-questions"}[caller’s question]. The {ref "design-semantics"}[semantics] define what the answer means and the {ref "design-laws"}[laws] say how answers combine. Check what the {ref "interfaces"}[interface] requires, how the {ref "protocols"}[protocol] coordinates participants and which {ref "implementations"}[Lean adapters] implement it.
* *Compare designs.* Trace the {ref "design"}[request model] back to the {ref "design-review"}[review of existing Hydra behavior] and the {ref "distribution-study"}[study of distributed backends]. Look up shared concepts in {ref "terminology"}[Terminology].
* *Check a guarantee.* Compare the {ref "deployment"}[deployment and failure assumptions] with the {ref "verification"}[reproducible tests]. The {ref "status"}[roadmap] identifies open obligations and the {ref "completion-plan"}[completion plan] gives acceptance checks.

*Read a Blueprint claim.* Check its own status, even if every prerequisite is complete. A *Proof* block can outline unfinished work. For a complete entry, follow the declaration panel to the checked Lean statements and their sources. Verify that they express the guarantee you need and that your deployment meets their assumptions.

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
