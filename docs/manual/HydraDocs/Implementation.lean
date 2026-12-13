import HydraDocs.Implementation.Controllers
import HydraDocs.Implementation.Evaluation
import HydraDocs.Implementation.Placement
import HydraDocs.Implementation.Completion
import HydraDocs.Implementation.Workers
import HydraDocs.Implementation.Stores
import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"
set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Implementations" =>
%%%
tag := "implementations"
%%%

Lean coordinates evaluation, admission and execution. Adapters call evaluators, Nix and databases. The {ref "backend-conformance"}[conformance criteria] describe what each adapter must preserve. Start with the {ref "component-guide"}[component guide] to follow one request through these adapters.

{include 0 HydraDocs.Implementation.Controllers}

{include 0 HydraDocs.Implementation.Evaluation}

{include 0 HydraDocs.Implementation.Placement}

{include 0 HydraDocs.Implementation.Completion}

{include 0 HydraDocs.Implementation.Workers}

{include 0 HydraDocs.Implementation.Stores}
