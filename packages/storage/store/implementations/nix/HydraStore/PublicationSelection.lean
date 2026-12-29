module

public import HydraStore.RealizationObservations
public import HydraStoreApi.Capabilities
public import HydraStore.PublicationEvidence
import HydraFoundation.Distinct
import HydraNixApi.Nix.Path
import Lean.Data.Json.Parser
import Lean.Data.Json.FromToJson.Basic
import HydraFoundation.Config

/-! Interpret a checked Nix transcript using one origin table of exact NAR
identities. A single terminal bundle supplies the selected outputs. A receiving
observation confirms the same artifacts and their reference closure. -/

namespace Hydra.Store.PublicationRefinement

open Capabilities PublicationEvidence

/-- Lift each reported path through one fixed Nix metadata table. Only the
exact origin identity of a documented derivation can be followed as one. -/
public def exactView (observed : Realization.Observations) (origin : Table) :
    RealizationView String String Artifact where
  outputs drv := (observed.interpretation drv).map fun named name =>
    (named name).bind (resolve origin)
  asDerivation artifact :=
    if resolve origin artifact.path = some artifact then observed.asDerivation artifact.path else none

/-- A selected answer comes from one terminal bundle in the checked transcript,
with exact NAR identities supplied by the origin capture. -/
public structure Selected (request : Request String String)
    (transcript : Realization.ChainObservation) (origin : Receipt) where
  private mk ::
  /-- The exact output identities and resolved terminal derivation. -/
  result : Selection request Artifact
  /-- The complete chain and every selected output succeed in the fixed view. -/
  checked : request.select (exactView transcript.observed origin.table) = some result
  /-- The selected derivation is the one supplied by the final build report. -/
  terminal : result.terminal = transcript.terminal.derivationPath
  /-- Each name and path occurs in that same build report. -/
  terminalOutputs : ∀ name, transcript.terminal.output? name.1 = some (result.output name).path
  /-- The origin capture used the transcript's configured store selector. -/
  originSelector : origin.selector = transcript.observed.client.store
  /-- The origin capture used the transcript's store namespace. -/
  originNamespace : origin.scope.storeDir = transcript.observed.storeDir

/-- Check the exact identities for the requested outputs. The origin capture
must also supply the identity of each generated derivation followed by the
chain. A name supplied only by an earlier report cannot fill a missing
selection in the terminal report. -/
public def select (request : Request String String) (transcript : Realization.ChainObservation)
    (origin : Receipt) : Option (Selected request transcript origin) := do
  if scope : origin.selector = transcript.observed.client.store ∧
      origin.scope.storeDir = transcript.observed.storeDir then
    match checked : request.select (exactView transcript.observed origin.table) with
    | none => none
    | some selected =>
      let paths := transcript.terminal.paths request.names.val.card
      if names : selected.terminal = transcript.terminal.derivationPath ∧
          ∀ name, ∀ included : name ∈ request.names,
            (paths.val.get name).map Prod.snd = some (selected.output ⟨name, included⟩).path then
        some ⟨selected, checked, names.1,
          fun name => by rw [← paths.property]; exact names.2 name.1 name.2, scope.1, scope.2⟩
      else none
  else none

/-- Compare every receiving row with its complete metadata at the origin.
The origin table may also include intermediate generated derivations and
their references, which the destination need not serve. -/
public def agreesOnRows (origin destination : Table) : Bool :=
  destination.toList.all fun (path, metadata) => decide (origin[path]? = some metadata)

/-- Compare the receiving capture with the expected destination scope and
selector, the complete selected root set, and the origin metadata. -/
public def checkDestination {request : Request String String}
    {transcript : Realization.ChainObservation} {origin : Receipt}
    (selected : Selected request transcript origin) (expected : Scope) (selector : String)
    (receiving : Receipt) : Bool :=
  receiving.scope.destination == expected.destination &&
    receiving.scope.observation == expected.observation &&
    receiving.scope.storeDir == expected.storeDir &&
    receiving.scope.storeDir == origin.scope.storeDir &&
    receiving.selector == selector &&
    decide (receiving.roots.toList.toFinset = selected.result.roots) &&
    agreesOnRows origin.table receiving.table

/-- The address observations in stock Nix build-trace information.
A named record and a bare output path carry different evidence. -/
public inductive TraceRow where
  /-- A derivation key and output name resolve to a reported path. -/
  | named (derivation name path : String)
  /-- A path enumerated independently of any name binding. -/
  | opaquePath (path : String)
  deriving DecidableEq

private def expand (dir : System.FilePath) (base : String) : Except String String := do
  let path := (dir / base).toString
  unless Nix.pathName? dir path == some base do throw "expected a build-trace store basename"
  return path

/-- Decode named bindings and opaque paths. Signatures, if present,
do not establish trust here. -/
public def readTrace (dir : System.FilePath) (text : String) : Except String (List TraceRow) := do
  let rows ← (← Lean.Json.parse text).getArr?
  rows.toList.mapM fun row =>
    Hydra.Config.decodeObj row fun obj =>
      match obj.get? "opaquePath", obj.get? "key", obj.get? "value" with
      | some path, none, none =>
        .opaquePath <$> Hydra.Config.Validate.ofExcept path.getStr?
      | none, some key, some value =>
        ((Prod.mk <$>
          Hydra.Config.Validate.ofExcept (Hydra.Config.decodeObj key fun kObj =>
            Prod.mk <$> Hydra.Config.field (α := String) kObj "drvPath" <*>
              Hydra.Config.field (α := String) kObj "outputName") <*>
          Hydra.Config.Validate.ofExcept (Hydra.Config.decodeObj value
            (Hydra.Config.field (α := String) · "outPath"))).andThen
          fun ((drvBase, outputName), outBase) =>
            Hydra.Config.Validate.ofExcept do
              return .named (← expand dir drvBase) outputName (← expand dir outBase))
      | _, _, _ => .fail "expected a named build trace or an opaque path"

variable {request : Request String String} {transcript : Realization.ChainObservation}
  {origin : Receipt}

/-- Keep one mapping per name even when paths coincide. Nix enumerates
the opaque output paths as a set. -/
public def Selected.traceRows (selected : Selected request transcript origin)
    (producer : String) (names : List String) (same : names.toFinset = request.names) :
    List TraceRow :=
  let child := selected.result.terminal
  let paths := names.attach.map fun n =>
    (n.val, (selected.result.output ⟨n.val, same ▸ List.mem_toFinset.mpr n.property⟩).path)
  .named request.root producer child ::
    (paths.map fun p => .named child p.1 p.2) ++
    (child :: paths.map Prod.snd).distinct.map TraceRow.opaquePath

/-- Compare the independent demand and selected artifacts to the
provider's mappings. Refuse a different resolved derivation key. -/
public def Selected.checkTrace (selected : Selected request transcript origin)
    (root producer : String) (names : List String) (rows : List TraceRow) : Bool :=
  if same : names.toFinset = request.names then
    decide (request.root = root ∧ request.chain = [producer] ∧
      rows.Perm (selected.traceRows producer names same))
  else false

/-- Ask for the producer and the nested demand in one offline query. -/
public def traceCommand (nix : System.FilePath) (target : Nix.Client)
    (root name : String) (names : List String) : IO.Process.SpawnArgs :=
  let producer := s!"{root}^{name}"
  let outputs := String.intercalate "," names
  { cmd := nix.toString
    args := #["--store", target.store, "--extra-experimental-features", "nix-command",
      "--offline", "--max-jobs", "0", "--option", "builders", "", "--option", "substitute", "false",
      "store", "build-trace", "info", "--json", "--", producer, s!"{producer}^{outputs}"] }

/-- Revisit both submitted installables together. Request builds and
substitution be disabled. Only the target's trace at query time is observed.
It may outlive the outputs and cannot identify a past command. -/
public def auditGenerated (nix : System.FilePath) (result : Realization.GeneratedResult)
    (selected : Selected request result.chain origin) : IO (List TraceRow) := do
  let root := result.producer.derivationPath
  let name := result.report.outputName
  let reply ← IO.Process.output (traceCommand nix result.producer.client root name result.requested)
  unless reply.exitCode == 0 do
    throw (IO.userError s!"Nix build-trace query exited with code {reply.exitCode}\n{reply.stderr}")
  let rows ← IO.ofExcept (readTrace result.producer.storeDir reply.stdout)
  unless selected.checkTrace root name result.requested rows do
    throw (IO.userError "build trace differs from the generated selection")
  return rows

end Hydra.Store.PublicationRefinement
