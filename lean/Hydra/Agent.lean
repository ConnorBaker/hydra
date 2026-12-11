module

public import Hydra.Evaluator.DerivationEvidence
public import Hydra.Store.DerivationReplica
public import Hydra.Store.Realization

/-! A realization agent for one named output of an admitted job. The external
Nix store validates and builds the derivation. The returned bundle records
the checked output observation for that build's store.
-/

namespace Hydra.Agent

open Hydra.Evaluator Hydra.Store

private def runNix (nix : System.FilePath) (client : Nix.Client) (args : Array String) : IO String := do
  let result ← IO.Process.output {
    cmd := nix.toString
    args := #["--store", client.store, "--extra-experimental-features", "nix-command"] ++ args
  }
  unless result.exitCode == 0 do
    let command := args[0]?.getD "command"
    throw (IO.userError s!"Nix {command} exited with code {result.exitCode}\n{result.stderr}")
  return result.stdout

private def select (storeDir : System.FilePath) (job : Iets.Job) (output : String) :
    IO (DerivationEvidence.Request storeDir job output) :=
  IO.ofExcept ((DerivationEvidence.request storeDir job output).mapError IO.userError)

/-- A checked derivation observation from the given client and selected request. -/
public structure ObservedDerivation (client : Nix.Client)
    {storeDir : System.FilePath} {job : Iets.Job} {output : String}
    (selected : DerivationEvidence.Request storeDir job output) where
  private mk ::
  /-- The exact original document, for checked historical replay. -/
  json : String
  /-- The decoded graph returned by the client's query. -/
  document : DerivationJson.Document
  /-- The exact derivation and named output checked against that graph. -/
  observation : DerivationEvidence.Observation selected document

private def interpretDerivation (client : Nix.Client)
    {storeDir : System.FilePath} {job : Iets.Job} {output : String}
    (selected : DerivationEvidence.Request storeDir job output) (json : String) :
    Except String (ObservedDerivation client selected) := do
  let document ← (DerivationJson.parse json).mapError reprStr
  let observed ← DerivationEvidence.observe selected document
  return ⟨json, document, observed⟩

/-- Query the provisioned store using the exact reported derivation and check its
document against the originally selected output. -/
public def observeDerivation (nix : System.FilePath) (client : Nix.Client)
    {storeDir : System.FilePath} {job : Iets.Job} {output : String}
    (selected : DerivationEvidence.Request storeDir job output) :
    IO (ObservedDerivation client selected) := do
  let json ← runNix nix client #["derivation", "show", "--", job.drvPath]
  IO.ofExcept (interpretDerivation client selected json)

/-- Observe the system recorded for the selected derivation in its origin store.
The evaluator's report and the derivation document must both declare the selected output. -/
public def requiredSystem (nix : System.FilePath) (origin : Nix.Client) (storeDir : System.FilePath)
    (job : Iets.Job) (output : String) : IO String := do
  let selected ← select storeDir job output
  let observed ← observeDerivation nix origin selected
  return observed.observation.derivation.system

private def interpretSelected (client : Nix.Client) (storeDir : System.FilePath)
    (document : DerivationJson.Document) (job : Iets.Job) (output : String)
    (reportedPath : Option String) (build : String) : Except String Realization.Bundle := do
  let bundle ← Realization.observeBuild client storeDir document job.drvPath build
  let some (observedPath, selected) := bundle.selectOutput? output
    | throw s!"output {output} was absent from the build report for {job.drvPath}"
  if let some expected := reportedPath then
    unless observedPath == expected do
      throw s!"realized output {output} differs from the admitted path {expected}"
  return selected

/-- Interpret the retained derivation and build observations for one exact
selection. Historical replay needs neither a new build nor a live store read. -/
public def interpretRealization (client : Nix.Client) (storeDir : System.FilePath)
    (job : Iets.Job) (output derivation report : String) : Except String Realization.Bundle := do
  let selected ← DerivationEvidence.request storeDir job output
  let observed ← interpretDerivation client selected derivation
  interpretSelected client storeDir observed.document job output selected.reportedPath report

/-- Check the named output of a build run by a separately supervised executor.
The result must agree with the admitted job and the selected store's derivation. -/
public def observeRealization (nix : System.FilePath) (client : Nix.Client)
    (storeDir : System.FilePath) (job : Iets.Job) (output report : String) :
    IO Realization.Bundle := do
  let selected ← select storeDir job output
  let observed ← observeDerivation nix client selected
  IO.ofExcept (interpretSelected client storeDir observed.document job output selected.reportedPath report)

/-- Resolve the exact installable before handing a selected build to a supervisor. -/
public def selectedInstallable (storeDir : System.FilePath) (job : Iets.Job)
    (output : String) : IO String := do
  discard <| select storeDir job output
  return s!"{job.drvPath}^{output}"

private def buildSelected (nix : System.FilePath) (origin client : Nix.Client)
    {storeDir : System.FilePath} {job : Iets.Job} {output : String}
    (selected : DerivationEvidence.Request storeDir job output) : IO Realization.Bundle := do
  let observed ← observeDerivation nix client selected
  let evaluation := if origin.store == client.store then #[] else #["--eval-store", origin.store]
  let build ← runNix nix client
    (#["build", "--no-link", "--json"] ++ evaluation ++ #["--", s!"{job.drvPath}^{output}"])
  IO.ofExcept (interpretSelected client storeDir observed.document job output selected.reportedPath build)

/-- Ask Nix to realize one declared output and check the report against the
version 4 derivation document from the selected store. The same output name and
any output path known on admission must agree with the build report. -/
public def realize (nix : System.FilePath) (client : Nix.Client) (storeDir : System.FilePath)
    (job : Iets.Job) (output : String) : IO Realization.Bundle := do
  let selected ← select storeDir job output
  buildSelected nix client client selected

/-- Hand an admitted derivation from its evaluation store to its build store
when consuming the job. Both selected stores must use the same namespace.
Nix stages the derivation closure when the selectors differ. The build command
names that origin as its evaluation store, and the agent reads the derivation
and checks the named build result at the build store. A failed transfer can
leave objects registered there. -/
public def realizeFrom (nix : System.FilePath) (origin target : Nix.Client)
    (storeDir : System.FilePath) (job : Iets.Job) (output : String) :
    IO Realization.Bundle := do
  let selected ← select storeDir job output
  unless origin.store == target.store do
    origin.copyDerivationTo nix target job.drvPath
  buildSelected nix origin target selected

/-- Stage the pre-observed derivation through provisioned candidates, then
realize the selected output using only the worker store. The worker must keep
the verified closure available between receipt and build. Transfer failures
are returned with their candidate observations. Build failures propagate to
the caller that owns the attempt. -/
public def realizeFromReplicas (nix : System.FilePath)
    {storeDir : System.FilePath} {job : Iets.Job} {output : String}
    (selected : DerivationEvidence.Request storeDir job output)
    (origin : DerivationReplica.Origin selected) (sources : Array DerivationReplica.Endpoint)
    (worker : DerivationReplica.Endpoint) :
    IO (Except (Array DerivationReplica.Failure)
      (DerivationReplica.Receipt origin × Array DerivationReplica.Failure × Realization.Bundle)) := do
  match ← DerivationReplica.stage origin nix sources worker with
  | .error failures => return .error failures
  | .ok (receipt, failures) =>
    let bundle ← buildSelected nix worker.client worker.client selected
    return .ok (receipt, failures, bundle)

end Hydra.Agent
