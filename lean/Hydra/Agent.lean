module

public import Hydra.Evaluator.Iets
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
    IO (String × Option String) := do
  let some drvName := (System.FilePath.mk job.drvPath).fileName
    | throw (IO.userError s!"expected a derivation path, received {job.drvPath}")
  unless storeDir.isAbsolute && (storeDir / drvName).toString == job.drvPath && drvName.endsWith ".drv" &&
      !job.drvPath.contains '^' && !job.drvPath.contains '#' do
    throw (IO.userError s!"expected a derivation path in {storeDir}, received {job.drvPath}")
  unless !output.isEmpty && !output.contains ',' && !output.contains '^' && !output.contains '#' &&
      output != "*" do
    throw (IO.userError s!"expected one named output, received {output}")
  let some (_, reportedPath) := job.outputs.find? (fun entry => entry.1 == output)
    | throw (IO.userError s!"output {output} was absent from the admitted job for {job.drvPath}")
  return (drvName, reportedPath)

private def buildSelected (nix : System.FilePath) (client : Nix.Client) (storeDir : System.FilePath)
    (job : Iets.Job) (output drvName : String) (reportedPath : Option String) :
    IO Realization.Bundle := do
  let json ← runNix nix client #["derivation", "show", "--", job.drvPath]
  let document ← IO.ofExcept <|
    (DerivationJson.parse json).mapError (fun cause => IO.userError (reprStr cause))
  let some derivation := document.find? drvName
    | throw (IO.userError s!"{job.drvPath} was absent from the selected store's derivation document")
  let some (_, declared) := derivation.outputs.find? (fun entry => entry.1 == output)
    | throw (IO.userError s!"output {output} was absent from the derivation document for {job.drvPath}")
  if let (some expected, some basename) := (reportedPath, declared.path?) then
    unless expected == (storeDir / basename).toString do
      throw (IO.userError s!"output {output} in the admitted job disagrees with the derivation document")
  let build ← runNix nix client #["build", "--no-link", "--json", "--", s!"{job.drvPath}^{output}"]
  let bundle ← IO.ofExcept <|
    (Realization.observeBuild client storeDir document job.drvPath build).mapError IO.userError
  let #[(observedName, observedPath)] := bundle.outputs
    | throw (IO.userError s!"expected one observed output for {job.drvPath}")
  unless observedName == output do
    throw (IO.userError s!"expected output {output}, received {observedName}")
  if let some expected := reportedPath then
    unless observedPath == expected do
      throw (IO.userError s!"realized output {output} differs from the admitted path {expected}")
  return bundle

/-- Ask Nix to realize one declared output and check the report against the
version 4 derivation document from the selected store. The same output name and
any output path known on admission must agree with the build report. -/
public def realize (nix : System.FilePath) (client : Nix.Client) (storeDir : System.FilePath)
    (job : Iets.Job) (output : String) : IO Realization.Bundle := do
  let (drvName, reportedPath) ← select storeDir job output
  buildSelected nix client storeDir job output drvName reportedPath

/-- Hand an admitted derivation from its evaluation store to its build store
when consuming the job. Both selected stores must use the same namespace.
Nix stages the derivation closure when the selectors differ. The agent reads
the derivation and checks the named build result at the build store. A failed
transfer can leave objects registered there. -/
public def realizeFrom (nix : System.FilePath) (origin target : Nix.Client)
    (storeDir : System.FilePath) (job : Iets.Job) (output : String) :
    IO Realization.Bundle := do
  let (drvName, reportedPath) ← select storeDir job output
  unless origin.store == target.store do
    origin.copyDerivationTo nix target job.drvPath
  buildSelected nix target storeDir job output drvName reportedPath

end Hydra.Agent
