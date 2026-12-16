module

public import HydraNix.NixActivities
public import HydraNix.DerivationEvidence
public import HydraNix.Realization
import Std.Data.HashMap

/-! A realization agent for one named output of an admitted job. The external
Nix store validates and builds the derivation. The returned bundle records
the checked output observation for that build's store.
-/

namespace Hydra.Agent

open Hydra.Evaluator Hydra.Store

private def runNix (nix : System.FilePath) (client : Nix.Client) (args : Array String)
    (trace : Option (System.FilePath × NixActivities.Observer) := none)
    (progress : Option Realization.Progress := none)
    (record : Option (NixActivities.Target × NixActivities.Record) := none) : IO String := do
  let command : IO.Process.SpawnArgs := {
    cmd := nix.toString
    args := #["--store", client.store, "--extra-experimental-features", "nix-command"] ++ args
  }
  let result ← match trace with
    | none => IO.Process.output command
    | some (dir, observe) => NixActivities.output command dir observe progress record
  unless result.exitCode == 0 do
    let command := args[0]?.getD "command"
    let details := if result.stderr.isEmpty then "" else "\n" ++ result.stderr
    throw (IO.userError s!"Nix {command} exited with code {result.exitCode}{details}")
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
  /-- The retained text parses to exactly the graph used for validation. -/
  parsed : DerivationJson.parse json = .ok document
  /-- The exact derivation and named output checked against that graph. -/
  observation : DerivationEvidence.Observation selected document

private structure Reply where
  json : String
  document : DerivationJson.Document
  parsed : DerivationJson.parse json = .ok document

private def parseReply (json : String) : Except String Reply :=
  match h : DerivationJson.parse json with
  | .error e => .error (reprStr e)
  | .ok document => .ok ⟨json, document, h⟩

private def Reply.check (reply : Reply) (client : Nix.Client)
    {storeDir : System.FilePath} {job : Iets.Job} {output : String}
    (selected : DerivationEvidence.Request storeDir job output) :
    Except String (ObservedDerivation client selected) := do
  let observed ← DerivationEvidence.observe selected reply.document
  return ⟨reply.json, reply.document, reply.parsed, observed⟩

private def interpretDerivation (client : Nix.Client)
    {storeDir : System.FilePath} {job : Iets.Job} {output : String}
    (selected : DerivationEvidence.Request storeDir job output) (json : String) :
    Except String (ObservedDerivation client selected) := do
  (← parseReply json).check client selected

/-- A shared document determines the same derivation at the same basename
even when the requests select different outputs. Each observation still
carries its own declaration and path agreement. -/
public theorem ObservedDerivation.same_entry {client : Nix.Client} {dir : System.FilePath}
    {leftJob rightJob : Iets.Job} {a b : String}
    {left : DerivationEvidence.Request dir leftJob a} {right : DerivationEvidence.Request dir rightJob b}
    (x : ObservedDerivation client left) (y : ObservedDerivation client right)
    (reply : x.json = y.json) (path : left.basename = right.basename) :
    x.observation.derivation = y.observation.derivation := by
  have parsed := x.parsed
  rw [reply, y.parsed] at parsed
  have found : x.document.find? left.basename = y.document.find? right.basename := by
    rw [Except.ok.inj parsed, path]
  exact Option.some.inj (x.observation.documents.symm.trans (found.trans y.observation.documents))

/-- A trusted metadata reader must check this exact output, even on reuse. -/
public abbrev DerivationReader := (client : Nix.Client) → {storeDir : System.FilePath} →
  {job : Iets.Job} → {output : String} → (selected : DerivationEvidence.Request storeDir job output) →
  IO (ObservedDerivation client selected)

private def fetch (nix : System.FilePath) (client : Nix.Client) (drvPath : String) : IO Reply := do
  let json ← runNix nix client #["derivation", "show", "--", drvPath]
  IO.ofExcept (parseReply json)

/-- Query the provisioned store using the exact reported derivation and check its
document against the originally selected output. -/
public def observeDerivation (nix : System.FilePath) (client : Nix.Client)
    {storeDir : System.FilePath} {job : Iets.Job} {output : String}
    (selected : DerivationEvidence.Request storeDir job output) :
    IO (ObservedDerivation client selected) := do
  IO.ofExcept ((← fetch nix client job.drvPath).check client selected)

private abbrev SourceKey := String × String × String × String

-- Internal retention limits, never rejection criteria. Count the original
-- JSON bytes, not the size of the decoded graph or temporary allocations.
private def maxDocuments := 256
private def maxJsonBytes := 8 * 1024 * 1024

/-- One sequential observation of immutable derivations through a fixed Nix
executable. Keep only decoded replies containing the requested derivation.
A selection error applies only to that output. Discard this reader before
replanning and never use it for authorization or execution. -/
public def readDerivationBatch (nix : System.FilePath) : IO DerivationReader := do
  let retained ← IO.mkRef ((∅ : Std.HashMap SourceKey Reply), 0)
  return fun client {dir} {job} {_} selected => do
    let key := (client.executable.toString, client.store, dir.toString, job.drvPath)
    let (docs, used) ← retained.get
    if let some reply := docs[key]? then return ← IO.ofExcept (reply.check client selected)
    let reply ← fetch nix client job.drvPath
    let size := used + reply.json.utf8ByteSize
    if docs.size < maxDocuments && size ≤ maxJsonBytes &&
        (reply.document.find? selected.basename).isSome then
      retained.modify fun state => (state.1.insert key reply, size)
    IO.ofExcept (reply.check client selected)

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

private theorem interpretSelected_sound {client : Nix.Client} {dir : System.FilePath}
    {doc : DerivationJson.Document} {job : Iets.Job} {output build : String}
    {literal : Option String} {selected : Realization.Bundle}
    (ok : interpretSelected client dir doc job output literal build = .ok selected) :
    ∃ bundle path, Realization.observeBuild client dir doc job.drvPath build = .ok bundle ∧
      bundle.selectOutput? output = some (path, selected) ∧
      ∀ expected ∈ literal, expected = path := by
  cases observed : Realization.observeBuild client dir doc job.drvPath build with
  | error cause => simp [interpretSelected, observed, Bind.bind, Except.bind] at ok
  | ok bundle =>
    cases read : bundle.selectOutput? output with
    | none => simp [interpretSelected, observed, read, Bind.bind, Except.bind, throw] at ok
    | some pair =>
      obtain ⟨path, result⟩ := pair
      refine ⟨bundle, path, rfl, ?_⟩
      cases literal with
      | none =>
        simp [interpretSelected, observed, read, Bind.bind, Except.bind, pure, Except.pure] at ok
        subst result
        simp [read]
      | some expected =>
        by_cases equal : path = expected
        · simp [interpretSelected, observed, read, equal, Bind.bind, Except.bind, pure, Except.pure] at ok
          subst result
          simp [read, equal]
        · simp [interpretSelected, observed, read, equal, Bind.bind, Except.bind, throw] at ok

/-- Replaying the document and report selects one output in the requested store.
The admitted job declares that name once and any literal path agrees. -/
public theorem interpretRealization_sound {client : Nix.Client} {dir : System.FilePath}
    {job : Iets.Job} {output derivation report : String} {selected : Realization.Bundle}
    (ok : interpretRealization client dir job output derivation report = .ok selected) :
    selected.derivationPath = job.drvPath ∧ selected.client = client ∧ selected.storeDir = dir ∧
      ∃ path, selected.outputs = #[(output, path)] ∧ Outputs.agrees job.outputs output path = true := by
  cases request : DerivationEvidence.request dir job output with
  | error cause => simp [interpretRealization, request, Bind.bind, Except.bind] at ok
  | ok req =>
    cases read : interpretDerivation client req derivation with
    | error cause => simp [interpretRealization, request, read, Bind.bind, Except.bind] at ok
    | ok obs =>
      simp only [interpretRealization, request, read, Bind.bind, Except.bind] at ok
      obtain ⟨_, path, observed, chosen, expected⟩ := interpretSelected_sound ok
      obtain ⟨drv, c, d⟩ := Realization.observeBuild_scope observed
      obtain ⟨_, out, drv', c', d'⟩ := Realization.Bundle.selectOutput_sound chosen
      exact ⟨drv'.trans drv, c'.trans c, d'.trans d, path, out, (req.agrees_iff path).mpr expected⟩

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
    (selected : DerivationEvidence.Request storeDir job output)
    (observer : Option NixActivities.Observer := none)
    (progress : Option Realization.Progress := none)
    (capture : Option (String × NixActivities.Record) := none) : IO Realization.Bundle := do
  let observer := match progress, capture with
    | none, none => observer
    | _, _ => some (observer.getD (fun _ => pure ()))
  let record := capture.map fun (invocation, save) =>
    ((⟨invocation, job.drvPath, output⟩ : NixActivities.Target), save)
  let observed ← observeDerivation nix client selected
  let evaluation := if origin.store == client.store then #[] else #["--eval-store", origin.store]
  let logging := if observer.isSome then #["--log-format", "internal-json"] else #[]
  let build ← runNix nix client
    (#["build", "--no-link", "--json"] ++ evaluation ++ logging ++ #["--", s!"{job.drvPath}^{output}"])
    (observer.map (storeDir, ·)) progress record
  IO.ofExcept (interpretSelected client storeDir observed.document job output selected.reportedPath build)

/-- Realize an already selected output in one store. Read the derivation in
this store and check the build report against it and the original selection. -/
public def realizeSelected (nix : System.FilePath) (client : Nix.Client)
    {storeDir : System.FilePath} {job : Iets.Job} {output : String}
    (selected : DerivationEvidence.Request storeDir job output)
    (observer : Option NixActivities.Observer := none) : IO Realization.Bundle :=
  buildSelected nix client client selected observer

/-- Ask Nix to realize one declared output and check the report against the
version 4 derivation document from the selected store. The same output name and
any output path known on admission must agree with the build report.
A private log sink requires a fresh invocation identity for each call.
It observes the build process exit separately from report validation. -/
public def realize (nix : System.FilePath) (client : Nix.Client) (storeDir : System.FilePath)
    (job : Iets.Job) (output : String) (observer : Option NixActivities.Observer := none)
    (progress : Option Realization.Progress := none)
    (capture : Option (String × NixActivities.Record) := none) : IO Realization.Bundle := do
  let selected ← select storeDir job output
  buildSelected nix client client selected observer progress capture

/-- Hand an admitted derivation from its evaluation store to its build store
when consuming the job. Both selected stores must use the same namespace.
Nix stages the derivation closure when the selectors differ. The build command
names that origin as its evaluation store, and the agent reads the derivation
and checks the named build result at the build store. A failed transfer can
leave objects registered there. -/
public def realizeFrom (nix : System.FilePath) (origin target : Nix.Client)
    (storeDir : System.FilePath) (job : Iets.Job) (output : String)
    (observer : Option NixActivities.Observer := none) : IO Realization.Bundle := do
  let selected ← select storeDir job output
  unless origin.store == target.store do
    origin.copyDerivationTo nix target job.drvPath
  buildSelected nix origin target selected observer

end Hydra.Agent
