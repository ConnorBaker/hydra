module

public import Hydra.Agent
public import Hydra.Controller.ReportMaterialization
import all Hydra.Evaluator.Ingestion
import all Hydra.Denotation.EvaluationIngestion
import all Hydra.Denotation.MembershipHistory

/-!
Recover an attributed positive answer from a successfully materialized report
prefix. A positive citation needs a retained report and its accepted reading.
It has no requirement on termination or coverage of other names.
-/

namespace Hydra.Controller.PositiveDiscovery

open Hydra.Evaluation Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt)
open ReportMaterialization (AcceptedReport State)

variable {Source Id Key Provenance : Type}

/-- The first retained report ordinal for a segmented job name. -/
public def firstOrdinal (state : State Source Id Key Provenance) (name : List String) : Option Nat :=
  state.cursor.received.findIdx? (fun row => row.1.name == name)

/-- Evidence for a positive citation at one exact binding and ordinal in an
accepted materialization checkpoint. The deployment chooses the trusted input
and journal authority when it initializes that checkpoint. -/
public structure Citation (state : State Source Id Key Provenance) (attempt : Attempt) (binding : Source)
    (ordinal : Nat) (name : List String) where
  private mk ::
  /-- The accepted positive job. -/
  job : Iets.Job
  /-- The original retained Iets record. -/
  line : String
  /-- The requested attempt is the checkpoint's attempt. -/
  attemptMatches : attempt = state.cursor.attempt
  /-- The requested binding is the checkpoint's original journal binding. -/
  bindingMatches : binding = state.cursor.source
  /-- The ordinal is the first occurrence of the segmented name. -/
  first : firstOrdinal state name = some ordinal
  /-- The checkpoint retains that exact positive report at the ordinal. -/
  received : state.cursor.received[ordinal]? = some (⟨name, .ok job⟩, line)
  /-- The checkpoint's accepted partial interpretation establishes this job. -/
  accepted : state.table.reports[name]? = some (.ok job)

/-- Check an exact positive citation for a saved materialization checkpoint. -/
public def check [DecidableEq Source] (state : State Source Id Key Provenance) (attempt : Attempt)
    (binding : Source) (ordinal : Nat) (name : List String) :
    Option (Citation state attempt binding ordinal name) := do
  if attemptMatches : attempt = state.cursor.attempt then
    if bindingMatches : binding = state.cursor.source then
      if first : firstOrdinal state name = some ordinal then
        match received : state.cursor.received[ordinal]? with
        | some (⟨actual, .ok job⟩, line) =>
          have actualMatches : actual = name := by
            have found := Array.of_findIdx?_eq_some first
            rw [received] at found
            exact beq_iff_eq.mp found
          if accepted : state.table.reports[name]? = some (.ok job) then
            return ⟨job, line, attemptMatches, bindingMatches, first,
              actualMatches ▸ received, accepted⟩
          else none
        | _ => none
      else none
    else none
  else none

variable {state : State Source Id Key Provenance} {attempt : Attempt} {binding : Source}
variable {ordinal : Nat} {name : List String}

/-- Project the positive answer with its original input provenance. -/
public def Citation.acceptedReport (citation : Citation state attempt binding ordinal name) :
    AcceptedReport Id Key Provenance :=
  ⟨attempt, state.table.source, ordinal, name, citation.job⟩

/-- A checked citation supplies the named membership under the result's
original input observation, regardless of producer outcome and coverage. -/
public theorem Citation.membership (citation : Citation state attempt binding ordinal name) :
    state.table.interpret.result.membership name = some (state.table.source, citation.job) := by
  apply (Result.membership_iff_lookup _ _ _ _).mpr
  exact ⟨rfl, (Discovery.lookup_present_iff _ _ _).mpr citation.accepted⟩

/-- Recording a compatible checkpoint makes its positive citation observable
at the exact attempt and name in membership history. -/
public theorem Citation.record_lookup (citation : Citation state attempt binding ordinal name)
    (history : MembershipHistory Attempt Id Key Provenance (List String) Iets.Job Iets.Diagnostic)
    (compatible : history.Accepts attempt state.table.interpret.result) :
    (history.record attempt state.table.interpret.result).lookup attempt name =
      some (state.table.source, citation.job) :=
  (history.lookup_record_of_accepts attempt state.table.interpret.result name compatible).trans
    citation.membership

/-- Project the requested output from the same immutable job. When the caller
supplies a graph from its provisioned store, the checker attaches the specific
entry and the exact output declaration. -/
public def Citation.observeDerivation (citation : Citation state attempt binding ordinal name)
    (storeDir : System.FilePath) (output : String) (document : DerivationJson.Document) :
    Except String (Σ selected : DerivationEvidence.Request storeDir citation.job output,
      DerivationEvidence.Observation selected document) := do
  let selected ← DerivationEvidence.request storeDir citation.job output
  return ⟨selected, ← DerivationEvidence.observe selected document⟩

/-- Query the provisioned origin using the exact reported derivation and
selected output. The caller supplies the origin bound to this journal. -/
public def Citation.queryDerivation (citation : Citation state attempt binding ordinal name)
    (nix : System.FilePath) (origin : Hydra.Store.Nix.Client) (storeDir : System.FilePath)
    (output : String) : IO (Σ selected : DerivationEvidence.Request storeDir citation.job output,
      Agent.ObservedDerivation origin selected) := do
  let selected ← IO.ofExcept
    ((DerivationEvidence.request storeDir citation.job output).mapError IO.userError)
  return ⟨selected, ← Agent.observeDerivation nix origin selected⟩

end Hydra.Controller.PositiveDiscovery
