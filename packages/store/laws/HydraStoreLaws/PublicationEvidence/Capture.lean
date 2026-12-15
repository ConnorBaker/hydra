module

public import HydraStore.PublicationEvidence
import all HydraStore.PublicationEvidence
import all Init.System.IO
import all Init.System.ST
import HydraFoundation.EST

/-! Relate a successful joint publication capture to the actual Nix command
observations. Equal metadata on both reads does not exclude intervening changes. -/

namespace Hydra.Store.PublicationEvidence

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {nix : System.FilePath} {client : Nix.Client} {scope : Scope}
  {roots : Array Artifact} {expected : Option Table} {receipt : Receipt} {s t : Token}

/-- One successful command observation, including its Nix selector and stdin. -/
@[expose] public def Command (nix : System.FilePath) (client : Nix.Client)
    (args : Array String) (input : Option String) (stdout : String) (s t : Token) : Prop :=
  ∃ result, IO.Process.output {
    cmd := nix.toString
    args := #["--extra-experimental-features", "nix-command", "--store", client.store] ++ args
  } input s = .ok result t ∧ result.exitCode = 0 ∧ result.stdout = stdout

/-- A single recursive metadata response for the requested addresses. -/
@[expose] public def Query (nix : System.FilePath) (client : Nix.Client) (scope : Scope)
    (roots : Array Artifact) (table : Table) (s t : Token) : Prop :=
  ∃ raw, Command nix client
    (#["path-info", "--recursive", "--json", "--json-format", "2", "--"] ++ roots.map Artifact.path)
    none raw s t ∧ readMetadata scope.storeDir raw = .ok table

private theorem command_returned {args : Array String} {input : Option String} {stdout : String}
    (h : invoke nix client args input s = .ok stdout t) :
    Command nix client args input stdout s t := by
  unfold invoke at h
  obtain ⟨result, _, run, rest⟩ := EST.bind_ok.mp h
  split at rest
  · cases rest
  · rename_i ok
    cases rest
    exact ⟨result, run, by simpa using ok, rfl⟩

private theorem query_returned {table : Table}
    (h : readPaths nix client scope (roots.map Artifact.path) s = .ok table t) :
    Query nix client scope roots table s t := by
  unfold readPaths at h
  obtain ⟨raw, _, run, rest⟩ := EST.bind_ok.mp h
  cases parsed : readMetadata scope.storeDir raw with
  | error => rw [parsed] at rest; cases rest
  | ok val =>
    rw [parsed] at rest
    cases rest
    exact ⟨raw, command_returned run, parsed⟩

private theorem first_read {table : Table}
    (h : readCapture nix client scope (roots.map Artifact.path) s = .ok table t) :
    Query nix client scope roots table s t := by
  unfold readCapture at h
  split at h
  case isFalse => cases h
  split at h
  case isFalse => cases h
  exact query_returned h

/-- Advertisement checks read the recursive metadata once and pass all
advertised addresses to Nix trust verification without requesting contents.
The exit code alone does not identify a signer. -/
public theorem checkAdvertisement_calls {table : Table}
    (h : checkAdvertisement nix client scope roots table s = .ok () t) :
    ∃ u advertised stdout,
      Query nix client scope roots advertised s u ∧
      checkClosure advertised roots = true ∧ sameObservation table advertised = true ∧
      Command nix client #["store", "verify", "--no-contents", "--stdin"]
        (some (String.intercalate "\n" (advertised.toList.map Prod.fst) ++ "\n")) stdout u t := by
  unfold checkAdvertisement at h
  obtain ⟨advertised, u, read, h⟩ := EST.bind_ok.mp h
  split at h
  case isFalse => cases h
  rename_i checked
  obtain ⟨closed, same⟩ := Bool.and_eq_true_iff.mp checked
  unfold verifyTrust at h
  obtain ⟨_, _, ran, done⟩ := EST.bind_ok.mp h
  cases done
  exact ⟨_, _, _, first_read read, closed, same, command_returned ran⟩

/-- One capture ties the caller's full selection to both recursive reads.
Between the reads a single verification command received every address in the
receipt on stdin and returned exit code zero. Both reads agree with the
receipt on every address, NAR hash, size and reference set. They do not
imply a stable store between calls or a common instant of availability. -/
public theorem capture_calls (h : capture nix client scope roots expected s = .ok receipt t) :
    receipt.scope = scope ∧ receipt.selector = client.store ∧ receipt.roots = roots ∧
    (∀ table ∈ expected, receipt.table.toList = table.toList) ∧
    ∃ u v stdout before after, Query nix client scope roots before s u ∧
      sameObservation before receipt.table = true ∧
      Command nix client #["store", "verify", "--stdin"]
        (some (String.intercalate "\n" (receipt.table.toList.map Prod.fst) ++ "\n")) stdout u v ∧
      Query nix client scope roots after v t ∧ sameObservation receipt.table after = true := by
  unfold capture at h
  obtain ⟨before, _, first, next⟩ := EST.bind_ok.mp h
  split at next
  case isFalse => cases next
  rename_i matchExpected
  unfold verifyCaptured at next
  split at next
  case isFalse => cases next
  obtain ⟨_, _, verify, rest⟩ := EST.bind_ok.mp next
  obtain ⟨after, _, last, out⟩ := EST.bind_ok.mp rest
  split at out
  case isFalse => cases out
  rename_i matched
  cases out
  refine ⟨rfl, rfl, rfl, ?_, _, _, _, before, after, first_read first, ?_, command_returned verify,
    query_returned last, matched⟩
  · intro table mem
    cases mem
    rfl
  · cases expected with
    | none => exact sameObservation_self _
    | some table => exact matchExpected

/-- Capture preserves the scope, selector and full requested array,
including the order and multiplicity of its roots. -/
public theorem capture_result (h : capture nix client scope roots expected s = .ok receipt t) :
    receipt.scope = scope ∧ receipt.selector = client.store ∧ receipt.roots = roots := by
  obtain ⟨a, b, c, _⟩ := capture_calls h
  exact ⟨a, b, c⟩

end Hydra.Store.PublicationEvidence
