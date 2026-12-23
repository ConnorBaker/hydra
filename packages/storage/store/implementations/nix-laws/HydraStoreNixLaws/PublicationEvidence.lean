module

public import HydraStore.PublicationEvidence
import all HydraStore.PublicationEvidence
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic
public import HydraFoundationProof.WP
import Std.Data.TreeSet

/-! Digest invariance laws and capture-trace correspondence for Nix publication evidence. -/

namespace Hydra.Store

/-- Invert a successful `Except` bind. -/
public theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

end Hydra.Store

namespace Hydra.Store.PublicationEvidence

open Hydra.WP Std.WP

/-- Changing only the order or repetition of edges preserves the digest.
The converse needs collision freedom on the two encoded observations. -/
public theorem closureSha256_eq {first second : Table} (same : sameObservation first second = true) :
    closureSha256 first = closureSha256 second := by
  unfold sameObservation sameMetadata at same
  unfold closureSha256
  rw [of_decide_eq_true same]

variable {nix : System.FilePath} {client : Nix.Client} {scope : Scope}
  {roots : Array Artifact} {expected : Option Table} {receipt : Receipt} {s t : World}

/-- One successful command observation, including its Nix selector and stdin. -/
@[expose] public def Command (nix : System.FilePath) (client : Nix.Client)
    (args : Array String) (input : Option String) (stdout : String) (s t : World) : Prop :=
  ∃ result, IO.Process.output {
    cmd := nix.toString
    args := #["--extra-experimental-features", "nix-command", "--store", client.store] ++ args
  } input s = .ok result t ∧ result.exitCode = 0 ∧ result.stdout = stdout

/-- A single recursive metadata response for the requested addresses. -/
@[expose] public def Query (nix : System.FilePath) (client : Nix.Client) (scope : Scope)
    (roots : Array Artifact) (table : Table) (s t : World) : Prop :=
  ∃ raw, Command nix client
    (#["path-info", "--recursive", "--json", "--json-format", "2", "--"] ++ roots.map Artifact.path)
    none raw s t ∧ readMetadata scope.storeDir raw = .ok table

section
set_option experimental.vcgen true

private theorem command_returned {args : Array String} {input : Option String} {stdout : String}
    (h : invoke nix client args input s = .ok stdout t) :
    Command nix client args input stdout s t := by
  apply Triple.of_ok h
  unfold invoke
  vcgen
  subst_vars
  rename_i hrun hzero
  exact ⟨result, hrun, by simpa using hzero, rfl⟩

private theorem query_returned {table : Table}
    (h : readPaths nix client scope (roots.map Artifact.path) s = .ok table t) :
    Query nix client scope roots table s t := by
  apply Triple.of_ok h
  unfold readPaths
  vcgen
  subst_vars
  rename_i hrun _ hmeta
  exact ⟨json, command_returned hrun, hmeta⟩

private theorem first_read {table : Table}
    (h : readCapture nix client scope (roots.map Artifact.path) s = .ok table t) :
    Query nix client scope roots table s t := by
  apply Triple.of_ok h
  unfold readCapture
  vcgen
  · subst_vars
    rename_i hq
    exact query_returned hq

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
  apply Triple.of_ok h
  unfold checkAdvertisement verifyTrust
  vcgen
  · subst_vars
    rename_i advertised u hread hchk stdout _ hran
    obtain ⟨closed, same⟩ := Bool.and_eq_true_iff.mp hchk
    exact ⟨u, advertised, stdout, first_read hread, closed, same, command_returned hran⟩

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
  apply Triple.of_ok h
  unfold capture verifyCaptured
  vcgen
  all_goals subst_vars
  all_goals try grind
  · rename_i u hfirst hmatch hclosed stdout v hverify _ hlast hsame
    refine ⟨u, v, stdout, before, after, first_read hfirst, ?_,
      command_returned hverify, query_returned hlast, hsame⟩
    cases expected with
    | none => exact sameObservation_self _
    | some table => exact hmatch

end

/-- Capture preserves the scope, selector and full requested array,
including the order and multiplicity of its roots. -/
public theorem capture_result (h : capture nix client scope roots expected s = .ok receipt t) :
    receipt.scope = scope ∧ receipt.selector = client.store ∧ receipt.roots = roots := by
  obtain ⟨a, b, c, _⟩ := capture_calls h
  exact ⟨a, b, c⟩

open Lean

/-- A decoded row preserves the reported NAR identity and every declared
direct reference, including unresolved references. -/
@[expose] public def Reported (dir : System.FilePath) (raw : Json) (row : Metadata) : Prop :=
  raw.getObjValAs? String "storeDir" = .ok dir.toString ∧
  raw.getObjValAs? Nat "version" = .ok 2 ∧
  raw.getObjValAs? String "narHash" = .ok row.narHash ∧
  raw.getObjValAs? Nat "narSize" = .ok row.narSize ∧
  ∃ refs : Array String, raw.getObjValAs? (Array String) "references" = .ok refs ∧
    ∀ path, path ∈ row.references ↔ ∃ name ∈ refs, (dir / name).toString = path

/-- Which row the decoder uses at each address, relative to the parsed
object. A last match specifies insertion semantics without assuming that
different basenames necessarily expand to different addresses. -/
@[expose] public def Decoded (dir : System.FilePath) (raw : String) (table : Table) : Prop :=
  ∃ doc obj info, Json.parse raw = .ok doc ∧ doc.getObjVal? "info" = .ok obj ∧
    obj.getObj? = .ok info ∧ ∀ path : String,
      match info.toArray.toList.reverse.find? (fun x => (dir / x.1).toString == path) with
      | none => table[path]? = none
      | some x => ∃ row, table[path]? = some row ∧ Reported dir x.2 row

end Hydra.Store.PublicationEvidence
