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

private theorem ok_bind {α β : Type} {x : Except String α} {f : α → Except String β} {y}
    (ok : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error => cases ok
  | ok a => exact ⟨a, rfl, ok⟩

private theorem rows_ok {dir : System.FilePath} {xs : Array (String × Json)}
    {f : String × Json → Table → Except String (ForInStep Table)}
    {initial out : Table} (ok : forIn xs initial f = .ok out)
    (step : ∀ x acc result, f x acc = .ok result →
      ∃ row, Reported dir x.2 row ∧ result = .yield (acc.insert (dir / x.1).toString row))
    (path : String) :
    match xs.toList.reverse.find? (fun x => (dir / x.1).toString == path) with
    | none => out[path]? = initial[path]?
    | some x => ∃ row, out[path]? = some row ∧ Reported dir x.2 row := by
  rw [← Array.forIn_toList] at ok
  generalize xs.toList = l at *
  induction l generalizing initial with
  | nil =>
    rw [List.forIn_nil] at ok
    cases ok
    rfl
  | cons x l ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨result, first, rest⟩ := ok_bind ok
    obtain ⟨row, decoded, rfl⟩ := step x initial result first
    have tail := ih rest
    rw [List.reverse_cons, List.find?_append]
    cases h : l.reverse.find? (fun x => (dir / x.1).toString == path) with
    | some y => rw [h] at tail; exact tail
    | none =>
      rw [h] at tail
      simp only [Std.TreeMap.getElem?_insert] at tail
      by_cases e : (dir / x.1).toString = path
      · simp [e] at tail ⊢
        exact ⟨row, tail, decoded⟩
      · simpa [e] using tail

/-- Which row the decoder uses at each address, relative to the parsed
object. A last match specifies insertion semantics without assuming that
different basenames necessarily expand to different addresses. -/
@[expose] public def Decoded (dir : System.FilePath) (raw : String) (table : Table) : Prop :=
  ∃ doc obj info, Json.parse raw = .ok doc ∧ doc.getObjVal? "info" = .ok obj ∧
    obj.getObj? = .ok info ∧ ∀ path : String,
      match info.toArray.toList.reverse.find? (fun x => (dir / x.1).toString == path) with
      | none => table[path]? = none
      | some x => ∃ row, table[path]? = some row ∧ Reported dir x.2 row

/-- Success of the installed decoder entails exact direct reference
membership, not just reachability or internal closure. -/
public theorem readMetadata_rows {dir : System.FilePath} {raw : String} {table : Table}
    (ok : readMetadata dir raw = .ok table) : Decoded dir raw table := by
  unfold readMetadata at ok
  obtain ⟨doc, parsed, ok⟩ := ok_bind ok
  obtain ⟨obj, selected, ok⟩ := ok_bind ok
  obtain ⟨info, rows, ok⟩ := ok_bind ok
  obtain ⟨out, loop, done⟩ := ok_bind ok
  cases done
  refine ⟨doc, obj, info, parsed, selected, rows, ?_⟩
  intro path
  have h := rows_ok (dir := dir) loop ?_ path
  · simp only [Std.TreeMap.getElem?_emptyc] at h
    cases found : info.toArray.toList.reverse.find? (fun x => (dir / x.1).toString == path) <;>
      rw [found] at h <;> exact h
  rintro ⟨name, rawRow⟩ acc result step
  obtain ⟨store, declared, step⟩ := ok_bind step
  obtain ⟨version, format, step⟩ := ok_bind step
  split at step
  case isFalse => cases step
  rename_i directory
  obtain ⟨hash, hashed, step⟩ := ok_bind step
  obtain ⟨size, sized, step⟩ := ok_bind step
  obtain ⟨refs, addresses, step⟩ := ok_bind step
  split at step
  case isFalse => cases step
  cases step
  simp only [Bool.and_eq_true, beq_iff_eq] at directory
  obtain ⟨⟨rfl, _⟩, rfl⟩ := directory
  refine ⟨_, ?_, rfl⟩
  refine ⟨declared, format, hashed, sized, refs, addresses, ?_⟩
  intro target
  simp [Metadata.normalized, Std.TreeSet.mem_ofList]

private theorem Decoded.transfer {dir : System.FilePath} {raw : String} {first second : Table}
    (decoded : Decoded dir raw first) (same : sameObservation first second = true) :
    Decoded dir raw second := by
  obtain ⟨doc, obj, info, parsed, selected, rows, all⟩ := decoded
  refine ⟨doc, obj, info, parsed, selected, rows, ?_⟩
  intro path
  specialize all path
  have eq := (sameObservation_iff _ _).mp same path
  split at all
  · simpa [all] using eq
  obtain ⟨a, ha, store, version, hash, size, refs, addresses, edges⟩ := all
  rw [ha] at eq
  cases hb : second[path]? with
  | none => simp [hb] at eq
  | some b =>
    simp only [hb, Option.map_some, Option.some.injEq] at eq
    obtain ⟨hashEq, sizeEq, edgesEq⟩ := (Metadata.normalized_eq_iff a b).mp eq
    exact ⟨b, rfl, store, version, hashEq ▸ hash, sizeEq ▸ size, refs, addresses,
      fun target => (edgesEq target).symm.trans (edges target)⟩

/-- Both path-info responses of a successful publication capture describe
the receipt, even when it preserves a caller's different reference order. -/
public theorem capture_rows (h : capture nix client scope roots expected s = .ok receipt t) :
    let args := #["path-info", "--recursive", "--json", "--json-format", "2", "--"] ++
      roots.map Artifact.path
    ∃ u v before stdout after,
      Command nix client args none before s u ∧ Decoded scope.storeDir before receipt.table ∧
      Command nix client #["store", "verify", "--stdin"]
        (some (String.intercalate "\n" (receipt.table.toList.map Prod.fst) ++ "\n")) stdout u v ∧
      Command nix client args none after v t ∧ Decoded scope.storeDir after receipt.table := by
  obtain ⟨_, _, _, _, u, v, stdout, _, _, ⟨before, first, initial⟩, same, verify,
    ⟨after, last, final⟩, agree⟩ := capture_calls h
  exact ⟨u, v, before, stdout, after, first, (readMetadata_rows initial).transfer same, verify,
    last, (readMetadata_rows final).transfer ((sameObservation_iff _ _).mpr fun path =>
      ((sameObservation_iff _ _).mp agree path).symm)⟩

end Hydra.Store.PublicationEvidence
