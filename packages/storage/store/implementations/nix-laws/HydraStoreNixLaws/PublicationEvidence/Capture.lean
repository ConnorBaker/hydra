module

public import HydraStore.PublicationEvidence
import all HydraStore.PublicationEvidence
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic
import HydraFoundationProof.WP
import Std.Data.TreeSet

/-! Relate a successful joint publication capture to the actual Nix command
observations. Equal metadata on both reads does not exclude intervening changes. -/

namespace Hydra.Store.PublicationEvidence

open Hydra.WP Std.WP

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

private theorem decodeInfo_ok {doc : Json} {info : Std.TreeMap.Raw String Json compare}
    (h : (Hydra.Config.decodeObj doc fun obj =>
      Hydra.Config.fieldWith obj "info" (Hydra.Config.Validate.ofExcept ∘ Json.getObj?)) = .ok info) :
    ∃ obj, doc.getObjVal? "info" = .ok obj ∧ obj.getObj? = .ok info := by
  unfold Hydra.Config.decodeObj at h
  cases hDoc : doc.getObj? with
  | error => simp [hDoc, bind, Except.bind] at h
  | ok dObj =>
    cases doc <;> simp [Json.getObj?] at hDoc
    cases hDoc
    simp only [Json.getObj?, bind, Except.bind, Pure.pure, Except.pure,
      Hydra.Config.Validate.toExceptString, Hydra.Config.Validate.toExcept] at h
    unfold Hydra.Config.fieldWith at h
    cases hGet : dObj.get? "info" with
    | none =>
      rw [hGet] at h
      simp [Hydra.Config.Validate.fail] at h
    | some obj =>
      rw [hGet] at h
      dsimp only [Function.comp_apply, Hydra.Config.Validate.ofExcept,
        Hydra.Config.Validate.mapErrors] at h
      cases hInfo : obj.getObj? with
      | error => rw [hInfo] at h; cases h
      | ok res =>
        rw [hInfo] at h
        cases h
        exact ⟨obj, by simp [Json.getObjVal?, hGet]; rfl, hInfo⟩

private theorem validate_toExceptString_ok {α : Type} {v : Hydra.Config.Validate String α} {x : α}
    (h : v.toExceptString = .ok x) : v = .ok x := by
  cases v with
  | ok a =>
    simp [Hydra.Config.Validate.toExceptString, Hydra.Config.Validate.toExcept] at h
    simp [h]
  | error =>
    simp [Hydra.Config.Validate.toExceptString, Hydra.Config.Validate.toExcept] at h

private theorem validate_seq_ok {α β : Type} {vf : Hydra.Config.Validate String (α → β)}
    {va : Hydra.Config.Validate String α} {y : β}
    (h : (vf <*> va) = .ok y) : ∃ fn arg, vf = .ok fn ∧ va = .ok arg ∧ fn arg = y := by
  cases vf with
  | error => cases va <;> simp [Seq.seq, Hydra.Config.Validate.seq] at h
  | ok fn =>
    cases va with
    | error => simp [Seq.seq, Hydra.Config.Validate.seq] at h
    | ok arg =>
      simp [Seq.seq, Hydra.Config.Validate.seq] at h
      exact ⟨fn, arg, rfl, rfl, h⟩

private theorem validate_map_ok {α β : Type} {f : α → β} {va : Hydra.Config.Validate String α} {y : β}
    (h : (f <$> va) = .ok y) : ∃ x, va = .ok x ∧ f x = y := by
  cases va with
  | error => simp [Functor.map, Hydra.Config.Validate.map] at h
  | ok x =>
    simp [Functor.map, Hydra.Config.Validate.map] at h
    exact ⟨x, rfl, h⟩

private theorem decodeRow_ok {row : Json} {store hash : String} {version size : Nat}
    {refs : Array String}
    (h : (Hydra.Config.decodeObj row fun rObj =>
      (fun ds v nh ns rf => (ds, v, nh, ns, rf)) <$>
        Hydra.Config.field (α := String) rObj "storeDir" <*>
        Hydra.Config.field (α := Nat) rObj "version" <*>
        Hydra.Config.field (α := String) rObj "narHash" <*>
        Hydra.Config.field (α := Nat) rObj "narSize" <*>
        Hydra.Config.field (α := Array String) rObj "references") =
      .ok (store, version, hash, size, refs)) :
    row.getObjValAs? String "storeDir" = .ok store ∧
    row.getObjValAs? Nat "version" = .ok version ∧
    row.getObjValAs? String "narHash" = .ok hash ∧
    row.getObjValAs? Nat "narSize" = .ok size ∧
    row.getObjValAs? (Array String) "references" = .ok refs := by
  unfold Hydra.Config.decodeObj at h
  cases hRow : row.getObj? with
  | error => simp [hRow, bind, Except.bind] at h
  | ok rObj =>
    cases row <;> simp [Json.getObj?] at hRow
    cases hRow
    simp only [Json.getObj?, bind, Except.bind, Pure.pure, Except.pure] at h
    have hv := validate_toExceptString_ok h
    rcases validate_seq_ok hv with ⟨fn4, v5, h4, f5, hEq⟩
    rcases validate_seq_ok h4 with ⟨fn3, v4, h3, f4, rfl⟩
    rcases validate_seq_ok h3 with ⟨fn2, v3, h2, f3, rfl⟩
    rcases validate_seq_ok h2 with ⟨fn1, v2, h1, f2, rfl⟩
    rcases validate_map_ok h1 with ⟨v1, f1, rfl⟩
    cases hEq
    have toVal : ∀ {α : Type} [FromJson α] {k : String} {v : α},
        Hydra.Config.field rObj k = .ok v → (Json.obj rObj).getObjValAs? α k = .ok v := by
      intro α _ k v hf
      unfold Hydra.Config.field Hydra.Config.fieldWith at hf
      cases hk : rObj.get? k with
      | none => simp [hk, Hydra.Config.Validate.fail] at hf
      | some raw =>
        simp only [hk, Hydra.Config.Validate.ofExcept, Hydra.Config.Validate.mapErrors] at hf
        cases hp : fromJson? (α := α) raw with
        | error => simp [hp] at hf
        | ok val =>
          simp only [hp] at hf
          cases hf
          simp [Json.getObjValAs?, Json.getObjValD, Json.getObjVal?, hk]
          exact hp
    exact ⟨toVal f1, toVal f2, toVal f3, toVal f4, toVal f5⟩

/-- Success of the installed decoder entails exact direct reference
membership, not just reachability or internal closure. -/
public theorem readMetadata_rows {dir : System.FilePath} {raw : String} {table : Table}
    (ok : readMetadata dir raw = .ok table) : Decoded dir raw table := by
  unfold readMetadata at ok
  obtain ⟨doc, parsed, ok⟩ := ok_bind ok
  obtain ⟨info, infoRead, ok⟩ := ok_bind ok
  obtain ⟨obj, selected, rows⟩ := decodeInfo_ok infoRead
  obtain ⟨out, loop, done⟩ := ok_bind ok
  cases done
  refine ⟨doc, obj, info, parsed, selected, rows, ?_⟩
  intro path
  have h := rows_ok (dir := dir) loop ?_ path
  · simp only [Std.TreeMap.getElem?_emptyc] at h
    cases found : info.toArray.toList.reverse.find? (fun x => (dir / x.1).toString == path) <;>
      rw [found] at h <;> exact h
  rintro ⟨name, rawRow⟩ acc result step
  obtain ⟨⟨store, version, hash, size, refs⟩, rowRead, step⟩ := ok_bind step
  obtain ⟨declared, format, hashed, sized, addresses⟩ := decodeRow_ok rowRead
  dsimp only at step
  by_cases directory : (version == 2 && dir.isAbsolute && store == dir.toString) = true
  · simp only [directory, ↓reduceIte] at step
    by_cases validMeta : (validBasename name && !hash.isEmpty && refs.all validBasename) = true
    · simp only [validMeta, ↓reduceIte, Pure.pure, Except.pure] at step
      cases step
      simp only [Bool.and_eq_true, beq_iff_eq] at directory
      obtain ⟨⟨rfl, _⟩, rfl⟩ := directory
      refine ⟨_, ?_, rfl⟩
      refine ⟨declared, format, hashed, sized, refs, addresses, ?_⟩
      intro target
      simp [Metadata.normalized, Std.TreeSet.mem_ofList]
    · simp [validMeta, bind, Except.bind, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at step
  · simp [directory, bind, Except.bind, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at step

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
