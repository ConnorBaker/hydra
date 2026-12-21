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
    obtain ⟨result, first, rest⟩ := except_bind_ok ok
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

private theorem decodeObj_ok {α : Type} {j : Json}
    {f : Hydra.Config.JsonObj → Hydra.Config.Validate String α} {x : α}
    (h : Hydra.Config.decodeObj j f = .ok x) :
    ∃ obj, j = .obj obj ∧ f obj = .ok x := by
  obtain ⟨obj, hObj, hVal⟩ := except_bind_ok h
  cases j <;> simp [Json.getObj?] at hObj
  cases hObj
  cases hv : f obj <;> simp [hv, Hydra.Config.Validate.toExceptString, Hydra.Config.Validate.toExcept] at hVal
  exact ⟨obj, rfl, hv.trans (congrArg Hydra.Config.Validate.ok hVal)⟩

private theorem vseq_ok {α β : Type} {vf : Hydra.Config.Validate String (α → β)}
    {va : Hydra.Config.Validate String α} {y : β}
    (h : (vf <*> va) = .ok y) : ∃ fn arg, vf = .ok fn ∧ va = .ok arg ∧ fn arg = y := by
  cases vf <;> cases va <;> simp [Seq.seq, Hydra.Config.Validate.seq] at h
  exact ⟨_, _, rfl, rfl, h⟩

private theorem fieldWith_ok {α : Type} {obj : Hydra.Config.JsonObj} {k : String}
    {p : Json → Except String α} {v : α}
    (hf : Hydra.Config.fieldWith obj k (Hydra.Config.Validate.ofExcept ∘ p) = .ok v) :
    ∃ raw, obj.get? k = some raw ∧ p raw = .ok v := by
  unfold Hydra.Config.fieldWith at hf
  cases hk : obj.get? k with
  | none => simp [hk, Hydra.Config.Validate.fail] at hf
  | some raw =>
    cases hp : p raw <;> simp [hk, hp, Hydra.Config.Validate.ofExcept, Hydra.Config.Validate.mapErrors] at hf
    exact ⟨raw, rfl, hf ▸ hp⟩

private theorem field_ok {α : Type} [FromJson α] {obj : Hydra.Config.JsonObj} {k : String} {v : α}
    (hf : Hydra.Config.field obj k = .ok v) : (Json.obj obj).getObjValAs? α k = .ok v := by
  unfold Hydra.Config.field at hf
  obtain ⟨raw, hk, hp⟩ := fieldWith_ok hf
  simpa [Json.getObjValAs?, Json.getObjValD, Json.getObjVal?, hk, Pure.pure, Except.pure,
    Except.toOption] using hp

private theorem decodeInfo_ok {doc : Json} {info : Hydra.Config.JsonObj}
    (h : (Hydra.Config.decodeObj doc fun obj =>
      Hydra.Config.fieldWith obj "info" (Hydra.Config.Validate.ofExcept ∘ Json.getObj?)) = .ok info) :
    ∃ obj, doc.getObjVal? "info" = .ok obj ∧ obj.getObj? = .ok info := by
  obtain ⟨dObj, rfl, hv⟩ := decodeObj_ok h
  obtain ⟨obj, hGet, hInfo⟩ := fieldWith_ok hv
  exact ⟨obj, by simp [Json.getObjVal?, hGet]; rfl, hInfo⟩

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
  obtain ⟨rObj, rfl, hv⟩ := decodeObj_ok h
  rcases vseq_ok hv with ⟨_, _, h4, f5, hEq⟩
  rcases vseq_ok h4 with ⟨_, _, h3, f4, rfl⟩
  rcases vseq_ok h3 with ⟨_, _, h2, f3, rfl⟩
  rcases vseq_ok h2 with ⟨_, _, h1, f2, rfl⟩
  cases h1' : Hydra.Config.field (α := String) rObj "storeDir" <;>
    simp [h1', Functor.map, Hydra.Config.Validate.map] at h1
  subst h1; cases hEq
  exact ⟨field_ok h1', field_ok f2, field_ok f3, field_ok f4, field_ok f5⟩

/-- Success of the installed decoder entails exact direct reference
membership, not just reachability or internal closure. -/
public theorem readMetadata_rows {dir : System.FilePath} {raw : String} {table : Table}
    (ok : readMetadata dir raw = .ok table) : Decoded dir raw table := by
  unfold readMetadata at ok
  obtain ⟨doc, parsed, ok⟩ := except_bind_ok ok
  obtain ⟨info, infoRead, ok⟩ := except_bind_ok ok
  obtain ⟨obj, selected, rows⟩ := decodeInfo_ok infoRead
  obtain ⟨out, loop, done⟩ := except_bind_ok ok
  cases done
  refine ⟨doc, obj, info, parsed, selected, rows, ?_⟩
  intro path
  have h := rows_ok (dir := dir) loop ?_ path
  · simp only [Std.TreeMap.getElem?_emptyc] at h
    cases found : info.toArray.toList.reverse.find? (fun x => (dir / x.1).toString == path) <;>
      rw [found] at h <;> exact h
  rintro ⟨name, rawRow⟩ acc result step
  obtain ⟨⟨store, version, hash, size, refs⟩, rowRead, step⟩ := except_bind_ok step
  obtain ⟨declared, format, hashed, sized, addresses⟩ := decodeRow_ok rowRead
  dsimp only at step
  by_cases directory : (version == 2 && dir.isAbsolute && store == dir.toString) = true <;>
    by_cases validMeta : (validBasename name && !hash.isEmpty && refs.all validBasename) = true <;>
    simp [directory, validMeta, bind, Except.bind, Pure.pure, Except.pure,
      throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at step
  cases step
  simp only [Bool.and_eq_true, beq_iff_eq] at directory
  obtain ⟨⟨rfl, _⟩, rfl⟩ := directory
  refine ⟨_, ⟨declared, format, hashed, sized, refs, addresses, fun target => by
    simp [Metadata.normalized, Std.TreeSet.mem_ofList]⟩, rfl⟩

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
