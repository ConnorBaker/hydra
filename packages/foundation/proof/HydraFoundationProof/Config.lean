module

public import HydraFoundation.Config
import Std.Data.TreeMap.Raw.Lemmas
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic

/-! Proof lemmas for `Hydra.Config` JSON object decoders and `Lean.Json` field
lookup preservation across `erase`. Mathlib-free. -/

namespace Hydra.Config

open Lean (Json FromJson fromJson?)

/-- If `Hydra.Config.field obj key = .ok v`, then `(Json.obj obj).getObjValAs? α key = .ok v`. -/
public theorem field_getObjValAs {α : Type} [FromJson α]
    {obj : JsonObj} {key : String} {v : α}
    (hv : field obj key = .ok v) :
    (Json.obj obj).getObjValAs? α key = .ok v := by
  unfold field fieldWith at hv
  cases hit : Std.TreeMap.Raw.get? obj key with
  | none =>
    rw [Std.TreeMap.Raw.get?_eq_getElem?] at hit
    simp [hit, Validate.fail] at hv
  | some raw =>
    simp only [hit] at hv
    cases p : fromJson? (α := α) raw with
    | error e =>
      simp only [p, Validate.ofExcept, Validate.mapErrors] at hv
      cases hv
    | ok a =>
      have hv' : Validate.ok a = (Validate.ok v : Validate String α) := by
        simpa only [p, Validate.ofExcept, Validate.mapErrors] using hv
      have hav : a = v := Validate.ok.inj hv'
      subst hav
      rw [Std.TreeMap.Raw.get?_eq_getElem?] at hit
      simp [Json.getObjValAs?, Json.getObjValD, Json.getObjVal?, hit, pure, Except.pure,
        Except.toOption, Option.getD, p]

/-- If `Hydra.Config.field obj key = .ok v` at type `Json`, then
`(Json.obj obj).getObjVal? key = .ok v`. -/
public theorem field_getObjVal {obj : JsonObj} {key : String} {v : Json}
    (hv : field obj key = .ok v) :
    (Json.obj obj).getObjVal? key = .ok v := by
  unfold field fieldWith at hv
  cases hit : Std.TreeMap.Raw.get? obj key with
  | none =>
    rw [Std.TreeMap.Raw.get?_eq_getElem?] at hit
    simp [hit, Validate.fail] at hv
  | some raw =>
    have hv' : Validate.ok raw = (Validate.ok v : Validate String Json) := by
      simpa only [hit, fromJson?, FromJson.fromJson?, Validate.ofExcept, Validate.mapErrors] using hv
    have hr : raw = v := Validate.ok.inj hv'
    subst hr
    rw [Std.TreeMap.Raw.get?_eq_getElem?] at hit
    simp [Json.getObjVal?, hit, pure, Except.pure]

/-- If `decodeObj json (field · key) = .ok v`, then `json.getObjValAs? α key = .ok v`. -/
public theorem decodeObj_field_ok {α : Type} [FromJson α]
    {json : Json} {key : String} {v : α}
    (ok : decodeObj json (field · key) = .ok v) :
    json.getObjValAs? α key = .ok v := by
  unfold decodeObj at ok
  cases isObj : json.getObj? with
  | error e => simp [isObj, Bind.bind, Except.bind] at ok
  | ok obj =>
    simp only [isObj, Bind.bind, Except.bind] at ok
    cases json <;> simp [Json.getObj?] at isObj
    cases isObj
    cases fv : field (α := α) obj key <;>
      simp [Validate.toExceptString, Validate.toExcept, fv] at ok
    subst ok
    exact field_getObjValAs fv

/-- If `decodeObj json (fun obj => Prod.mk <$> field obj k1 <*> field obj k2) = .ok (v1, v2)`,
then `json` is an object whose fields `k1` and `k2` decode to `v1` and `v2`. -/
public theorem decodeObj_pair_ok {α β : Type} [FromJson α] [FromJson β]
    {json : Json} {k1 k2 : String} {v1 : α} {v2 : β}
    (ok : (decodeObj json fun obj => Prod.mk <$> field obj k1 <*> field obj k2) = .ok (v1, v2)) :
    ∃ obj, json = .obj obj ∧ field obj k1 = .ok v1 ∧ field obj k2 = .ok v2 := by
  unfold decodeObj at ok
  cases isObj : json.getObj? with
  | error e => simp [isObj, Bind.bind, Except.bind] at ok
  | ok obj =>
    simp only [isObj, Bind.bind, Except.bind] at ok
    cases json <;> simp [Json.getObj?] at isObj
    cases isObj
    dsimp only [Functor.map, Validate.map, Seq.seq, Validate.seq,
      Validate.toExceptString, Validate.toExcept] at ok
    cases f1 : field (α := α) obj k1 with
    | error e1 =>
      cases f2 : field (α := β) obj k2 <;> simp [f1, f2] at ok
    | ok a =>
      cases f2 : field (α := β) obj k2 with
      | error e2 => simp [f1, f2] at ok
      | ok b =>
        simp [f1, f2] at ok
        obtain ⟨rfl, rfl⟩ := ok
        exact ⟨obj, rfl, f1, f2⟩

end Hydra.Config

namespace Lean.Json

/-- Erasing key `k` from a well-formed JSON object preserves `getObjVal?` at any distinct key `j ≠ k`. -/
public theorem getObjVal?_erase_ne {obj : Hydra.Config.JsonObj} (hwf : obj.WF)
    {k j : String} (hne : j ≠ k) :
    (Json.obj (obj.erase k)).getObjVal? j = (Json.obj obj).getObjVal? j := by
  have hcmp : compare k j ≠ .eq := fun h => hne (Std.LawfulEqCmp.compare_eq_iff_eq.mp h).symm
  have hget : (obj.erase k).get? j = obj.get? j := by
    rw [Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.get?_eq_getElem?,
      Std.TreeMap.Raw.getElem?_erase hwf]
    simp [hcmp]
  simp only [Json.getObjVal?, hget]

/-- Erasing key `k` from a well-formed JSON object preserves `getObjValD` at any distinct key `j ≠ k`. -/
public theorem getObjValD_erase_ne {obj : Hydra.Config.JsonObj} (hwf : obj.WF)
    {k j : String} (hne : j ≠ k) :
    (Json.obj (obj.erase k)).getObjValD j = (Json.obj obj).getObjValD j := by
  simp [Json.getObjValD, getObjVal?_erase_ne hwf hne]

/-- Erasing key `k` from a well-formed JSON object preserves `getObjValAs?` at any distinct key `j ≠ k`. -/
public theorem getObjValAs?_erase_ne {α : Type} [FromJson α]
    {obj : Hydra.Config.JsonObj} (hwf : obj.WF) {k j : String} (hne : j ≠ k) :
    (Json.obj (obj.erase k)).getObjValAs? α j = (Json.obj obj).getObjValAs? α j := by
  simp [Json.getObjValAs?, getObjValD_erase_ne hwf hne]

end Lean.Json