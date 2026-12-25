module

/-! Reusable opaque capability wrapper helper for encapsulating internal
representations behind an abstract carrier type. Zero external dependencies. -/

namespace Hydra.Opaque

universe u

/-- Minimal zero-dependency bijection between an internal representation and a carrier type. -/
public structure Bijection (α : Type u) (β : Type u) where
  /-- Forward map from internal representation to carrier. -/
  toCarrier : α → β
  /-- Inverse map from carrier back to internal representation. -/
  ofCarrier : β → α
  /-- `ofCarrier` is a left inverse of `toCarrier`. -/
  left_inv : ∀ x, ofCarrier (toCarrier x) = x
  /-- `ofCarrier` is a right inverse of `toCarrier`. -/
  right_inv : ∀ y, toCarrier (ofCarrier y) = y

namespace Bijection

/-- Identity bijection. -/
public def refl (α : Type u) : Bijection α α where
  toCarrier := id
  ofCarrier := id
  left_inv _ := rfl
  right_inv _ := rfl

end Bijection

/-- An abstract carrier type paired with a bijection back to its internal
representation. Intended for initializing a `private opaque` binding:
```lean
private opaque myRep : Representation MyInternal := .id _
public def MyCap := myRep.carrier
``` -/
public structure Representation (α : Type u) where
  /-- Abstract carrier type exposed through a module's public alias. -/
  carrier : Type u
  /-- Bijection between the internal representation and the opaque carrier. -/
  equiv : Bijection α carrier

namespace Representation

/-- Trivial identity representation for initializing a `private opaque` binding. -/
public def id (α : Type u) : Representation α :=
  ⟨α, .refl α⟩

/-- Wrap an internal representation value into the opaque carrier. -/
public def wrap {α : Type u} (rep : Representation α) (value : α) : rep.carrier :=
  rep.equiv.toCarrier value

/-- Unwrap an opaque carrier value back into its internal representation. -/
public def unwrap {α : Type u} (rep : Representation α) (value : rep.carrier) : α :=
  rep.equiv.ofCarrier value

@[simp]
public theorem unwrap_wrap {α : Type u} (rep : Representation α) (value : α) :
    rep.unwrap (rep.wrap value) = value :=
  rep.equiv.left_inv value

@[simp]
public theorem wrap_unwrap {α : Type u} (rep : Representation α) (value : rep.carrier) :
    rep.wrap (rep.unwrap value) = value :=
  rep.equiv.right_inv value

end Representation

end Hydra.Opaque
