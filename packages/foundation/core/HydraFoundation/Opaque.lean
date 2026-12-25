module

public import Mathlib.Logic.Equiv.Defs

/-! Reusable opaque capability wrapper helper for encapsulating internal
representations behind an abstract carrier type. -/

namespace Hydra.Opaque

universe u

/-- An abstract carrier type paired with an equivalence back to its internal
representation. Intended for initializing a `private opaque` binding:
```lean
private opaque myRep : Representation MyInternal := .id _
public def MyCap := myRep.carrier
``` -/
public structure Representation (α : Type u) where
  /-- Abstract carrier type exposed through a module's public alias. -/
  carrier : Type u
  /-- Equivalence between the internal representation and the opaque carrier. -/
  equiv : α ≃ carrier

namespace Representation

/-- Trivial identity representation for initializing a `private opaque` binding. -/
public def id (α : Type u) : Representation α :=
  ⟨α, Equiv.refl α⟩

/-- Wrap an internal representation value into the opaque carrier. -/
public def wrap {α : Type u} (rep : Representation α) (value : α) : rep.carrier :=
  rep.equiv value

/-- Unwrap an opaque carrier value back into its internal representation. -/
public def unwrap {α : Type u} (rep : Representation α) (value : rep.carrier) : α :=
  rep.equiv.symm value

@[simp]
public theorem unwrap_wrap {α : Type u} (rep : Representation α) (value : α) :
    rep.unwrap (rep.wrap value) = value :=
  rep.equiv.symm_apply_apply value

@[simp]
public theorem wrap_unwrap {α : Type u} (rep : Representation α) (value : rep.carrier) :
    rep.wrap (rep.unwrap value) = value :=
  rep.equiv.apply_symm_apply value

end Representation

end Hydra.Opaque
