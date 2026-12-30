module

/-! Reusable opaque capability wrapper helper for encapsulating internal
representations behind an abstract carrier type. Zero external dependencies. -/

namespace Hydra.Opaque

universe u

/-- A type hidden behind an opaque constant, with a lossless interface.
Keep that constant private if the module must control construction. -/
public structure Representation (α : Type u) where
  carrier : Type u
  wrap : α → carrier
  unwrap : carrier → α
  left : Function.LeftInverse unwrap wrap
  right : Function.RightInverse unwrap wrap

namespace Representation

/-- Initialize a fresh opaque representation without changing the data. -/
public def id (α : Type u) : Representation α := ⟨α, fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩

@[simp]
public theorem unwrap_wrap {α : Type u} (rep : Representation α) (value : α) :
    rep.unwrap (rep.wrap value) = value :=
  rep.left value

@[simp]
public theorem wrap_unwrap {α : Type u} (rep : Representation α) (value : rep.carrier) :
    rep.wrap (rep.unwrap value) = value :=
  rep.right value

end Representation

end Hydra.Opaque
