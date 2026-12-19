module

/-! Pure joint request/certificate acceptance predicate. -/

namespace Hydra.Protocol.JointObservation

/-- The logical reply cites the exact request. No wire echo is prescribed. -/
@[expose] public def Accepts {Q R : Type} (check : Q → R → Bool) (q : Q) (answer : Q × R) : Prop :=
  answer.1 = q ∧ check q answer.2 = true

end Hydra.Protocol.JointObservation
