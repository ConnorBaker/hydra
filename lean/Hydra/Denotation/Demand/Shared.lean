module

public import Hydra.Denotation.FiniteSupport

/-! A package is ready when all its prerequisites are justified in one context. -/

namespace Hydra.Demand.Shared

public inductive Input where
  | compiler | library
  deriving DecidableEq

public inductive Package where
  | a | b | c
  deriving DecidableEq

@[expose] public def prerequisites : Package → List Input
  | .a => [.compiler]
  | .b => [.compiler, .library]
  | .c => [.library]

@[expose] public def ready : Demand Input Package :=
  Demand.ofSupports fun p => {(prerequisites p).toFinset}

@[expose] public def packages : List Package := [.a, .b, .c]

@[expose] public def edges : List (Input × Package) :=
  packages.flatMap fun p => (prerequisites p).map (·, p)

/-- The diagram includes exactly the inputs whose omission blocks a package. -/
public theorem edge_iff (i : Input) (p : Package) :
    (i, p) ∈ edges ↔ p ∉ ready {j | j ≠ i} := by
  have all : p ∈ packages := by cases p <;> simp [packages]
  simp [edges, all, ready, Demand.mem_ofSupports, Set.subset_def]

/-- Once the compiler is accepted, the library is the sole remaining
prerequisite for both B and C. A is already ready. -/
public theorem after_compiler (later : Set Input) (p : Package) :
    p ∈ ready.residual {.compiler} later ↔ p = .a ∨ .library ∈ later := by
  cases p <;> simp [ready, Demand.residual_apply, Demand.mem_ofSupports,
    prerequisites, Set.subset_def]

/-- With the library alone, the missing compiler blocks A and B. -/
public theorem library_only : ready {.library} = {.c} := by
  ext p
  cases p <;> simp [ready, Demand.mem_ofSupports, prerequisites, Set.subset_def]

end Hydra.Demand.Shared
