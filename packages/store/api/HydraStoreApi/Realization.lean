module

public import Mathlib.Data.Set.Operations

/-! Joint observations of named outputs of a realization witness, and
resolution of output-name chains in a fixed selection of witnesses.
-/

namespace Hydra.Realization

variable {A B : Type*}

/-- Querying the outputs independently preserves the joint answer exactly
when every recombination of outputs from two admissible pairs is admissible. -/
public theorem independent_projections_exact_iff (joint : Set (A × B)) :
    (Prod.fst '' joint) ×ˢ (Prod.snd '' joint) = joint ↔
      ∀ x ∈ joint, ∀ y ∈ joint, (x.1, y.2) ∈ joint := by
  constructor
  · intro equal x hx y hy
    rw [← equal]
    exact ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
  · intro recombine
    apply Set.ext
    rintro ⟨a, b⟩
    constructor
    · rintro ⟨⟨x, hx, ha⟩, ⟨y, hy, hb⟩⟩
      simpa only [ha, hb] using recombine x hx y hy
    · intro hp
      exact ⟨⟨(a, b), hp, rfl⟩, ⟨(a, b), hp, rfl⟩⟩

/-- The two equal-coordinate Boolean pairs permit a mixed pair in the
product of their projections. No admissible pair witnesses that answer. -/
public theorem independent_projections_can_add_outcomes :
    ∃ joint : Set (Bool × Bool),
      (false, true) ∈ (Prod.fst '' joint) ×ˢ (Prod.snd '' joint) ∧
      (false, true) ∉ joint := by
  let joint : Set (Bool × Bool) := {pair | pair.1 = pair.2}
  refine ⟨joint, ⟨⟨(false, false), rfl, rfl⟩, ⟨(true, true), rfl, rfl⟩⟩, ?_⟩
  intro included
  change false = true at included
  exact Bool.noConfusion included

/-- The named outputs of the selected witness for each derivation, when available. -/
public abbrev Interpretation (Derivation Name Artifact : Type*) :=
  Derivation → Option (Name → Option Artifact)

namespace Interpretation

variable {Derivation Name Artifact : Type*}

/-- The selected witness's output at this name. -/
public def output (interpretation : Interpretation Derivation Name Artifact)
    (derivation : Derivation) (name : Name) : Option Artifact :=
  (interpretation derivation).bind fun outputs => outputs name

/-- Output observation selects a bundle and reads the requested name from it. -/
public theorem output_eq (interpretation : Interpretation Derivation Name Artifact)
    (derivation : Derivation) (name : Name) :
    interpretation.output derivation name = (interpretation derivation).bind (· name) := by
  rw [output]

/-- The extended interpretation preserves every already observed output. -/
public def Extends (base extended : Interpretation Derivation Name Artifact) : Prop :=
  ∀ derivation name artifact,
    base.output derivation name = some artifact → extended.output derivation name = some artifact

/-- Consistent extension is checked on observed outputs. -/
public theorem extends_iff (base extended : Interpretation Derivation Name Artifact) :
    base.Extends extended ↔ ∀ derivation name artifact,
      base.output derivation name = some artifact → extended.output derivation name = some artifact := by
  rw [Extends]

/-- Follow each named output as a generated derivation, in lookup order. The
caller supplies a fixed interpretation of artifacts as derivations. -/
public def resolveChain (interpretation : Interpretation Derivation Name Artifact)
    (asDerivation : Artifact → Option Derivation) (root : Derivation) (chain : List Name) :
    Option Derivation :=
  chain.foldlM (fun derivation name => (interpretation.output derivation name).bind asDerivation) root

public theorem resolveChain_nil (interpretation : Interpretation Derivation Name Artifact)
    (asDerivation : Artifact → Option Derivation) (root : Derivation) :
    interpretation.resolveChain asDerivation root [] = some root := by
  rw [resolveChain, List.foldlM_nil]
  rfl

public theorem resolveChain_cons (interpretation : Interpretation Derivation Name Artifact)
    (asDerivation : Artifact → Option Derivation) (root : Derivation)
    (name : Name) (chain : List Name) :
    interpretation.resolveChain asDerivation root (name :: chain) =
      ((interpretation.output root name).bind asDerivation).bind
        (fun next => interpretation.resolveChain asDerivation next chain) := by
  unfold resolveChain
  exact List.foldlM_cons

/-- Resolving concatenated chains is partial function composition. -/
public theorem resolveChain_append (interpretation : Interpretation Derivation Name Artifact)
    (asDerivation : Artifact → Option Derivation) (root : Derivation) (first second : List Name) :
    interpretation.resolveChain asDerivation root (first ++ second) =
      (interpretation.resolveChain asDerivation root first).bind
        (fun next => interpretation.resolveChain asDerivation next second) := by
  unfold resolveChain
  exact List.foldlM_append

/-- A successful chain keeps its result when observed output bindings are preserved. -/
public theorem resolveChain_stable {base extended : Interpretation Derivation Name Artifact}
    (extension : base.Extends extended) (asDerivation : Artifact → Option Derivation)
    (root : Derivation) (chain : List Name) {result : Derivation}
    (resolved : base.resolveChain asDerivation root chain = some result) :
    extended.resolveChain asDerivation root chain = some result := by
  induction chain generalizing root with
  | nil => simpa only [resolveChain_nil] using resolved
  | cons name chain ih =>
    rw [resolveChain_cons] at resolved ⊢
    obtain ⟨next, first, rest⟩ := Option.bind_eq_some_iff.mp resolved
    obtain ⟨artifact, observed, interpreted⟩ := Option.bind_eq_some_iff.mp first
    exact Option.bind_eq_some_iff.mpr
      ⟨next, Option.bind_eq_some_iff.mpr ⟨artifact, extension root name artifact observed, interpreted⟩,
        ih next rest⟩

/-- Select the terminal output after following the chain of generated derivations. -/
public def resolveOutput (interpretation : Interpretation Derivation Name Artifact)
    (asDerivation : Artifact → Option Derivation) (root : Derivation) (chain : List Name)
    (name : Name) : Option Artifact :=
  (interpretation.resolveChain asDerivation root chain).bind fun derivation =>
    interpretation.output derivation name

/-- The terminal observation composes derivation resolution with output lookup. -/
public theorem resolveOutput_eq (interpretation : Interpretation Derivation Name Artifact)
    (asDerivation : Artifact → Option Derivation) (root : Derivation) (chain : List Name)
    (name : Name) :
    interpretation.resolveOutput asDerivation root chain name =
      (interpretation.resolveChain asDerivation root chain).bind (interpretation.output · name) := by
  rw [resolveOutput]

public theorem resolveOutput_append (interpretation : Interpretation Derivation Name Artifact)
    (asDerivation : Artifact → Option Derivation) (root : Derivation) (first second : List Name)
    (name : Name) :
    interpretation.resolveOutput asDerivation root (first ++ second) name =
      (interpretation.resolveChain asDerivation root first).bind
        (fun next => interpretation.resolveOutput asDerivation next second name) := by
  simp only [resolveOutput, resolveChain_append, Option.bind_assoc]

/-- Extension preserves a selected terminal output under the same derivation interpretation. -/
public theorem resolveOutput_stable {base extended : Interpretation Derivation Name Artifact}
    (extension : base.Extends extended) (asDerivation : Artifact → Option Derivation)
    (root : Derivation) (chain : List Name) (name : Name) {result : Artifact}
    (resolved : base.resolveOutput asDerivation root chain name = some result) :
    extended.resolveOutput asDerivation root chain name = some result := by
  unfold resolveOutput at resolved ⊢
  obtain ⟨derivation, reached, observed⟩ := Option.bind_eq_some_iff.mp resolved
  exact Option.bind_eq_some_iff.mpr
    ⟨derivation, resolveChain_stable extension asDerivation root chain reached,
      extension derivation name result observed⟩

end Interpretation

end Hydra.Realization
