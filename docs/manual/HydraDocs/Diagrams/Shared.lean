import HydraDocs.Diagrams.Flow

namespace HydraDocs.Shared

inductive Input where
  | compiler
  | library
  deriving DecidableEq

inductive Package where
  | a
  | b
  | c
  deriving DecidableEq

private def packages : List Package := [.a, .b, .c]

private def edges : List (Input × Package) :=
  [(.compiler, .a), (.compiler, .b), (.library, .b), (.library, .c)]

private abbrev Node := Input ⊕ Package

private def nodes : List Node := [.inl .compiler, .inl .library] ++ packages.map Sum.inr

example (n : Node) : n ∈ nodes := by
  cases n with
  | inl i => cases i <;> decide
  | inr p => cases p <;> decide

example : nodes.Nodup ∧ edges.Nodup := by decide

private def box : Node → Flow.Box
  | .inl .compiler => ⟨"Compiler", "finite-support-characterization", 170, 32, 140⟩
  | .inl .library  => ⟨"Library", "finite-support-characterization", 350, 32, 140⟩
  | .inr .a => ⟨"Package A", "finite-support-characterization", 80, 152, 140⟩
  | .inr .b => ⟨"Package B", "finite-support-characterization", 260, 152, 140⟩
  | .inr .c => ⟨"Package C", "finite-support-characterization", 440, 152, 140⟩

private def arrow (i : Input) (p : Package) : Flow.Route :=
  let source := (box (.inl i)).x
  let target := (box (.inr p)).x
  let offset : Int := if source < target then 45 else -45
  { title := "input", x := (source + target) / 2, y := 92, start := .bottom, finish := .top
    startOffset := offset, finishOffset := -offset }

def diagram : Flow.Graph :=
  Flow.graph 520 184 nodes edges box
    fun (i, p) => (.inl i, .inr p, arrow i p)

end HydraDocs.Shared
