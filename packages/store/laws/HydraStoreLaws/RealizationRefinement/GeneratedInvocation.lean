module

public import HydraStoreLaws.RealizationRefinement.Invocation
import all HydraStoreLaws.RealizationRefinement.Invocation
import all HydraStore.RealizationObservations
import all HydraNix.Direct
import all HydraNix.Realization
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! Trace a single dynamic derivation through the producer's named output,
the generated document read and the nested Nix command. -/

namespace Hydra.Agent.NixInvocation

open Hydra.Store Hydra.Evaluator Hydra.Store.Realization

local notation "World" => ST.Internal.Void IO.RealWorld

variable {nix dir : System.FilePath} {origin target : Nix.Client} {job : Iets.Job}
  {name terminal : String} {additional : List String} {s t : World} {result : GeneratedResult}

private theorem oneStep {root : Bundle} {report : GeneratedReport} {chain : ChainObservation}
    (ok : observeGeneratedChain root [report] = .ok chain) :
    observeGeneratedBuild root report.outputName report.document report.report = .ok chain.terminal := by
  unfold observeGeneratedChain at ok
  cases init : (Observations.empty root.client root.storeDir).accept root <;> rw [init] at ok
  · cases ok
  rename_i initial
  simp only [Bind.bind, Except.bind, observeChain] at ok
  cases step : observeGeneratedBuild root report.outputName report.document report.report <;>
    rw [step] at ok
  · cases ok
  rename_i child
  dsimp only at ok
  cases added : initial.accept child <;> rw [added] at ok <;> cases ok
  rfl

/-- A staged producer, a query of its chosen child at the target, then
one nested build at that target. Each command starts where the last ended.
The synthetic child requests validate all terminal names against one child
document. They supply no second evaluation or execution authority. -/
public def Generated (nix : System.FilePath) (origin target : Nix.Client)
    (dir : System.FilePath) (job : Iets.Job) (name terminal : String)
    (s t : World) (result : GeneratedResult) (additional : List String := []) : Prop :=
  let child := result.chain.terminal.derivationPath
  let outputs := String.intercalate "," (terminal :: additional)
  ∃ a b read build,
    Built nix origin target dir job name none s a result.producer ∧
    result.producer.output? name = some child ∧
    IO.Process.output (command nix target #["derivation", "show", "--", child]) none a =
      .ok read b ∧ read.exitCode = 0 ∧
    (∃ selected : DerivationEvidence.Request dir ⟨child, #[(terminal, none)]⟩ terminal,
      ∃ obs : ObservedDerivation target selected,
        DerivationEvidence.request dir ⟨child, #[(terminal, none)]⟩ terminal = .ok selected ∧
        interpretDerivation target selected read.stdout = .ok obs ∧
        obs.document = result.report.document) ∧
    checkAdditionalOutputs dir child terminal additional result.report.document = .ok () ∧
    IO.Process.output (command nix target #["build", "--no-link", "--json", "--",
      s!"{job.drvPath}^{name}^{outputs}"]) none b = .ok build t ∧ build.exitCode = 0 ∧
    result.report.report = build.stdout ∧ result.report.outputName = name ∧
    observeGeneratedChain result.producer [result.report] = .ok result.chain ∧
    result.chain.terminal.output? terminal = some result.path ∧
    result.requested = terminal :: additional ∧
    ∀ n ∈ additional, (result.chain.terminal.output? n).isSome

/-- A successful generated call identifies the actual three operations and
the one report supplying all selected terminal paths. -/
public theorem generated
    (ok : realizeGenerated nix origin target dir job name terminal additional s = .ok result t) :
    Generated nix origin target dir job name terminal s t result additional := by
  unfold realizeGenerated at ok
  obtain ⟨root, a, producer, ok⟩ := Hydra.EST.bind_ok.mp ok
  cases found : root.output? name <;> rw [found] at ok
  · cases ok
  rename_i child
  obtain ⟨selected, _, chose, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨valid, rfl⟩ := decoded chose
  obtain ⟨obs, b, queried, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨read, query, zero, checkedDoc⟩ := checked queried
  obtain ⟨more, _, checkedMore, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨validated, rfl⟩ := decoded checkedMore
  cases more
  obtain ⟨build, _, nested, ok⟩ := Hydra.EST.bind_ok.mp ok
  split at ok
  case isFalse => obtain ⟨_, _, threw, _⟩ := Hydra.EST.bind_ok.mp ok; cases threw
  rename_i good
  obtain ⟨chain, _, traced, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨accepted, rfl⟩ := decoded traced
  have same := Bundle.generatedDerivation_output (observeGeneratedBuild_sound (oneStep accepted)).1
  have eq : child = chain.terminal.derivationPath := Option.some.inj (found.symm.trans same)
  subst child
  cases resolved : chain.terminal.output? terminal <;> rw [resolved] at ok
  · cases ok
  dsimp only at ok
  split at ok
  case isFalse => cases ok
  rename_i complete
  cases ok
  exact ⟨a, b, read, build, realized producer, found, query, zero,
    ⟨selected, obs, valid, checkedDoc, rfl⟩, validated, nested, eq_of_beq good, rfl, rfl,
    accepted, resolved, rfl, complete⟩

private theorem bind_ok {α β : Type} {x : Except String α} {f : α → Except String β}
    {y : β} (ok : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error => cases ok
  | ok a => exact ⟨a, rfl, ok⟩

/-- The single nested report itself identifies the producer, the name
used to reach the child and the generated path. Matching paths alone
cannot substitute for a different producer output. -/
public theorem Generated.nested (run : Generated nix origin target dir job name terminal s t result additional) :
    ∃ array row source, Lean.Json.parse result.report.report = .ok array ∧
      array.getArr? = .ok #[row] ∧ row.getObjVal? "drvPath" = .ok source ∧
      source.getObjValAs? String "drvPath" = .ok job.drvPath ∧
      source.getObjValAs? String "output" = .ok name ∧
      source.getObjValAs? String "outputPath" = .ok result.chain.terminal.derivationPath := by
  obtain ⟨_, _, _, _, producer, _, _, _, _, _, _, _, _, output, accepted, _⟩ := run
  have step := oneStep accepted
  have identified := (observeGeneratedBuild_sound step).1
  unfold observeGeneratedBuild at step
  rw [identified] at step
  obtain ⟨_, parsed, _⟩ := bind_ok step
  unfold checkGeneratedReport at parsed
  obtain ⟨row, single, parsed⟩ := bind_ok parsed
  obtain ⟨source, got, parsed⟩ := bind_ok parsed
  obtain ⟨_, root, parsed⟩ := bind_ok parsed
  obtain ⟨_, selected, parsed⟩ := bind_ok parsed
  obtain ⟨_, path, parsed⟩ := bind_ok parsed
  split at parsed
  case isFalse => cases parsed
  rename_i check
  simp only [Bool.and_eq_true, beq_iff_eq] at check
  rw [check.1.1, producer.selection.1] at root
  rw [check.1.2, output] at selected
  rw [check.2] at path
  unfold readSingleReport at single
  obtain ⟨array, json, single⟩ := bind_ok single
  obtain ⟨rows, arr, single⟩ := bind_ok single
  rcases rows with ⟨_ | ⟨_, _ | _⟩⟩ <;> cases single
  exact ⟨array, _, source, json, arr, got, root, selected, path⟩

/-- The target query and the producer's selected output identify the
terminal derivation in the joint table. The requested output lookup there
returns the path supplied by the nested command. -/
public theorem Generated.lookup (run : Generated nix origin target dir job name terminal s t result additional) :
    result.producer.generatedDerivation? name result.report.document =
      some result.chain.terminal.derivationPath ∧
    result.chain.terminal.client = target ∧ result.chain.terminal.storeDir = dir ∧
    result.chain.observed.interpretation.resolveOutput result.chain.observed.asDerivation
      job.drvPath [name] terminal = some result.path := by
  obtain ⟨_, _, _, _, producer, _, _, _, _, _, _, _, _, output, accepted, path, _⟩ := run
  obtain ⟨identified, client, directory⟩ := observeGeneratedBuild_sound (oneStep accepted)
  obtain ⟨root, scope, store, _⟩ := producer.selection
  rw [output] at identified
  refine ⟨identified, client.trans scope, directory.trans store, ?_⟩
  simpa only [root, List.map_cons, List.map_nil, output] using
    observeGeneratedChain_output accepted path

open Hydra.Realization Hydra.Realization.Acceptance

/-- The complete demand has one answer read from the nested report.
Under the resulting interpretation the joint answer is admissible exactly
when the evidence clears the input, root and policy checks. -/
public theorem Generated.joint_accepted_iff {I P : Type*}
    (run : Generated nix origin target dir job name terminal s t result additional)
    (policy : Policy (Evidence I String String String P)) (input : I)
    (e : Evidence I String String String P)
    (same : e.interpretation = result.chain.observed.interpretation) :
    let names : Set String := {n | n ∈ terminal :: additional}
    ∃ answer : names → String,
      (∀ n : names, result.chain.terminal.output? n = some (answer n)) ∧
      (answer ∈ admissibleResults (allowed policy input job.drvPath)
        result.chain.observed.asDerivation job.drvPath [name] names {e} ↔
        Accepts policy input job.drvPath e) := by
  obtain ⟨_, _, _, _, producer, _, _, _, _, _, _, _, _, output, accepted, path, _, complete⟩ := run
  let names : Set String := {n | n ∈ terminal :: additional}
  have present (n : names) : (result.chain.terminal.output? n).isSome := by
    rcases List.mem_cons.mp n.property with h | h
    · simp [h, path]
    · exact complete n h
  let answer (n : names) := (result.chain.terminal.output? n).get (present n)
  have read (n : names) : result.chain.terminal.output? n = some (answer n) :=
    (Option.some_get (present n)).symm
  refine ⟨answer, read, ?_⟩
  simpa only [producer.selection.1, List.map_cons, List.map_nil, output] using
    observeGeneratedChain_accepted_iff policy input e accepted same answer read

/-- For this actual invocation the exact requested terminal path is
supplied. Acceptance of its evidence still tests the original input,
producer root, validity, trust and freshness. -/
public theorem Generated.accepted_iff {I P : Type*}
    (run : Generated nix origin target dir job name terminal s t result additional)
    (policy : Policy (Evidence I String String String P)) (input : I)
    (e : Evidence I String String String P)
    (same : e.interpretation = result.chain.observed.interpretation) :
    (fun _ => result.path) ∈ admissibleResults (allowed policy input job.drvPath)
      result.chain.observed.asDerivation job.drvPath [name] {terminal} {e} ↔
      Accepts policy input job.drvPath e := by
  obtain ⟨_, _, _, _, producer, _, _, _, _, _, _, _, _, output, accepted, path, _⟩ := run
  have supplied := observeGeneratedChain_accepted_iff policy input e accepted same
    (names := {terminal}) (fun _ => result.path) (by
      rintro ⟨n, hn⟩
      rw [Set.mem_singleton_iff] at hn
      exact hn.symm ▸ path)
  simpa only [producer.selection.1, List.map_cons, List.map_nil, output] using supplied

end Hydra.Agent.NixInvocation
