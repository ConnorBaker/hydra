module

public import HydraStoreNixLaws.RealizationRefinement.Invocation
public import HydraNixLaws.Realization
import all HydraStoreNixLaws.RealizationRefinement.Invocation
import all HydraStore.RealizationObservations
import all HydraNix.Direct
import all HydraNix.Realization
import HydraFoundationProof.WP
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic

/-! Trace a single dynamic derivation through the producer's named output,
the generated document read and the nested Nix command. -/

namespace Hydra.Agent.NixInvocation

open Hydra.Store Hydra.Evaluator Hydra.Store.Realization
open Hydra.WP Std.WP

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

section
set_option experimental.vcgen true

/-- A successful generated call identifies the actual three operations and
the one report supplying all selected terminal paths. -/
public theorem generated
    (ok : realizeGenerated nix origin target dir job name terminal additional s = .ok result t) :
    Generated nix origin target dir job name terminal s t result additional := by
  apply Triple.of_ok ok
  unfold realizeGenerated
  vcgen
  subst_vars
  rename_i a hReal _ hFound hReq queried hObs hUnit hMore nested hBuild hZero hTraced hAll _ hRes
  cases hUnit
  obtain ⟨read, query, zero, checkedDoc⟩ := checked hObs
  have same := Bundle.generatedDerivation_output (observeGeneratedBuild_sound (oneStep hTraced)).1
  have eq : _ = chain.terminal.derivationPath := Option.some.inj (hFound.symm.trans same)
  cases eq
  exact ⟨a, queried, read, _, realized hReal, hFound, query, zero,
    ⟨selected, observed, hReq, checkedDoc, rfl⟩, hMore, hBuild, eq_of_beq hZero, rfl, rfl,
    hTraced, by assumption, rfl, hRes⟩

end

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
  obtain ⟨report, decoded, parsed⟩ := bind_ok parsed
  dsimp only at parsed
  split at parsed
  case isFalse => cases parsed
  rename_i check
  simp only [Bool.and_eq_true, beq_iff_eq] at check
  dsimp only [Lean.fromJson?] at decoded
  unfold instFromJsonGeneratedReport.fromJson at decoded
  obtain ⟨inner, hDrv, decoded⟩ := bind_ok decoded
  simp only [Except.mapError] at hDrv
  cases hGetDrv : row.getObjValAs? GeneratedDrvPath "drvPath" <;> rw [hGetDrv] at hDrv
  · cases hDrv
  cases hDrv
  simp only [Pure.pure, Except.pure, Except.ok.injEq] at decoded
  cases decoded
  cases hSource : row.getObjVal? "drvPath" with
  | error =>
    simp only [Lean.Json.getObjValAs?, Lean.Json.getObjValD, Option.getD, Except.toOption,
      hSource, Lean.fromJson?, instFromJsonGeneratedDrvPath.fromJson] at hGetDrv
    simp [Lean.Json.getObjVal?, Lean.Json.getStr?, Bind.bind, Except.bind,
      Except.mapError, throw] at hGetDrv
  | ok source =>
    have hDrv' : instFromJsonGeneratedDrvPath.fromJson source = .ok inner := by
      simpa [Lean.Json.getObjValAs?, Lean.Json.getObjValD, Option.getD, Except.toOption,
        hSource, Lean.fromJson?] using hGetDrv
    unfold instFromJsonGeneratedDrvPath.fromJson at hDrv'
    obtain ⟨rPath, hPath', hDrv'⟩ := bind_ok hDrv'
    simp only [Except.mapError] at hPath'
    cases hPath : source.getObjValAs? String "drvPath" <;> rw [hPath] at hPath'
    · cases hPath'
    cases hPath'
    obtain ⟨rOut, hOut', hDrv'⟩ := bind_ok hDrv'
    simp only [Except.mapError] at hOut'
    cases hOut : source.getObjValAs? String "output" <;> rw [hOut] at hOut'
    · cases hOut'
    cases hOut'
    cases hOutPath : source.getObjValAs? String "outputPath"
    · simp [hOutPath, Except.map, Except.mapError, Functor.map] at hDrv'
    · rename_i rOutPath
      simp [hOutPath, Except.map, Except.mapError, Functor.map] at hDrv'
      cases hDrv'
      cases parsed
      dsimp only at check
      have root : source.getObjValAs? String "drvPath" = .ok job.drvPath := by
        simpa [check.1.1, producer.selection.1] using hPath
      have selected : source.getObjValAs? String "output" = .ok name := by
        simpa [check.1.2, output] using hOut
      have path : source.getObjValAs? String "outputPath" = .ok result.chain.terminal.derivationPath := by
        simpa [check.2] using hOutPath
      unfold readSingleReport at single
      obtain ⟨array, json, single⟩ := bind_ok single
      obtain ⟨rows, arr, single⟩ := bind_ok single
      rcases rows with ⟨_ | ⟨_, _ | _⟩⟩ <;> cases single
      exact ⟨array, _, source, json, arr, hSource, root, selected, path⟩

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
