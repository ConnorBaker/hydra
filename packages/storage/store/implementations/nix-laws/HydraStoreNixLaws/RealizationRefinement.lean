module

public import HydraStore.RealizationObservations
public import HydraStoreNixLaws.RealizationObservations
public import HydraNixLaws.Realization
public import HydraStoreLaws.Execution.RealizationAcceptance
import all HydraStore.RealizationObservations
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

namespace Hydra.Store.Realization

open Hydra.Evaluator.DerivationJson
open Hydra.Realization (Interpretation)

/-- Executable contract for a caller combining separate worker selections
against a single terminal report. Current jobset reads observe a receiving
capture and optional origin attachments without this joint build input.
Every demanded name must be selected, and every selected name demanded.
A demanded sibling reported alongside a selection must also agree.
This check grants no authority to use the unselected outputs. -/
public def Bundle.checkDemand (terminal : Bundle) (names : List String) (calls : List Bundle) : Bool :=
  (calls.all fun worker =>
    worker.client.executable == terminal.client.executable && worker.client.store == terminal.client.store &&
    worker.storeDir == terminal.storeDir && worker.derivationPath == terminal.derivationPath &&
    worker.outputs.all (fun pair => names.contains pair.1 && terminal.output? pair.1 == some pair.2) &&
    worker.reportedOutputs.all (fun pair => !names.contains pair.1 || terminal.output? pair.1 == some pair.2)) &&
  names.all fun name => calls.any fun worker => (worker.output? name).isSome

/-- The checker requires complete coverage and compares paths by name,
independently of worker order, repeated selections or shared output paths. -/
public theorem Bundle.checkDemand_iff {terminal : Bundle} {names : List String} {calls : List Bundle} :
    terminal.checkDemand names calls = true ↔
      (∀ worker ∈ calls, worker.client = terminal.client ∧ worker.storeDir = terminal.storeDir ∧
        worker.derivationPath = terminal.derivationPath ∧
        (∀ name path, (name, path) ∈ worker.outputs →
          name ∈ names ∧ terminal.output? name = some path) ∧
        (∀ name path, (name, path) ∈ worker.reportedOutputs →
          name ∈ names → terminal.output? name = some path)) ∧
      ∀ name ∈ names, ∃ worker ∈ calls, (worker.output? name).isSome := by
  simp only [checkDemand, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    Array.all_eq_true_iff_forall_mem, Prod.forall, List.contains_iff_mem,
    Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, beq_iff_eq, and_assoc]
  constructor
  · rintro ⟨checks, covered⟩
    refine ⟨?_, covered⟩
    intro worker included
    obtain ⟨exe, store, dir, drv, selected, siblings⟩ := checks worker included
    exact ⟨congrArg₂ Nix.Client.mk exe store, dir, drv, selected,
      fun name path seen asked => (siblings name path seen).resolve_left (not_not.mpr (List.contains_iff_mem.mpr asked))⟩
  · rintro ⟨checks, covered⟩
    refine ⟨?_, covered⟩
    intro worker included
    obtain ⟨client, dir, drv, selected, siblings⟩ := checks worker included
    refine ⟨congrArg Nix.Client.executable client, congrArg Nix.Client.store client, dir, drv, selected, ?_⟩
    intro name path seen
    by_cases asked : name ∈ names
    · exact .inr (siblings name path seen asked)
    · exact .inl (fun present => asked (List.contains_iff_mem.mp present))

private theorem addPath_lookup
    {derivation : String} {paths next : PathTable} {named : String × String}
    (added : addPath derivation paths named = .ok next)
    (key : String × String) (path : String) :
    next[key]? = some path ↔
      paths[key]? = some path ∨ (key = (derivation, named.1) ∧ path = named.2) := by
  cases known : paths[(derivation, named.1)]? with
  | none =>
    simp [addPath, known] at added
    subst next
    by_cases same : key = (derivation, named.1)
    · subst key
      simp [known, eq_comm]
    · have reversed : (derivation, named.1) ≠ key := Ne.symm same
      simp only [Std.HashMap.getElem?_insert, beq_iff_eq, ite_eq_right reversed, same, false_and, or_false]
  | some previous =>
    by_cases same : previous = named.2
    · subst previous
      simp [addPath, known] at added
      subst next
      constructor
      · exact Or.inl
      · rintro (old | ⟨rfl, rfl⟩)
        · exact old
        · exact known
    · simp [addPath, known, same] at added

private theorem addPaths_lookup
    {derivation : String} {paths next : PathTable} {named : List (String × String)}
    (added : named.foldlM (addPath derivation) paths = .ok next)
    (drv name path : String) :
    next[(drv, name)]? = some path ↔
      paths[(drv, name)]? = some path ∨ (drv = derivation ∧ (name, path) ∈ named) := by
  induction named generalizing paths with
  | nil =>
    simp [Pure.pure, Except.pure] at added
    subst next
    simp
  | cons first rest ih =>
    cases step : addPath derivation paths first with
    | error cause =>
      simp [List.foldlM_cons, step, Bind.bind, Except.bind] at added
    | ok middle =>
      simp only [List.foldlM_cons, step, Bind.bind, Except.bind] at added
      rw [ih added, addPath_lookup step]
      cases first with
      | mk firstName firstPath =>
        simp only [Prod.mk.injEq, List.mem_cons]
        grind

private theorem Observations.accept_data
    {state next : Observations} {bundle : Bundle} (accepted : state.accept bundle = .ok next) :
    ∃ paths, bundle.outputs.toList.foldlM (addPath bundle.derivationPath) state.paths = .ok paths ∧
      next = { state with paths, derivations := state.derivations.insert bundle.derivationPath } ∧
      bundle.client = state.client ∧ bundle.storeDir = state.storeDir := by
  unfold Observations.accept at accepted
  split at accepted
  next yes =>
    simp only [Bool.and_eq_true, beq_iff_eq] at yes
    cases result : bundle.outputs.toList.foldlM (addPath bundle.derivationPath) state.paths with
    | error cause =>
      simp [result, Bind.bind, Except.bind] at accepted
    | ok paths =>
      simp [result, Bind.bind, Except.bind, Pure.pure, Except.pure] at accepted
      have client : bundle.client = state.client := by
        obtain ⟨executable, store⟩ := yes.1
        exact congrArg₂ Nix.Client.mk executable store
      exact ⟨paths, rfl, accepted.symm, client, yes.2⟩
  next =>
    simp [Bind.bind, Except.bind] at accepted

/-- Acceptance changes the lookup by exactly the reported bindings, under
the same scope. The disjunction includes old readings and the entire bundle. -/
public theorem Observations.accept_output_iff
    {state next : Observations} {bundle : Bundle} (accepted : state.accept bundle = .ok next)
    (derivation name path : String) :
    next.interpretation.output derivation name = some path ↔
      state.interpretation.output derivation name = some path ∨
        (derivation = bundle.derivationPath ∧ (name, path) ∈ bundle.outputs) := by
  obtain ⟨paths, added, rfl, _, _⟩ := Observations.accept_data accepted
  simp only [Hydra.Realization.Interpretation.output_eq, Observations.interpretation, Option.bind_some]
  simpa using addPaths_lookup added derivation name path

/-- Acceptance preserves every previous binding. A new report can therefore
extend any chain already resolved from these observations. -/
public theorem Observations.accept_extends
    {state next : Observations} {bundle : Bundle} (accepted : state.accept bundle = .ok next) :
    state.interpretation.Extends next.interpretation := by
  rw [Hydra.Realization.Interpretation.extends_iff]
  exact fun derivation name path seen => (accept_output_iff accepted derivation name path).mpr (.inl seen)

/-- The store scope remains fixed and the accepted bundle belongs to it. -/
public theorem Observations.accept_scope
    {state next : Observations} {bundle : Bundle} (accepted : state.accept bundle = .ok next) :
    next.client = state.client ∧ next.storeDir = state.storeDir ∧
      bundle.client = state.client ∧ bundle.storeDir = state.storeDir := by
  obtain ⟨_, _, rfl, client, storeDir⟩ := Observations.accept_data accepted
  exact ⟨rfl, rfl, client, storeDir⟩

/-- The accepted bundle adds its documented derivation. Other documented
derivations remain available for interpreting generated paths. -/
public theorem Observations.accept_derivation_iff
    {state next : Observations} {bundle : Bundle} (accepted : state.accept bundle = .ok next)
    (path : String) :
    next.asDerivation path = some path ↔ state.asDerivation path = some path ∨ path = bundle.derivationPath := by
  obtain ⟨_, _, rfl, _, _⟩ := Observations.accept_data accepted
  simp only [Observations.asDerivation, Std.HashSet.mem_insert, beq_iff_eq]
  by_cases old : path ∈ state.derivations <;> by_cases equal : path = bundle.derivationPath
  · subst path
    simp [old]
  · simp [old, Ne.symm equal]
  · subst path
    simp [old]
  · simp [old, equal, Ne.symm equal]

/-- Every named output found in a successfully accepted bundle is supplied
by the assembled interpretation. -/
public theorem Observations.accept_supplies
    {state next : Observations} {bundle : Bundle} (accepted : state.accept bundle = .ok next) :
    bundle.interpretation.Extends next.interpretation := by
  rw [Hydra.Realization.Interpretation.extends_iff]
  intro derivation name path reading
  obtain ⟨equal, read⟩ := (bundle.interpretation_output_iff derivation name path).mp reading
  exact (accept_output_iff accepted derivation name path).mpr
    (.inr ⟨equal, Bundle.output_mem read⟩)

private theorem observeChain_sound
    {state : Observations} {current : Bundle} {reports : List GeneratedReport}
    {result : ChainObservation}
    (accepted : observeChain state current reports = .ok result)
    (hasCurrent : current.interpretation.Extends state.interpretation) :
    state.interpretation.Extends result.observed.interpretation ∧
      (∀ path, state.asDerivation path = some path → result.observed.asDerivation path = some path) ∧
      result.terminal.interpretation.Extends result.observed.interpretation ∧
      result.observed.client = state.client ∧ result.observed.storeDir = state.storeDir ∧
      result.observed.interpretation.resolveChain result.observed.asDerivation current.derivationPath
        (reports.map GeneratedReport.outputName) = some result.terminal.derivationPath := by
  induction reports generalizing state current with
  | nil =>
    simp [observeChain] at accepted
    subst result
    refine ⟨?_, fun _ known => known, hasCurrent, rfl, rfl, ?_⟩
    · exact (Hydra.Realization.Interpretation.extends_iff _ _).mpr (fun _ _ _ x => x)
    · exact Hydra.Realization.Interpretation.resolveChain_nil _ _ _
  | cons report rest recurse =>
    cases observed : observeGeneratedBuild current report.outputName report.document report.report with
    | error cause =>
      simp [observeChain, observed, Bind.bind, Except.bind] at accepted
    | ok child =>
      cases merged : state.accept child with
      | error cause =>
        simp [observeChain, observed, merged, Bind.bind, Except.bind] at accepted
      | ok next =>
        simp only [observeChain, observed, merged, Bind.bind, Except.bind] at accepted
        obtain ⟨later, laterDerivations, terminal, client, storeDir, tail⟩ :=
          recurse accepted (Observations.accept_supplies merged)
        have retains := (Hydra.Realization.Interpretation.extends_iff _ _).mp later
        have old := (Hydra.Realization.Interpretation.extends_iff _ _).mp
          (Observations.accept_extends merged)
        have knownProducer := (Hydra.Realization.Interpretation.extends_iff _ _).mp hasCurrent
        have headOutput : current.interpretation.output current.derivationPath report.outputName =
            some child.derivationPath :=
          (current.interpretation_output_iff _ _ _).mpr
            ⟨rfl, Bundle.generatedDerivation_output (observeGeneratedBuild_sound observed).1⟩
        have outputInResult := retains _ _ _ (old _ _ _ (knownProducer _ _ _ headOutput))
        have childInResult := laterDerivations child.derivationPath
          ((Observations.accept_derivation_iff merged child.derivationPath).mpr (.inr rfl))
        have scope := Observations.accept_scope merged
        refine ⟨?_, ?_, terminal, client.trans scope.1, storeDir.trans scope.2.1, ?_⟩
        · exact (Hydra.Realization.Interpretation.extends_iff _ _).mpr
            fun drv name path seen => retains drv name path (old drv name path seen)
        · exact fun path previously => laterDerivations path
            ((Observations.accept_derivation_iff merged path).mpr (.inl previously))
        · simpa only [List.map_cons, Hydra.Realization.Interpretation.resolveChain_cons,
            outputInResult, Option.bind_some, childInResult] using tail

/-- Successful chain validation binds the root and terminal outputs to
one checked path interpretation, with the root's store scope, and resolves
every requested generated step to the exact terminal derivation. -/
public theorem observeGeneratedChain_sound
    {root : Bundle} {reports : List GeneratedReport} {result : ChainObservation}
    (accepted : observeGeneratedChain root reports = .ok result) :
    root.interpretation.Extends result.observed.interpretation ∧
      result.terminal.interpretation.Extends result.observed.interpretation ∧
      result.observed.client = root.client ∧ result.observed.storeDir = root.storeDir ∧
      result.observed.interpretation.resolveChain result.observed.asDerivation root.derivationPath
        (reports.map GeneratedReport.outputName) = some result.terminal.derivationPath := by
  unfold observeGeneratedChain at accepted
  cases initialized : (Observations.empty root.client root.storeDir).accept root with
  | error cause =>
    simp [initialized, Bind.bind, Except.bind] at accepted
  | ok initial =>
    simp only [initialized, Bind.bind, Except.bind] at accepted
    have rootInInitial := Observations.accept_supplies initialized
    obtain ⟨later, _, terminal, client, storeDir, resolved⟩ := observeChain_sound accepted rootInInitial
    have base := Observations.accept_scope initialized
    have retainsRoot : root.interpretation.Extends result.observed.interpretation := by
      rw [Hydra.Realization.Interpretation.extends_iff] at rootInInitial later ⊢
      exact fun drv name path seen => later drv name path (rootInInitial drv name path seen)
    exact ⟨retainsRoot, terminal, client.trans base.1, storeDir.trans base.2.1, resolved⟩

/-- A terminal output in a checked transcript agrees with resolving the
whole generated chain, then reading that output in the combined interpretation. -/
public theorem observeGeneratedChain_output
    {root : Bundle} {reports : List GeneratedReport} {result : ChainObservation}
    (accepted : observeGeneratedChain root reports = .ok result) {name path : String}
    (reported : result.terminal.output? name = some path) :
    result.observed.interpretation.resolveOutput result.observed.asDerivation root.derivationPath
      (reports.map GeneratedReport.outputName) name = some path := by
  obtain ⟨_, terminal, _, _, resolved⟩ := observeGeneratedChain_sound accepted
  have supplies := (Hydra.Realization.Interpretation.extends_iff _ _).mp terminal
    result.terminal.derivationPath name path
    ((result.terminal.interpretation_output_iff _ _ _).mpr ⟨rfl, reported⟩)
  simpa only [Hydra.Realization.Interpretation.resolveOutput_eq, resolved, Option.bind_some] using supplies

open Hydra.Realization Hydra.Realization.Acceptance

variable {I P : Type*}
local notation "Record" => Evidence I String String String P

private theorem accepted_singleton (policy : Policy Record) (input : I) (e : Record)
    (root : String) (asDrv : String → Option String) (chain : List String)
    {names : Set String} (answer : names → String)
    (supplied : Supplies root asDrv chain e answer) :
    answer ∈ admissibleResults (allowed policy input root) asDrv root chain names {e} ↔
      Accepts policy input root e := by
  rw [answer_iff]
  simp [supplied]

/-- For the one record interpreting a selected bundle, a checked lookup
settles supply. Input, root and all three policy checks remain necessary. -/
public theorem Bundle.accepted_output_iff (policy : Policy Record) (input : I) (e : Record)
    {bundle : Bundle} {root name path : String}
    (read : bundle.interpretation.output root name = some path)
    (same : e.interpretation = bundle.interpretation) (asDrv : String → Option String) :
    (fun _ => path) ∈ admissibleResults (allowed policy input root)
      asDrv root [] {name} {e} ↔ Accepts policy input root e := by
  apply accepted_singleton
  refine ⟨root, Interpretation.resolveChain_nil .., ?_⟩
  rintro ⟨n, hn⟩
  rw [Set.mem_singleton_iff] at hn
  rw [same]
  exact hn.symm ▸ read

/-- A checked chain and one terminal report supply the whole answer. Acceptance
still tests the record for this input and root, even for an empty selection. -/
public theorem observeGeneratedChain_accepted_iff (policy : Policy Record) (input : I) (e : Record)
    {root : Bundle} {reports : List GeneratedReport} {result : ChainObservation}
    (ok : observeGeneratedChain root reports = .ok result)
    (same : e.interpretation = result.observed.interpretation)
    {names : Set String} (answer : names → String)
    (read : ∀ n : names, result.terminal.output? n = some (answer n)) :
    answer ∈ admissibleResults (allowed policy input root.derivationPath)
      result.observed.asDerivation root.derivationPath (reports.map GeneratedReport.outputName)
      names {e} ↔ Accepts policy input root.derivationPath e := by
  apply accepted_singleton
  obtain ⟨_, ext, _, _, resolved⟩ := observeGeneratedChain_sound ok
  refine ⟨result.terminal.derivationPath, same ▸ resolved, ?_⟩
  intro n
  rw [same]
  exact (Interpretation.extends_iff _ _).mp ext _ _ _
    ((result.terminal.interpretation_output_iff _ _ _).mpr ⟨rfl, read n⟩)

end Hydra.Store.Realization
