module

public import HydraNix.Realization
public import HydraExecutionLaws.RealizationAcceptance
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

/-!
Combine checked Nix build reports in one named store. The finite table
denotes their union as a partial function from derivation and output name
to reported path. A new report can add observations, and agreement on an
existing name leaves its binding intact. Conflicts are refused.

These are path observations. Admissibility of a build, artifact identity,
availability, and retention depend on evidence from the store boundary.
-/

namespace Hydra.Store.Realization

open Hydra.Evaluator.DerivationJson
open Hydra.Realization (Interpretation)

private abbrev PathTable := Std.HashMap (String × String) String

/-- The checked union of reports supplied for one Nix client and directory. -/
public structure Observations where
  private mk ::
  /-- The common executable and store selector of these reports. -/
  client : Nix.Client
  /-- The namespace for their derivation and output paths. -/
  storeDir : System.FilePath
  private paths : Std.HashMap (String × String) String
  private derivations : Std.HashSet String

/-- No bundle has been observed in this store yet. -/
public def Observations.empty (client : Nix.Client) (storeDir : System.FilePath) : Observations :=
  ⟨client, storeDir, {}, {}⟩

/-- The partial path interpretation supplied by the accepted reports. -/
public def Observations.interpretation (state : Observations) :
    Interpretation String String String :=
  fun derivation => some fun name => state.paths[(derivation, name)]?

/-- Interpret a path as a derivation when one accepted report documents a
build of exactly that derivation. -/
public def Observations.asDerivation (state : Observations) (path : String) : Option String :=
  if path ∈ state.derivations then some path else none

private def addPath (derivation : String) (paths : PathTable)
    (named : String × String) : Except String PathTable :=
  let key := (derivation, named.1)
  match paths[key]? with
  | none => .ok (paths.insert key named.2)
  | some path =>
    if path = named.2 then .ok paths
    else .error s!"conflicting paths reported for {derivation}^{named.1}"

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

/-- Extend these observations with all the named outputs observed together
in a bundle. The paths must have one common store scope. Each existing
derivation and output binding must agree with the new path. -/
public def Observations.accept (state : Observations) (bundle : Bundle) :
    Except String Observations := do
  unless bundle.client.executable == state.client.executable && bundle.client.store == state.client.store &&
      bundle.storeDir == state.storeDir do
    throw "build report belongs to another Nix store scope"
  let paths ← bundle.outputs.toList.foldlM (addPath bundle.derivationPath) state.paths
  return { state with paths, derivations := state.derivations.insert bundle.derivationPath }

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

/-- A generated build report and the derivation document supplied at that step. -/
public structure GeneratedReport where
  /-- The producer output that must designate the next derivation. -/
  outputName : String
  /-- A document containing the generated derivation in the same namespace. -/
  document : Document
  /-- The successful Nix build report to interpret at this step. -/
  report : String

/-- A checked generated chain and its resulting terminal bundle. -/
public structure ChainObservation where
  private mk ::
  /-- The shared interpretation of all accepted paths along the chain. -/
  observed : Observations
  /-- The last observed build, or the root if the chain is empty. -/
  terminal : Bundle

private def observeChain (state : Observations) (current : Bundle) :
    List GeneratedReport → Except String ChainObservation
  | [] => .ok ⟨state, current⟩
  | report :: remaining => do
    let child ← observeGeneratedBuild current report.outputName report.document report.report
    let next ← state.accept child
    observeChain next child remaining

/-- Check a sequence of generated build reports against the already checked
root bundle. Each step must identify its producer's document-backed output.
Every accepted binding remains fixed throughout the sequence. -/
public def observeGeneratedChain (root : Bundle) (reports : List GeneratedReport) :
    Except String ChainObservation := do
  let initial ← (Observations.empty root.client root.storeDir).accept root
  observeChain initial root reports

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
