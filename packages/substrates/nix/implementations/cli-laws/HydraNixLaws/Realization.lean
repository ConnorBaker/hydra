module

public import HydraNix.Realization
import all HydraNix.Realization

/-! Conformance laws for Nix realization bundles and generated builds. -/

namespace Hydra.Store.Realization

open Lean Hydra.Evaluator.DerivationJson

private theorem except_bind_iff {ε α β} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by cases x <;> simp [Bind.bind, Except.bind]

private theorem except_map_iff {ε α β} {f : α → β} {x : Except ε α} {b : β} :
    (f <$> x) = .ok b ↔ ∃ a, x = .ok a ∧ f a = b := by cases x <;> simp [Functor.map, Except.map]

private theorem observeOutputs_scope {client : Nix.Client} {storeDir : System.FilePath}
    {document : Document} {derivationPath : String} {report : Json} {bundle : Bundle}
    (observed : observeOutputs client storeDir document derivationPath report = .ok bundle) :
    bundle.derivationPath = derivationPath ∧ bundle.client = client ∧ bundle.storeDir = storeDir := by
  simp only [observeOutputs, except_map_iff] at observed
  obtain ⟨_, _, rfl⟩ := observed; exact ⟨rfl, rfl, rfl⟩

/-- Before projecting a worker selection the usable paths are all
the named paths in the checked build report. -/
private theorem observeBuild_checked {client : Nix.Client} {storeDir : System.FilePath}
    {document : Document} {derivationPath json : String} {bundle : Bundle}
    (observed : observeBuild client storeDir document derivationPath json = .ok bundle) :
    bundle.derivationPath = derivationPath ∧ bundle.client = client ∧ bundle.storeDir = storeDir ∧
      bundle.reportedOutputs = bundle.outputs ∧
      findDerivation? document storeDir derivationPath = some bundle.declaration := by
  simp only [observeBuild, except_bind_iff] at observed
  obtain ⟨report, _, _, _, hif⟩ := observed
  split at hif
  · simp only [observeOutputs, except_map_iff] at hif
    obtain ⟨checked, _, rfl⟩ := hif; exact ⟨rfl, rfl, rfl, rfl, checked.1.property⟩
  · simp [Except.bind, Bind.bind] at hif

/-- An accepted build observation carries exactly the requested derivation
and the selected client and store directory. -/
public theorem observeBuild_scope {client : Nix.Client} {storeDir : System.FilePath}
    {document : Document} {derivationPath json : String} {bundle : Bundle}
    (observed : observeBuild client storeDir document derivationPath json = .ok bundle) :
    bundle.derivationPath = derivationPath ∧ bundle.client = client ∧ bundle.storeDir = storeDir :=
  let h := observeBuild_checked observed; ⟨h.1, h.2.1, h.2.2.1⟩

/-- Before selection all reported outputs are usable. -/
public theorem observeBuild_outputs {client : Nix.Client} {storeDir : System.FilePath}
    {document : Document} {derivationPath json : String} {bundle : Bundle}
    (observed : observeBuild client storeDir document derivationPath json = .ok bundle) :
    bundle.reportedOutputs = bundle.outputs :=
  (observeBuild_checked observed).2.2.2.1

/-- Each accepted report retains the entry at its original store path. -/
public theorem observeBuild_declaration {client : Nix.Client} {storeDir : System.FilePath}
    {document : Document} {derivationPath json : String} {bundle : Bundle}
    (observed : observeBuild client storeDir document derivationPath json = .ok bundle) :
    ∃ base : String, (storeDir / base).toString = derivationPath ∧ document.find? base = some bundle.declaration := by
  have found := (observeBuild_checked observed).2.2.2.2
  simp [findDerivation?, storeBasename?, Option.bind_eq_some_iff] at found
  obtain ⟨base, ⟨_, _, path⟩, _, entry⟩ := found; exact ⟨base, path, entry⟩

/-- Restricting the usable outputs preserves the original joint observation. -/
public theorem Bundle.selectOutput_report {bundle selected : Bundle} {name path : String}
    (selection : bundle.selectOutput? name = some (path, selected)) :
    selected.reportedOutputs = bundle.reportedOutputs := by
  cases h : bundle.output? name <;> simp [selectOutput?, h] at selection
  obtain ⟨_, rfl⟩ := selection; rfl

/-- Selecting a single output preserves its derivation's declared inputs. -/
public theorem Bundle.selectOutput_declaration {bundle selected : Bundle} {name path : String}
    (selection : bundle.selectOutput? name = some (path, selected)) :
    selected.declaration = bundle.declaration := by
  cases h : bundle.output? name <;> simp [selectOutput?, h] at selection
  obtain ⟨_, rfl⟩ := selection; rfl

/-- Projection to a requested output retains precisely its reported binding
and preserves the original derivation and store scope. -/
public theorem Bundle.selectOutput_sound {bundle selected : Bundle} {name path : String}
    (selection : bundle.selectOutput? name = some (path, selected)) :
    bundle.output? name = some path ∧ selected.outputs = #[(name, path)] ∧
      selected.derivationPath = bundle.derivationPath ∧ selected.client = bundle.client ∧
      selected.storeDir = bundle.storeDir := by
  cases h : bundle.output? name <;> simp [selectOutput?, h] at selection
  obtain ⟨rfl, rfl⟩ := selection; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A named lookup returns a binding present in the report's output table. -/
public theorem Bundle.output_mem {bundle : Bundle} {name path : String}
    (reported : bundle.output? name = some path) : (name, path) ∈ bundle.outputs := by
  obtain ⟨⟨readName, readPath⟩, found, rfl⟩ := Option.map_eq_some_iff.mp reported
  have eq : readName = name := beq_iff_eq.mp (Array.find?_some (p := fun entry : String × String => entry.1 == name) found)
  subst eq; exact Array.mem_of_find?_eq_some found

/-- A projected bundle supplies exactly its one named path. -/
public theorem Bundle.singleton_output_iff {bundle : Bundle} {output path : String}
    (single : bundle.outputs = #[(output, path)]) (name value : String) :
    bundle.output? name = some value ↔ name = output ∧ value = path := by
  by_cases same : name = output
  · simp [output?, single, same, eq_comm]
  · simp [output?, single, same, Ne.symm same]

/-- A document-backed generated path is the producer's observed named output. -/
public theorem Bundle.generatedDerivation_output {bundle : Bundle} {name path : String}
    {document : Document} (resolved : bundle.generatedDerivation? name document = some path) :
    bundle.output? name = some path := by
  simp [generatedDerivation?, Option.bind_eq_some_iff] at resolved; exact resolved.1

/-- A successful generated observation binds the child to the producer's
document-backed output selection and preserves its store scope. -/
public theorem observeGeneratedBuild_sound {producer child : Bundle} {name : String}
    {document : Document} {json : String}
    (observed : observeGeneratedBuild producer name document json = .ok child) :
    producer.generatedDerivation? name document = some child.derivationPath ∧
      child.client = producer.client ∧ child.storeDir = producer.storeDir := by
  unfold observeGeneratedBuild at observed
  cases resolved : producer.generatedDerivation? name document <;> rw [resolved] at observed
  · cases observed
  · obtain ⟨_, _, obs⟩ := except_bind_iff.mp observed
    obtain ⟨path, client, storeDir⟩ := observeOutputs_scope obs
    exact ⟨congrArg some path.symm, client, storeDir⟩

end Hydra.Store.Realization
