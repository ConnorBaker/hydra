module

public import HydraNix.Direct
public import HydraNixLaws.Realization
import all HydraNix.Direct

/-! Replay soundness laws for direct Nix derivation and realization observations. -/

namespace Hydra.Agent

open Hydra.Evaluator Hydra.Store

/-- A shared document determines the same derivation at the same basename
even when the requests select different outputs. Each observation still
carries its own declaration and path agreement. -/
public theorem ObservedDerivation.same_entry {client : Nix.Client} {dir : System.FilePath}
    {leftJob rightJob : Iets.Job} {a b : String}
    {left : DerivationEvidence.Request dir leftJob a} {right : DerivationEvidence.Request dir rightJob b}
    (x : ObservedDerivation client left) (y : ObservedDerivation client right)
    (reply : x.json = y.json) (path : left.basename = right.basename) :
    x.observation.derivation = y.observation.derivation := by
  have parsed := x.parsed
  rw [reply, y.parsed] at parsed
  have found : x.document.find? left.basename = y.document.find? right.basename := by
    rw [Except.ok.inj parsed, path]
  exact Option.some.inj (x.observation.documents.symm.trans (found.trans y.observation.documents))

private theorem interpretSelected_sound {client : Nix.Client} {dir : System.FilePath}
    {doc : DerivationJson.Document} {job : Iets.Job} {output build : String}
    {literal : Option String} {selected : Realization.Bundle}
    (ok : interpretSelected client dir doc job output literal build = .ok selected) :
    ∃ bundle path, Realization.observeBuild client dir doc job.drvPath build = .ok bundle ∧
      bundle.selectOutput? output = some (path, selected) ∧
      ∀ expected ∈ literal, expected = path := by
  cases observed : Realization.observeBuild client dir doc job.drvPath build with
  | error cause => simp [interpretSelected, observed, Bind.bind, Except.bind] at ok
  | ok bundle =>
    cases read : bundle.selectOutput? output with
    | none => simp [interpretSelected, observed, read, Bind.bind, Except.bind, throw] at ok
    | some pair =>
      obtain ⟨path, result⟩ := pair
      refine ⟨bundle, path, rfl, ?_⟩
      cases literal with
      | none =>
        simp [interpretSelected, observed, read, Bind.bind, Except.bind, pure, Except.pure] at ok
        subst result
        simp [read]
      | some expected =>
        by_cases equal : path = expected
        · simp [interpretSelected, observed, read, equal, Bind.bind, Except.bind, pure, Except.pure] at ok
          subst result
          simp [read, equal]
        · simp [interpretSelected, observed, read, equal, Bind.bind, Except.bind, throw] at ok

/-- Replaying the document and report selects one output in the requested store.
The admitted job declares that name once and any literal path agrees. -/
public theorem interpretRealization_sound {client : Nix.Client} {dir : System.FilePath}
    {job : Iets.Job} {output derivation report : String} {selected : Realization.Bundle}
    (ok : interpretRealization client dir job output derivation report = .ok selected) :
    selected.derivationPath = job.drvPath ∧ selected.client = client ∧ selected.storeDir = dir ∧
      ∃ path, selected.outputs = #[(output, path)] ∧ Outputs.agrees job.outputs output path = true := by
  cases request : DerivationEvidence.request dir job output with
  | error cause => simp [interpretRealization, request, Bind.bind, Except.bind] at ok
  | ok req =>
    cases read : interpretDerivation client req derivation with
    | error cause => simp [interpretRealization, request, read, Bind.bind, Except.bind] at ok
    | ok obs =>
      simp only [interpretRealization, request, read, Bind.bind, Except.bind] at ok
      obtain ⟨_, path, observed, chosen, expected⟩ := interpretSelected_sound ok
      obtain ⟨drv, c, d⟩ := Realization.observeBuild_scope observed
      obtain ⟨_, out, drv', c', d'⟩ := Realization.Bundle.selectOutput_sound chosen
      exact ⟨drv'.trans drv, c'.trans c, d'.trans d, path, out, (req.agrees_iff path).mpr expected⟩
