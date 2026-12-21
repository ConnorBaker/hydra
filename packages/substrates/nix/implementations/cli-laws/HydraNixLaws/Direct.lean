module

public import HydraNix.Direct
public import HydraNixLaws.Realization
import all HydraNix.Direct
import all HydraNix.NixActivities

/-! Replay soundness laws for direct Nix derivation, realization, and activity observations. -/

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
  have doc := Except.ok.inj ((reply ▸ x.parsed).symm.trans y.parsed)
  exact Option.some.inj (x.observation.documents.symm.trans (doc.symm ▸ path ▸ y.observation.documents))

private theorem except_bind_iff {ε α β} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by cases x <;> simp [Bind.bind, Except.bind]

private theorem interpretSelected_sound {client : Nix.Client} {dir : System.FilePath}
    {doc : DerivationJson.Document} {job : Iets.Job} {output build : String}
    {literal : Option String} {selected : Realization.Bundle}
    (ok : interpretSelected client dir doc job output literal build = .ok selected) :
    ∃ bundle path, Realization.observeBuild client dir doc job.drvPath build = .ok bundle ∧
      bundle.selectOutput? output = some (path, selected) ∧
      ∀ expected ∈ literal, expected = path := by
  obtain ⟨bundle, observed, hsel⟩ := except_bind_iff.mp (by simpa [interpretSelected] using ok)
  split at hsel <;> simp [throw] at hsel
  rename_i observedPath result chosen
  refine ⟨bundle, observedPath, observed, ?_⟩
  cases literal <;> simp [pure, Except.pure] at hsel
  · subst result; simp [chosen]
  · rename_i expected; split at hsel <;> simp at hsel
    subst result; simp [*]

/-- Replaying the document and report selects one output in the requested store.
The admitted job declares that name once and any literal path agrees. -/
public theorem interpretRealization_sound {client : Nix.Client} {dir : System.FilePath}
    {job : Iets.Job} {output derivation report : String} {selected : Realization.Bundle}
    (ok : interpretRealization client dir job output derivation report = .ok selected) :
    selected.derivationPath = job.drvPath ∧ selected.client = client ∧ selected.storeDir = dir ∧
      ∃ path, selected.outputs = #[(output, path)] ∧ Outputs.agrees job.outputs output path = true := by
  simp only [interpretRealization, except_bind_iff] at ok
  obtain ⟨req, hreq, obs, _, hsel⟩ := ok
  obtain ⟨_, path, observed, chosen, expected⟩ := interpretSelected_sound hsel
  obtain ⟨drv, c, d⟩ := Realization.observeBuild_scope observed
  obtain ⟨_, out, drv', c', d'⟩ := Realization.Bundle.selectOutput_sound chosen
  exact ⟨drv'.trans drv, c'.trans c, d'.trans d, path, out, (req.agrees_iff path).mpr expected⟩

namespace NixActivities

/-- A repeated derivation, even with reused activity IDs and equal bytes,
cannot answer for a distinct invocation. -/
public theorem Transcript.read_iff (capture : Transcript) (expected : Target) (id ordinal : Nat)
    (text : String) :
    capture.read? expected id ordinal = some text ↔
      capture.target = expected ∧ capture.activityId = id ∧ capture.ordinal = ordinal ∧
      capture.text = text := by
  simp [read?, and_assoc]

end NixActivities

end Hydra.Agent
