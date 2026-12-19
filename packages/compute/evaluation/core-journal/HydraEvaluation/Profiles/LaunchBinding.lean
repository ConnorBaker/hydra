module

public import HydraEvaluationApi.Profiles.Binding
public import HydraEvaluation.InputStaging.Artifact
public import HydraEvaluation.ManagedIets.Descriptor

/-! Check profile descriptors and derive the agreed launch binding without
staging inputs or opening a producer service. -/

namespace Hydra.Evaluator.Profiles

open Lean

/-- The worker configures the executable and optional managed boundary.
Both choices are part of the binding checked before Start. -/
public def nixEvalJobsDescriptor (executable : String) (managed := false) : Except String Json := do
  unless (System.FilePath.mk executable).isAbsolute && !executable.contains '\x00' do
    throw "expected an absolute nix-eval-jobs executable"
  let base := if managed then ManagedIets.profileDescriptor else Json.mkObj []
  return base.setObjVal! "nixEvalJobs" (toJson executable)

/-- A staged profile binds exactly the root metadata alongside its provider
and optional managed execution policy. Store routes are never profile data. -/
public def Profile.inputArtifact? (profile : Profile) : Except String (Option InputStaging.Artifact) := do
  let some descriptor := profile.bindingDescriptor | return none
  let .ok obj := descriptor.getObj? | return none
  let some raw := obj.get? "inputArtifact" | return none
  let artifact : InputStaging.Artifact ← fromJson? raw
  artifact.validate profile.source
  let managed ← ManagedIets.enabled profile.bindingDescriptor
  let expected ← match obj.get? "nixEvalJobs" with
    | some value => do nixEvalJobsDescriptor (← value.getStr?) managed
    | none => pure (if managed then ManagedIets.profileDescriptor else Json.mkObj [])
  unless descriptor == expected.setObjVal! "inputArtifact" (toJson artifact) do
    throw "input staging requires an ordinary evaluator profile"
  return some artifact

/-- Legacy profiles without this descriptor continue to use Iets. -/
public def Profile.nixEvalJobs (profile : Profile) : Except String (Option String) := do
  let some descriptor := profile.bindingDescriptor | return none
  let staged := (← profile.inputArtifact?).isSome
  let .ok obj := descriptor.getObj? | return none
  let some value := obj.get? "nixEvalJobs" | return none
  let executable ← value.getStr?
  let managed ← ManagedIets.enabled profile.bindingDescriptor
  unless staged || descriptor == (← nixEvalJobsDescriptor executable managed) do
    throw "nix-eval-jobs cannot be combined with another profile descriptor"
  return some executable

/-- Recheck the worker-selected executable at each managed handoff. The
configured default belongs to Iets only. -/
public def Profile.managedProvider (profile : Profile) (executable : String) :
    Except String ManagedIets.Provider := do
  unless ← ManagedIets.enabled profile.bindingDescriptor do throw "expected a managed evaluator profile"
  unless (System.FilePath.mk executable).isAbsolute && !executable.contains '\x00' &&
      !profile.source.trimAscii.isEmpty && !profile.source.startsWith "-" &&
      !profile.source.contains '\x00' && profile.evaluationArgs.all (!·.contains '\x00') do
    throw "invalid managed executable, source or argument"
  let some path ← profile.nixEvalJobs | do
    unless (← profile.inputArtifact?).isSome || profile.bindingDescriptor == some ManagedIets.profileDescriptor do
      throw "unexpected managed evaluator profile fields"
    return .iets
  unless path == executable do throw "managed evaluator differs from the profile executable"
  return .nixEvalJobs

/-- Resolve the alternate executable and exact profile bytes at both endpoints. -/
public def Profile.launchBinding (profile : Profile) (executable : String) :
    Except String (Option String × ByteArray) := do
  let alternate ← profile.nixEvalJobs
  let selected := alternate.getD executable
  if ← ManagedIets.enabled profile.bindingDescriptor then
    discard <| profile.managedProvider selected
  return (alternate, profile.binding selected)

end Hydra.Evaluator.Profiles
