import VersoBlueprint.PreviewManifest

namespace HydraDocs.Publishing.Metadata

open Informal.PreviewManifest

private structure Pin where
  repository : String
  revision : String
  requested : String
  deriving Lean.FromJson

private structure Provenance where
  projectRepository : String
  projectRevision : Option String
  blueprint : Pin
  mathlib : Pin
  deriving Lean.FromJson

private def shortRevision (revision : String) : String :=
  (revision.take 12).copy

private def Pin.version (pin : Pin) : String :=
  let revision := shortRevision pin.revision
  if pin.requested == pin.revision then revision else s!"{pin.requested}@{revision}"

private def Pin.repositoryUrl (pin : Pin) : Option String :=
  Informal.Git.githubRepositoryUrl? pin.repository

private def Pin.commitUrl (pin : Pin) : Option String :=
  Informal.Git.commitUrl? pin.repositoryUrl (some pin.revision)

def packaged? : IO (Option BuildMetadata) := do
  let some source ← IO.getEnv "HYDRA_MANUAL_PROVENANCE" | return none
  let provenance : Provenance ← IO.ofExcept (Lean.Json.parse source >>= Lean.fromJson?)
  let projectRepositoryUrl := Informal.Git.githubRepositoryUrl? provenance.projectRepository
  let metadata ← readBuildMetadata
  return some {
    metadata with
    commit := (provenance.projectRevision.map shortRevision).getD "unversioned"
    subject := ""
    projectRepositoryUrl
    projectCommitUrl := Informal.Git.commitUrl? projectRepositoryUrl provenance.projectRevision
    blueprintVersion := provenance.blueprint.version ++ " (patched)"
    blueprintRepositoryUrl := provenance.blueprint.repositoryUrl
    blueprintCommitUrl := provenance.blueprint.commitUrl
    mathlibVersion := some provenance.mathlib.version
    mathlibRepositoryUrl := provenance.mathlib.repositoryUrl
    mathlibCommitUrl := provenance.mathlib.commitUrl
  }

end HydraDocs.Publishing.Metadata
