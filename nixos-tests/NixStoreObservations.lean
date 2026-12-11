module

import Hydra.Store.Nix

open Hydra.Store.Nix

public def main (args : List String) : IO Unit := do
  let [executable, store, root, dependency, leaf] := args
    | throw (IO.userError "expected nix-store, a store selector, and three fixture paths")
  let client : Client := ⟨executable, store⟩
  let rootReferences ← client.references root
  let dependencyReferences ← client.references dependency
  let leafReferences ← client.references leaf
  unless rootReferences == #[dependency] && dependencyReferences == #[leaf] &&
      leafReferences.isEmpty do
    throw (IO.userError "expected the direct reference chain root → dependency → leaf")

  let closure ← client.requisites root
  unless closure.size == 3 && closure.contains root && closure.contains dependency &&
      closure.contains leaf do
    throw (IO.userError "expected the full closure including the root")

  let missing := leaf ++ "-unregistered"
  let rejected ← try
    let _ ← client.references missing
    pure false
  catch _ =>
    pure true
  unless rejected do
    throw (IO.userError "expected a store query error for the unregistered path")
