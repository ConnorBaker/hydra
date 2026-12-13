import HydraStoreApi.Capabilities

open Hydra.Store.Capabilities

private def candidate : RealizationView Nat Bool Nat :=
  ⟨fun
    | 0 => some fun name => if name then some 1 else none
    | 1 => some fun name => some (if name then 10 else 20)
    | _ => none,
    some⟩

private def generated : Request Nat Bool := ⟨0, [true], {false, true}⟩

private def unknownChain : Request Nat Bool := ⟨0, [false], ∅⟩

private def directWithMissingName : Request Nat Bool := ⟨0, [], {false, true}⟩

private def buildView (calls : IO.Ref Nat) : Realizer Unit Nat Bool Nat String :=
  ⟨fun _ _ => do
    calls.modify (· + 1)
    pure (.ok candidate)⟩

private def interruptedViews
    (requests : IO.Ref (List (Nat × Finset Nat))) : DestinationReader Unit Nat Nat Nat Nat String :=
  ⟨fun _ destination roots => do
    requests.modify ((destination, roots) :: ·)
    throw (IO.userError "destination disappeared before replying")⟩

private def inspectedViews
    (requests : IO.Ref (List (Nat × Finset Nat))) : DestinationReader Unit Nat Nat Nat Nat String :=
  ⟨fun _ destination roots => do
    requests.modify ((destination, roots) :: ·)
    let view : DestinationView destination Nat Nat Nat :=
      ⟨42, fun _ => ∅, fun _ => none, (roots : Set Nat)⟩
    return .ok ⟨view, (roots : Set Nat), Set.Subset.rfl, Set.Subset.rfl,
      fun {_} _ {_} impossible => False.elim impossible⟩⟩

def main : IO Unit := do
  let reads ← IO.mkRef []
  let builds ← IO.mkRef 0
  let .realized result (.error (.interrupted _)) ←
      observePublication (buildView builds) (interruptedViews reads) () () generated 9
    | throw (IO.userError "an interrupted read discarded the realized selection")
  unless result.selection.terminal == 1 && result.selection.roots == {10, 20} do
    throw (IO.userError "selected outputs did not stay correlated to the terminal derivation")
  unless (← reads.get) == [(9, {10, 20})] do
    throw (IO.userError "selection was not submitted in one destination read")
  let .incomplete _ ←
      observePublication (buildView builds) (inspectedViews reads) () () unknownChain 9
    | throw (IO.userError "an unresolved generated chain with empty selection was accepted")
  let .incomplete _ ←
      observePublication (buildView builds) (inspectedViews reads) () () directWithMissingName 9
    | throw (IO.userError "a result missing one requested name was accepted")
  unless (← reads.get) == [(9, {10, 20})] do
    throw (IO.userError "an incomplete selection issued a destination read")
  let .realized _ (.ok capture) ←
      observePublication (buildView builds) (inspectedViews reads) () () generated 11
    | throw (IO.userError "expected a certified destination view")
  unless capture.view.revision == 42 && (← reads.get) == [(11, {10, 20}), (9, {10, 20})] do
    throw (IO.userError "lost destination or revision attribution")
  unless (← builds.get) == 4 do
    throw (IO.userError "an observation issued an additional build")
  IO.println "Artifact capability workflow passed"
