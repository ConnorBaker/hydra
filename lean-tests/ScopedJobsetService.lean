import HydraWeb.Jobsets.Scoped

open Hydra.Jobset Hydra.Web.Jobsets.Scoped

private def check (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def service (effects : IO.Ref (Array (String × String))) (project : String)
    (publishedProject := project) : Service :=
  let row : Summary := ⟨publishedProject, "release", true, some (.registered 1 (some project))⟩
  { list := pure #[row]
    read := fun _ _ => pure none
    trigger := fun p n _ token => do
      check (p == project && n == "release") "crossed trigger scope"
      effects.modify (·.push (project, token.getD "missing"))
      return .registered 1 false
    run := fun p n epoch invocation => do
      check (p == project && n == "release" && invocation == 1) "crossed run scope"
      effects.modify (·.push (project, epoch))
      return none
    steps := pure #[Summary.registrationSteps row]
    operations := pure {
      mode := .scheduled, machines := #[{ role := .evaluation, name := "Evaluator 1" }], jobsets := #[row]
      realizationSlots := some 2, realizationRoutes := some #[7] } }

def main : IO Unit := do
  let effects ← IO.mkRef #[]
  let a : Lane := ⟨"a", "release", service effects "a"⟩
  let b : Lane := ⟨"b", "release", service effects "b"⟩
  let composed ← compose #[a, b]
  let rows ← composed.list
  check (rows.map (fun row => (row.project, row.runId, row.epoch)) ==
    #[("a", some 1, some "a"), ("b", some 1, some "b")]) "joined unrelated invocation histories"
  let .registered 1 false ← composed.trigger "a" "release" false (some "same")
    | throw (IO.userError "first trigger was misrouted")
  let .registered 1 false ← composed.trigger "b" "release" false (some "same")
    | throw (IO.userError "second trigger was misrouted")
  let .unknown ← composed.trigger "other" "release" false (some "same")
    | throw (IO.userError "unknown trigger did not fail closed")
  let _ ← composed.run "b" "release" "historical-b" 1
  let _ ← composed.run "other" "release" "missing" 1
  check ((← effects.get) == #[("a", "same"), ("b", "same"), ("b", "historical-b")])
    "scoped calls did not stay on their exact routes"
  let operations ← composed.operations
  check (operations.machines.map (·.name) == #["a/release · Evaluator 1", "b/release · Evaluator 1"] &&
    operations.realizationSlots.isNone &&
    operations.realizationRoutes.isNone && operations.resources.isNone) "invented a shared authority observation"
  check (← (compose #[a, a]).toBaseIO).isOk.not "duplicate scopes were accepted"
  let broken ← compose #[{a with service := service effects "a" "b"}, b]
  check (← broken.list.toBaseIO).isOk.not "misattributed summary was accepted"
  check (← broken.operations.toBaseIO).isOk.not "misattributed operations row was accepted"
