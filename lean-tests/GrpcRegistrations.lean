import Lean

/- Each executable defines its own main. Import one at a time and follow
its dependencies through Hydra code and public Grpc.Server functions.
Unused generated helpers and the library's own health service do not
implement Hydra application calls. -/
open Lean

private partial def usesUnary (env : Environment) (root name : Name) : StateM NameSet Bool := do
  if name == `Grpc.MethodHandler.unary then return true
  if (← get).contains name then return false
  modify (·.insert name)
  let some idx := env.getModuleIdxFor? name | return false
  let mod := env.header.moduleNames[idx]!
  unless mod == root || mod.getRoot.toString.startsWith "Hydra" || name.getPrefix == `Grpc.Server do return false
  let some info := env.find? name | return false
  let some body := info.value? (allowOpaque := true) | return false
  body.getUsedConstants.anyM (usesUnary env root)

def main (args : List String) : IO Unit := do
  let [app] := args | throw (IO.userError "expected one Lean executable root")
  let root := app.toName
  let env ← importModules #[{module := root}] {}
  unless ((env.find? `main).bind (·.value? true)).isSome do
    throw (IO.userError s!"missing main definition in {app}")
  let reachesUnary := fun name => ((usesUnary env root name).run {}).1
  if env.contains `Grpc.Server.register then
    unless reachesUnary `Grpc.Server.register && !reachesUnary `Grpc.Server.registerServerStream do
      throw (IO.userError "unexpected unary or streaming registration in pinned gRPC library")
  if reachesUnary `main then
    throw (IO.userError s!"{app} uses unary dispatch, check the complete request in registerUnary")
