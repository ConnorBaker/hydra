import HydraCompletionSql.PromotionJson
import HydraCompletionSQLite.PromotionRoute
import HydraCompletionSQLiteLaws.PromotionRoute

open Lean (FromJson Json fromJson? toJson)
open Hydra.Completion.Promotion
open Hydra.Completion.PromotionRoute.SQLite (Store openStore)

private structure Spec where
  sqlite : String
  root : String
  lineage : String
  position : Nat
  fence_position : Nat
  deriving FromJson

private def require (condition : Prop) [Decidable condition] (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def readJson [FromJson α] (path : System.FilePath) : IO α := do
  let input ← IO.FS.readFile path
  match Json.parse input >>= fromJson? with
  | .ok value => return value
  | .error error => throw (IO.userError s!"malformed fixture input {path}: {error}")

private def readLsn (value : String) : IO Nat :=
  match value.toNat? with
  | some position => pure position
  | none => throw (IO.userError s!"invalid PostgreSQL WAL position: {value}")

private def position (spec : Spec) (offset : Nat) : Position := ⟨spec.lineage, offset⟩

private def physicalBackend (spec : Spec) (call : String → Request → IO String) : Backend where
  fence request := do
    let lsn ← readLsn (← call "fence" request)
    require (lsn = spec.fence_position) "fencing lost the final protected position"
    return some ⟨request, position spec lsn⟩
  replay request := do
    let result ← call "replay" request
    let [role, lsn] := result.splitOn " "
      | throw (IO.userError s!"unexpected PostgreSQL replay observation: {result}")
    let role : Role ← match role with
      | "standby" => pure .standby
      | "writer" => pure .writer
      | _ => throw (IO.userError s!"unexpected PostgreSQL role: {role}")
    return some ⟨request, role, position spec (← readLsn lsn)⟩
  activate ready := do
    let result ← call "activate" ready.request
    if result = "uncertain" then return none
    return some ⟨ready.request, .writer, position spec (← readLsn result)⟩

private def requireRefusal (store : Store) (spec : Spec) (request : Request)
    (backend : Backend) (stage : Stage) : IO Unit := do
  let outcome ← run store.routes backend request
  require (outcome = .refused stage) s!"expected an unobserved {repr stage}, received {repr outcome}"
  require ((← store.observe request.scope) = .pending request)
    "an unobserved or underapplied candidate exposed a route"
  require (request.watermark.offset < spec.fence_position)
    "fixture never advanced the protected watermark beyond reservation"

private def lostReply := "fixture dropped the reply after the durable route commit"

private def installWithoutReply (store : Store) (spec : Spec) (request : Request)
    (backend : Backend) (oracle : System.FilePath) : IO Unit := do
  let routes := { store.routes with install := fun checked => do
    let .published receipt ← store.routes.install checked
      | throw (IO.userError "route authority did not commit verified promotion")
    require (receipt.fence.watermark = position spec spec.fence_position)
      "publication omitted the last protected PostgreSQL write"
    require (receipt.replayed.role = .writer ∧ receipt.activated.role = .writer)
      "recovery did not observe the same already-activated writer"
    IO.FS.writeFile oracle (toJson receipt).compress
    throw (IO.userError lostReply) }
  let outcome ← (run routes backend request).toBaseIO
  match outcome with
  | .error (.userError message) => require (message = lostReply) message
  | _ => throw (IO.userError "fixture did not reach the uncertain install boundary")

def main (args : List String) : IO Unit := do
  let [python, script, input, phase] := args
    | throw (IO.userError "expected PYTHON SCRIPT SPEC PHASE")
  let spec : Spec ← readJson input
  let root := System.FilePath.mk spec.root
  let store ← openStore spec.sqlite (root / "routes.sqlite")
  let request : Request := ⟨"postgres-failover", "fixture", ⟨"primary", 0⟩, ⟨"replica", 1⟩,
    position spec spec.position⟩
  let oracle := root / "first-receipt.json"
  let call := fun action requested => do
    let result ← IO.Process.output {
      cmd := python, args := #[script, "callback", action, input, (toJson requested).compress] }
    require (result.exitCode = 0) s!"PostgreSQL callback {action} failed: {result.stderr}"
    return result.stdout.trimAscii.toString
  let backend := physicalBackend spec call
  let active := fun () => do
    require ((← store.observe request.scope) = .active request.candidate (position spec spec.fence_position))
      "route publication did not retain the candidate and final protected position together"
  match phase with
  | "reserve" =>
    require ((← store.provision request.scope request.expected request.watermark) = .created)
      "could not provision the initial route"
    require ((← store.routes.begin request) = .pending) "could not reserve the first promotion"
    require ((← store.observe request.scope) = .pending request) "pending route still directs clients"
  | "replay-behind" => requireRefusal store spec request backend .replay
  | "activation-uncertain" => requireRefusal store spec request backend .activation
  | "install-uncertain" =>
    installWithoutReply store spec request backend oracle
    active ()
  | "replay-receipt" =>
    let unavailable := fun action _ => throw (IO.userError s!"exact receipt replay invoked PostgreSQL {action}")
    let outcome ← run store.routes (physicalBackend spec unavailable) request
    let expected : Receipt ← readJson oracle
    require (outcome = .published expected) "reopen returned a different promotion receipt"
    active ()
  | _ => throw (IO.userError s!"unknown promotion fixture phase: {phase}")
