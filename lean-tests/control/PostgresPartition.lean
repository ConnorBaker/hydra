import HydraSystemLaws.Execution.Promotion.SharedWriter
import HydraCompletionPostgres.Gate
import HydraCompletionPostgres.Launch
import HydraCompletionSql.RouteObservation
import HydraSystemLaws.Execution.Promotion.PartitionFence
import HydraCompletionSQLite.PromotionRoute
import Lean.Data.Json
import HydraCompletionSQLiteLaws.Store

open Lean (FromJson fromJson? toJson Json)
open Hydra.Completion.Promotion
open Hydra.Completion.Promotion.PartitionFence
open Hydra.Completion.PromotionRoute.SQLite (openStore)

private structure Spec where
  root : String
  pg : String
  sqlite : String
  lineage : String
  baseline : Nat
  target : String
  deriving FromJson

deriving instance FromJson for Supervisor

private structure Confirmation where
  actual : String
  cutoff : Nat
  replayed : Nat
  writer : Observation
  deriving FromJson

private def readJson [FromJson α] (path : System.FilePath) : IO α := do
  match Json.parse (← IO.FS.readFile path) >>= fromJson? with
  | .ok value => pure value
  | .error err => throw (IO.userError err)

private def require (condition : Prop) [Decidable condition] (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def parseNat (value : String) : IO Nat :=
  value.toNat?.elim (throw (IO.userError s!"expected a WAL offset, received {value}")) pure

-- One aggregate reservation protects a static pair of database journals.
-- Project its physical cut onto the database names for the inventory check.
-- These projected requests do not install separate application routes.
private structure Inventory where
  retained : List String
  observed : List String
  pinned : String
  actual : String
  cutoff : Nat
  required : Nat
  deriving FromJson

private def checkInventory (ready : Ready) (inventory : Inventory) : IO Unit := do
  require (inventory.cutoff = ready.fence.watermark.offset ∧
    inventory.required = ready.replayed.applied.offset) "wrong inventory cut"
  let request := fun db => { ready.request with scope := db }
  let plan := fun pin (names : List String) =>
    SharedWriter.Plan.mk pin ready.request.expected.writer ready.request.candidate.writer (names.map request)
  let retained := plan inventory.pinned inventory.retained
  let accepts (names : List String) : Bool := Id.run do
    let some evidence := names.mapM fun db =>
      Ready.check (request db) { ready.fence with request := request db }
        { ready.replayed with request := request db }
      | return false
    return (SharedWriter.authorize retained (plan inventory.actual names) evidence).isSome
  require (accepts inventory.observed) "shared writer inventory was rejected"
  require (!accepts inventory.observed.tail) "jointly shortened inventory and evidence accepted"

namespace Pools

open Hydra.Completion Hydra.Agent.RecoveryPostgres

private def key : Key := ⟨7, 2⟩
private def initial (db : String) : GrantRecovery.Request UInt64 String := ⟨9, none, db⟩
private def offer : GrantRecovery.Request UInt64 String := ⟨9, some 0, "replacement"⟩

private def client (spec : Spec) (writer db : String) : IO.Process.SpawnArgs :=
  { cmd := spec.pg ++ "/psql"
    args := #["--host", spec.root ++ "/" ++ writer ++ "-socket", "--port=5432",
      "--username=hydra_fixture_writer", "--dbname", db] }

private def connect (spec : Spec) (writer db : String) :=
  openWith (.fixedTransaction (Hydra.Sql.Postgres.transactionOn (client spec writer db))) "launch" 3

def seed (spec : Spec) : IO Unit := do
  for db in ["postgres", "sibling"] do
    let (store, _) ← connect spec "primary" db
    store.reserve key
    let .grant (.recorded (.granted 0)) ← store.grant key 10 (initial db)
      | throw (IO.userError "initial partition grant failed")

-- Hold the pool until both distinct backend sessions are waiting inside
-- reserve_slot_grant. Both comparisons expect the pre-promotion assignment.
private def contest (spec : Spec) (one two : ReservedStore) : IO UInt64 := do
  let cli := client spec "replica" "postgres"
  let holder ← IO.Process.spawn { cli with
    args := cli.args ++ #["-XqAtw", "-v", "ON_ERROR_STOP=1"]
    stdin := .piped
    stdout := .piped }
  let (left, right) ← try
    holder.stdin.putStrLn "BEGIN; LOCK TABLE hydra_reserved_launch_completion.slot_pool IN EXCLUSIVE MODE;
      SELECT pg_backend_pid();"
    holder.stdin.flush
    let some pid := (← holder.stdout.getLine).trimAscii.toString.toNat?
      | throw (IO.userError "cannot hold successor pool")
    let left ← IO.asTask (prio := .dedicated) (one.grant key 11 offer)
    let right ← IO.asTask (prio := .dedicated) (two.grant key 12 offer)
    let deadline := (← IO.monoMsNow) + 10000
    repeat
      let count ← IO.Process.run { cli with args := cli.args ++ #["-XqAtw", "-c", s!"
        SELECT count(DISTINCT pid) FROM pg_locks
         WHERE relation = 'hydra_reserved_launch_completion.slot_pool'::regclass
           AND database = (SELECT oid FROM pg_database WHERE datname = current_database())
           AND NOT granted AND mode = 'RowShareLock' AND {pid} = ANY(pg_blocking_pids(pid))"] }
      if count.trimAscii == "2" then break
      if (← IO.monoMsNow) ≥ deadline then throw (IO.userError "missing concurrent grant calls")
      IO.sleep 25
    pure (left, right)
  finally
    holder.stdin.putStrLn "ROLLBACK;\n\\q"
    holder.stdin.flush
    require ((← holder.wait) = 0) "could not release successor pool"
  match ← IO.ofExcept (← IO.wait left), ← IO.ofExcept (← IO.wait right) with
  | .grant (.recorded (.granted 1)), .grant (.recorded .rejected) => pure 11
  | .grant (.recorded .rejected), .grant (.recorded (.granted 1)) => pure 12
  | _, _ => throw (IO.userError "expected a replacement and a recorded comparison refusal")

def check (spec : Spec) (cold : Bool) : IO Unit := do
  let (one, journal) ← connect spec "replica" "postgres"
  let (two, _) ← connect spec "replica" "postgres"
  let (other, _) ← connect spec "replica" "sibling"
  let saved := System.FilePath.mk spec.root / "winner"
  let winner ← if cold then do
      match ← IO.FS.readFile saved with
      | "11" => pure (11 : UInt64)
      | "12" => pure 12
      | _ => throw (IO.userError "invalid prior winner")
    else do
      let winner ← contest spec one two
      IO.FS.writeFile saved (toString winner)
      pure winner
  let loser := if winner = 11 then 12 else 11
  for (op, expected) in [(10, (initial "postgres", GrantRecovery.Receipt.granted 0)),
      (winner, (offer, .granted 1)), (loser, (offer, .rejected))] do
    require ((← one.lookupGrantReceipt key op expected.1) = some (.recorded expected.2) ∧
      (← two.grant key op expected.1) = .grant (.recorded expected.2)) "changed grant receipt"
  require ((← one.grant key loser {offer with descriptor := "different"}) = .grant .conflict ∧
    (← one.resolve key 9 0 .failed) = .stale) "lost historical identity or accepted old assignment"
  let current : GrantRecovery.Dispatch UInt64 UInt64 String := ⟨winner, 9, 1, "replacement"⟩
  require ((← two.dispatch key) = some current) "replacement was not the dispatch"
  let some managed := journal.managed | throw (IO.userError "missing launch journal")
  for stale in [⟨10, 9, 0, "postgres"⟩, {current with operation := loser},
      {current with descriptor := "changed"}] do
    require ((← managed.claim key stale ⟨"pool", "invalid"⟩) = .refused) "stale claim accepted"
  require ((← managed.claim key current ⟨"pool", "winner"⟩) =
    (if cold then .alreadyClaimed else .acquired)) "wrong launch permission"
  let some seen ← managed.read key current | throw (IO.userError "missing acquired claim")
  require (seen.identity = ⟨"pool", "winner"⟩ ∧ seen.quiescence = none)
    "wrong durable launch identity"
  let extra : Key := ⟨8, 2⟩
  let overflow : Key := ⟨9, 2⟩
  if !cold then
    one.reserve extra
    one.reserve overflow
    require ((← one.grant extra 13 (initial "extra")) = .grant (.recorded (.granted 0)))
      "losing comparison charged a slot"
  require ((← two.grant overflow 14 (initial "overflow")) = .reservationRefused ∧
    (← one.lookupGrantReceipt overflow 14 (initial "overflow")) = none)
    "exhausted pool recorded a new comparison"
  let held ← one.held
  require (held.size = 3 ∧ held.contains (extra, 0) ∧ held.contains (key, 0) ∧ held.contains (key, 1))
    "wrong successor capacity"
  require ((← other.lookupGrantReceipt key 10 (initial "sibling")) = some (.recorded (.granted 0)) ∧
    (← other.lookupGrantReceipt key winner offer) = none ∧
    (← other.lookupGrantReceipt key loser offer) = none ∧ (← other.held) = #[(key, 0)])
    "changed sibling history"
  require ((← other.resolve key 9 0 .cancelled) =
    (if cold then .alreadyCommitted else .committed)) "lost sibling decision"
  require ((← one.read key) = .pending ∧ (← other.read key) = .terminal .cancelled)
    "same key crossed database boundaries"

end Pools

-- Independent negative control after the promotion exercise. One scope's
-- cutoff cannot freeze a manager's ability to provision other scopes.
open Hydra.Completion.Postgres.Gate in
private def lateScope (spec : Spec) : IO Unit := do
  let psql := System.FilePath.mk spec.pg / "psql"
  let manager : Connection := ⟨psql, "dbname=postgres user=postgres"⟩
  let client : Connection := ⟨psql, "dbname=postgres user=hydra_app"⟩
  let verify := "DO $$ BEGIN IF pg_catalog.pg_is_in_recovery() THEN RAISE EXCEPTION 'standby'; END IF; END $$"
  let r : Route := ⟨"replica", 1⟩
  let old : Request := ⟨"op", "scope-a", r, ⟨"next", 2⟩, ⟨"chain", 1⟩⟩
  unless ← provision manager old.scope r verify do throw (IO.userError "old provision")
  discard <| manager.batch #["CREATE ROLE hydra_app LOGIN; CREATE TABLE public.decisions(n INT PRIMARY KEY);
      GRANT INSERT,SELECT ON public.decisions TO hydra_app;
      GRANT USAGE ON SCHEMA hydra_authority_gate TO hydra_app;
      GRANT EXECUTE ON FUNCTION hydra_authority_gate.admit(text,text,numeric) TO hydra_app;"]
  let some cutoff ← close manager old verify | throw (IO.userError "close")
  let .error _ ← (transaction client old.scope r "INSERT INTO public.decisions VALUES (1)").toBaseIO
    | throw (IO.userError "scope A still admitted")
  let late := "scope-b"
  let .error _ ← (provision client late r verify).toBaseIO
    | throw (IO.userError "application could administer gate membership")
  unless ← provision manager late r verify do throw (IO.userError "late provision")
  discard <| transaction client late r "INSERT INTO public.decisions VALUES (2)"
  let "2" ← transaction client late r "SELECT n FROM public.decisions" | throw (IO.userError "lost row")
  let some cutoff' ← close manager old verify | throw (IO.userError "repeat close")
  unless cutoff = cutoff' do throw (IO.userError "advanced cutoff")
  let .error _ ← (transaction client old.scope r "SELECT n FROM public.decisions").toBaseIO
    | throw (IO.userError "closed scope reopened")
  IO.println s!"A remains closed at {cutoff}, provisioned B commits after cutoff using same writer"

def main (args : List String) : IO Unit := do
  let [python, script, common, fixturePath, phase] := args
    | throw (IO.userError "expected PYTHON SCRIPT COMMON SPEC PHASE")
  let spec : Spec ← readJson fixturePath
  let base : Position := ⟨spec.lineage, spec.baseline⟩
  let request : Request := ⟨"partition-promotion", "completion", ⟨"primary", 0⟩, ⟨"replica", 1⟩, base⟩
  let root := System.FilePath.mk spec.root
  let store ← openStore spec.sqlite (root / "partition-routes.sqlite")
  let callback := fun (action : String) (exact : Request) (extra : Array String) => do
    if phase = "recover" then throw (IO.userError s!"historical replay repeated {action}")
    let output ← IO.Process.output { cmd := python, args :=
      #[script, common, "callback", fixturePath, action, (toJson exact).compress] ++ extra }
    if action = "prepare-interrupt" ∧ output.exitCode = 71 then return "interrupted"
    if action = "issue-interrupt" ∧ output.exitCode = 72 then return "interrupted"
    if action = "claim-interrupt" ∧ output.exitCode = 73 then return "interrupted"
    if action = "consume-interrupt" ∧ output.exitCode = 74 then return "interrupted"
    require (output.exitCode = 0) s!"{action}: {output.stderr}"
    return output.stdout.trimAscii.toString
  let sources : Sources :=
    { closeAcknowledgements := fun exact => do
        let offset ← parseNat (← callback "ack-cut" exact #[])
        return some ⟨exact, ⟨spec.lineage, offset⟩⟩
      excludeWriter := fun exact => do
        let reply ← callback "exclude" exact.request #[toString exact.watermark.offset,
          if phase = "held" then "1" else "15"]
        if reply = "unknown" then return none
        let .ok state := Json.parse reply >>= fromJson? (α := Supervisor)
          | throw (IO.userError s!"invalid supervisor response: {reply}")
        return state.confirm exact.request }
  let backend : Backend :=
    { fence := sources.fence
      replay := fun exact => do
        let output ← callback "applied" exact #[]
        if output = "unknown" then return none
        let offset ← parseNat output
        return some ⟨exact, .standby, ⟨spec.lineage, offset⟩⟩
      activate := fun ready => do
        let args := #[toString ready.replayed.applied.offset]
        if phase = "consume-interrupt" ∨ phase = "issue-interrupt" then
          let projection ← callback "inventory" ready.request args
          let .ok inventory := Json.parse projection >>= fromJson? (α := Inventory)
            | throw (IO.userError "invalid retained inventory")
          checkInventory ready inventory
        if ["prepare-interrupt", "claim-interrupt", "consume-interrupt", "issue-interrupt"].contains phase then
          require ((← callback phase ready.request args) = "interrupted") "expected supervisor exit"
          return none
        let action := if phase = "unconfirmed" then "confirm" else "activate"
        let output ← callback action ready.request args
        if phase = "retry-consumed" then
          require (output = "unknown") "consumed command was confirmed without a writer"
        if output = "unknown" then return none
        let .ok (e : Confirmation) := Json.parse output >>= fromJson?
          | throw (IO.userError "invalid supervisor confirmation")
        require (e.cutoff = ready.fence.watermark.offset ∧ e.replayed = ready.replayed.applied.offset)
          "supervisor recovered a different preparation"
        return (SharedWriter.confirm request ready spec.target e.actual e.writer).map (·.activated) }
  let expectPending := do
    require ((← store.observe request.scope) = .pending request)
      "an unavailable or underapplied writer exposed a route"
  let oracle := root / "first-receipt.json"
  match phase with
  | "late-scope" => lateScope spec
  | "seed-grants" => Pools.seed spec
  | "compete" | "cold" =>
    let .active route _ ← store.observe request.scope | throw (IO.userError "unpublished successor")
    require (route = request.candidate) "wrong successor"
    Pools.check spec (phase = "cold")
  | "provision" =>
    require ((← store.provision request.scope request.expected base) = .created)
      "could not provision the private route ledger"
    require ((← store.routes.begin request) = .pending) "could not withdraw the old route"
    expectPending
  | "partitioned" | "held" =>
    require ((← run store.routes backend request) = .refused .fence)
      "an unconfirmed stop was accepted as execution exclusion"
    expectPending
  | "behind" | "wrong-lineage" =>
    require ((← run store.routes backend request) = .refused .replay)
      "WAL was accepted without applied coverage on the expected lineage"
    expectPending
  | "prepare-interrupt" | "unconfirmed" | "claim-interrupt" | "issue-interrupt"
  | "consume-interrupt" | "retry-consumed" =>
    require ((← run store.routes backend request) = .refused .activation)
      "an unconfirmed switch reached publication"
    expectPending
  | "publish-lost" =>
    let lost := "fixture lost the committed route publication reply"
    let routes := { store.routes with install := fun checked => do
      let .published receipt ← store.routes.install checked
        | throw (IO.userError "the route ledger did not commit")
      require (spec.baseline < receipt.fence.watermark.offset) "publication only covered the reservation"
      IO.FS.writeFile oracle (toJson receipt).compress
      throw (IO.userError lost) }
    let .error (.userError message) ← (run routes backend request).toBaseIO
      | throw (IO.userError "the fixture did not reach exact installation")
    require (message = lost) message
  | "recover" =>
    let first : Receipt ← readJson oracle
    require ((← run store.routes backend request) = .published first)
      "a fresh coordinator did not recover the exact first receipt"
    require ((← store.observe request.scope) = .active request.candidate first.fence.watermark)
      "the active successor did not retain the final independent cut"
  | _ => throw (IO.userError s!"unknown phase {phase}")
