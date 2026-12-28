import HydraDirectoryPostgres.ExecutorDirectory
import HydraElasticityPostgres.Managed
import HydraSqlPostgres.Service

/-! Fixture operations for a managed pool. Only the packaged scaler opens
and closes the gate for the Kubernetes Pod. No operation starts a build. -/

open Hydra.Completion
open Hydra.Controller.WarmPool
open Hydra.Controller.WarmPool.Postgres
open Hydra.Sql.Postgres (Transaction)

private def claimant : UInt64 := 19

private def config (history : String) : Config :=
  ⟨history, String.ofList (List.replicate 64 'c'), "warm", #[⟨"cpu", 1⟩],
    String.ofList (List.replicate 64 'a'), #[claimant]⟩

private def check (ok : Bool) (reason : String) : IO Unit :=
  unless ok do throw (IO.userError reason)

private def request (text : String) : IO Key := do
  let some n := text.toNat? | throw (IO.userError "expected a request number")
  unless n < UInt64.size do throw (IO.userError "request number exceeds UInt64")
  return ⟨n.toUInt64, 0⟩

private def dispatch (n : Key) : IO (GrantRecovery.Dispatch UInt64 UInt64 String) := do
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode
    ⟨s!"scaler-fixture-{n.request}", #[⟨"cpu", 1⟩]⟩)
  return ⟨7, claimant, 0, descriptor⟩

private def grant (pool : Managed.Pool) (key : Key) (reserve : Bool) : IO Unit := do
  let d ← dispatch key
  if reserve then pool.store.reserve key
  let .grant (.recorded (.granted 0)) ←
      pool.store.grant key d.operation ⟨claimant, none, d.descriptor⟩
    | throw (IO.userError "unexpected grant or replay")
  check ((← pool.store.held).contains (key, d.assignment)) "original assignment not held"

private def retire (pool : Managed.Pool) (key : Key) : IO Unit := do
  let d ← dispatch key
  check ((← pool.journal.retire ⟨key, d⟩) == .unused) "missing unused retirement"
  check (← pool.store.release key d.assignment) "original charge failed to release"
  check (!(← pool.store.release key d.assignment)) "original charge released twice"

private def rejectStalePod (pool : Managed.Pool) (c : Config) (key : Key)
    (uid : String) : IO Unit := do
  let worker ← IO.ofExcept (Hydra.Agent.WorkerInstance.parse uid)
  let d ← dispatch key
  check ((← pool.claimAt (c.route claimant) worker ⟨key, d⟩ ⟨"fixture", "unstarted"⟩) == .refused)
    "obsolete Pod UID obtained a launch claim"
  check ((← pool.journal.read ⟨key, d⟩) == .unrecorded) "refused claim changed the launch history"
  check ((← pool.store.held).contains (key, d.assignment)) "refused claim changed the original hold"

private def staleEpoch (tx : Transaction) (c : Config) (ready checkNow : System.FilePath) :
    IO Unit := do
  let old ← Managed.openLedger tx c
  let before ← old.observe claimant
  check before.charged "expected a held grant before handoff"
  IO.FS.writeFile ready "ready"
  for _ in [:300] do
    if ← checkNow.pathExists then
      let .error error ← (old.closeIdle claimant before.generation).toBaseIO
        | throw (IO.userError "old scaler epoch reached the protected comparison")
      check (error.toString.contains "superseded warm fleet") "expected old epoch rejection"
      IO.println "superseded"
      return
    IO.sleep 200
  throw (IO.userError "timed out waiting to check the old scaler")

def main (args : List String) : IO Unit := do
  let psql :: profile :: rest := args | throw (IO.userError "expected psql and service file")
  let tx := ((⟨"fleet", profile⟩ : Hydra.Sql.Postgres.ServiceTarget).connection psql).transaction
  match rest with
  | ["provision"] =>
    let c ← Managed.provision tx (config "")
    Hydra.Controller.ExecutorDirectory.Postgres.provision tx
      ⟨"hydra_resource_reserved", c.wireHistory, c.scope⟩
    IO.println c.history
  | ["stale-epoch", history, ready, checkNow] => staleEpoch tx (config history) ready checkNow
  | [action, history, key] =>
    let pool ← Managed.reopen tx (config history) claimant
    let key ← request key
    match action with
    | "grant" => grant pool key true
    | "replay" => grant pool key false
    | "retire" => retire pool key
    | _ => throw (IO.userError "expected grant, replay or retire")
  | ["reject-stale-pod", history, key, uid] =>
    let c := config history
    rejectStalePod (← Managed.reopen tx c claimant) c (← request key) uid
  | _ => throw (IO.userError "unexpected fixture arguments")
