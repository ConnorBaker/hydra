import HydraWeb.Jobsets.NamedQueue
import HydraCompletionPostgres.ResourceReserved
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import HydraRegistrySQLite.JobsetRunRegistry
import HydraWebGatewayLaws.Jobsets.NamedQueue

/- Read one registered prefix through both providers, including across an
immediate PostgreSQL restart. The fixture owns each history exclusively. -/

open Lean Hydra.Web.Jobsets Hydra.Completion Hydra.Controller Hydra.Evaluator.Journal
open Hydra.Controller.RealizationHandoff (SelectedIntent)

private def job : Jobset := {
  project := "project", name := "scheduled", source := "source"
  selections := #[⟨["a.b"], "dev"⟩, ⟨["a", "b"], "out"⟩] }

private def report (run : DurableReceipt) (name : List String) (output : String)
    (ordinal : Nat) (operation := "17") : SelectedIntent :=
  let reference := Json.mkObj [
    ("authority", toJson "journal"), ("invocation", toJson (toString run.attempt.invocation)),
    ("attempt", toJson (toString run.attempt.number)),
    ("binding", toJson (Hydra.Sql.encodeBlob run.binding.producer.reportSource)),
    ("operation", toJson operation), ("assignment", toJson "0"),
    ("ordinal", toJson (toString ordinal)), ("name", toJson name), ("output", toJson output),
    ("derivation", toJson s!"{ordinal}.drv"), ("outputs", toJson #[(output, "path")])]
  ⟨⟨run.attempt, name, output⟩, ordinal, (Json.mkObj [("headlessReport", reference)]).compress.toUTF8⟩

private def exercise (seed : Bool) (cfg : NamedQueue.Config)
    (registry : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray)
    (intents : RealizationHandoff.Registry Attempt (List String) String ByteArray)
    (store : ReservedStore) (read : NamedQueue.ReportReader) : IO Unit := do
  let profile : Hydra.Evaluator.Profiles.Profile := { key := "jobs", source := "source" }
  let service := NamedQueue.enroll cfg (← openDurable #[job] registry fun _ => pure {
    profile := "jobs", journalSource := profile.binding "fixture", authority := some "journal"
    operation := some ⟨Array.replicate 32 1⟩, historyEpoch := some "221" })
  let .accepted run replay ← service.register ("project", "scheduled") "trigger" false
    | throw (IO.userError "missing registration")
  unless replay != seed do throw (IO.userError "wrong replay state")
  let observe := fun reader => NamedQueue.readAssignment registry cfg store
    (NamedQueue.selected reader (fun drv _ => drv.toUTF8)) run
  let fail : String → IO Unit := fun reason => throw (IO.userError reason)
  let key : Key := ⟨run.attempt.invocation, run.attempt.number⟩
  let first := report run ["a.b"] "dev" 8
  let last := report run ["a", "b"] "out" 4
  let foreign : SelectedIntent := {last with origin.attempt := ⟨key.request + 1, 0⟩}
  let retry : SelectedIntent := {last with origin.attempt := ⟨key.request, 1⟩}
  if seed then
    let .none ← observe (fun _ => throw (IO.userError "premature read")) | fail "invented grant"
    let #[(_, op, offer)] ← NamedQueue.registeredOffers registry cfg run | fail "missing offer"
    store.reserve key
    let .grant (.recorded (.granted 0)) ← store.grant key op offer | fail "missing grant"
    let some (_, #[]) ← observe read | fail "expected an empty prefix"
    for item in [first, foreign, retry, last] do
      let .registered _ ← intents.ensure item | fail "failed to register report"
  let some (grant, #[(a, k), (b, l)]) ← observe read | fail "lost attempt or read unrelated rows"
  unless grant == ⟨"journal", 17, 0⟩ && k == ⟨DurableQueue.firstRealization, 0⟩ &&
      l == ⟨DurableQueue.firstRealization + 3, 0⟩ &&
      decide (a = {first with evidence := "8.drv".toUTF8}) &&
      decide (b = {last with evidence := "4.drv".toUTF8}) do
    fail "changed scheduled observation"
  for bad in [foreign, retry, report run ["a", "b"] "out" 4 "18",
      report run ["a", "b"] "dev" 4, {last with ordinal := 5}] do
    let .error _ ← (observe (fun _ => pure #[(first, k), (bad, l)])).toBaseIO
      | fail "a valid prefix masked an invalid report"
  let .error _ ← (observe (fun _ => throw (IO.userError "read failed"))).toBaseIO
    | fail "unavailable history appeared empty"

def main (args : List String) : IO Unit := do
  let [phase, psql, sqlite, file] := args | throw (IO.userError "expected phase, psql, sqlite, source")
  unless phase == "seed" || phase == "recover" do throw (IO.userError "expected seed or recover")
  let cfg : NamedQueue.Config := {
    ledger := file ++ ".ledger", pool := "fixture", resourceLimits := #[⟨"cpu", 4⟩]
    evaluation := .single ⟨"evaluator", 17, 7, #[⟨"cpu", 1⟩]⟩ }
  let check := exercise (phase == "seed") cfg
  let tx := Hydra.Sql.Postgres.transactionOn {cmd := psql}
  check (← PostgresJobsetRunRegistry.openWith tx)
    (← PostgresRealizationRegistration.openWith tx DurableQueue.firstRealization DurableQueue.lastRealization)
    (← ResourceReservedPostgres.openWith tx cfg.pool cfg.resourceLimits).authority
    (PostgresRealizationRegistration.byAttemptUsing (tx · true))
  check (← SQLiteJobsetRunRegistry.openRegistry sqlite file)
    (← SQLiteRealizationRegistration.openRegistration sqlite file DurableQueue.firstRealization DurableQueue.lastRealization)
    (← ResourceReservedSQLite.openStore sqlite cfg.ledger cfg.pool cfg.resourceLimits).authority
    (SQLiteRealizationRegistration.byAttempt sqlite file)
