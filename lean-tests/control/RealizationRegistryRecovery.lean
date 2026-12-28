import HydraRegistryLaws.Execution.RealizationRegistration
import HydraRegistry.RealizationHandoff
import HydraRegistryPostgres.RealizationRegistration
import HydraRegistrySQLite.RealizationRegistration

/- Exercise the same report handoff against independent registration histories.
The two SQL adapters take inclusive bounds. The model takes an exclusive upper
bound, including when the final key is the largest representable request. -/

open Hydra.Completion (Key)
open Hydra.Controller Hydra.Controller.RealizationHandoff
open Hydra.Realization.Registration (State)

private abbrev Store := Registry Hydra.Evaluator.Journal.Attempt (List String) String ByteArray
private abbrev Model := State Hydra.Evaluator.Journal.Attempt (List String) String ByteArray
private abbrev Rows := Array (SelectedIntent × Key)

private def first := UInt64.size - 4
private def last := (UInt64.size - 1).toUInt64

private def left : SelectedIntent :=
  ⟨⟨⟨last, 1⟩, ["ci", "job"], "out:\x00β"⟩, 2^80, ⟨#[0, 255, 58, 10]⟩⟩

private def right : SelectedIntent :=
  { left with origin := { left.origin with name := ["ci.job"] } }

private def inventory (provider : String) (store : Store) (expected : Rows) : IO Unit := do
  -- The registry promises every binding once, independently of row order.
  let rows := (← store.observe).qsort (fun a b => a.2.request < b.2.request)
  unless rows = expected do throw (IO.userError s!"{provider} changed the registered citations or keys")

private def exercise (provider : String) (store : Store) (seed : Bool) : IO Unit := do
  let (.registered a, one) := (State.empty first : Model).ensure UInt64.size left
    | throw (IO.userError "model refused the first report")
  let (.registered b, two) := one.ensure UInt64.size right
    | throw (IO.userError "model refused the second report")
  let initial := #[(left, a), (right, b)]
  -- Check the hidden commit before any retry could recreate the binding.
  inventory provider store (if seed then #[] else initial)
  let committed ← IO.mkRef (none : Option Key)
  let register : Registration SelectedIntent := ⟨fun citation => do
    let .registered key ← store.ensure citation
      | throw (IO.userError s!"{provider} refused a selected report")
    if seed && citation = left then
      committed.set (some key)
      throw (IO.userError "lost registration reply")
    return key⟩
  let result ← IO.ofExcept (← recover ⟨pure #[left, right]⟩ register)
  let #[(x, reply), (y, .ok second)] := result
    | throw (IO.userError s!"{provider} failed to continue the sweep")
  unless x = left ∧ y = right ∧ second = b do
    throw (IO.userError s!"{provider} lost the report-to-key association")
  if seed then
    unless (← committed.get) == some a && !reply.isOk do
      throw (IO.userError s!"{provider} did not lose the committed reply")
  else
    unless reply.toOption == some a do throw (IO.userError s!"{provider} failed to recover the first key")
  inventory provider store initial
  if seed then return

  -- A changed ordinal must conflict without consuming an allocation. A new
  -- output of the same report gets its own key despite equal evidence.
  -- After exhaustion the original receipt still takes precedence.
  let changed := { left with ordinal := left.ordinal + 1 }
  let fresh := { left with origin := { left.origin with attempt := ⟨last, 2⟩ } }
  let extra := { left with origin := { left.origin with selection := "dev" } }
  let exhausted := { fresh with origin := { fresh.origin with selection := "dev" } }
  -- A conflict is a positional result, not a transaction abort. The next
  -- intent still receives the first free key, including on exact replay.
  let batch := #[changed, extra, extra, right]
  let (replies, after) := two.ensureBatch UInt64.size batch.toList
  let some register := store.ensureBatch? | throw (IO.userError s!"{provider} missing native batch")
  let [.conflict, .registered key, .registered again, .registered original] := replies
    | throw (IO.userError "unexpected model batch")
  unless key == again && b == original && (← register batch).toList == replies do
    throw (IO.userError s!"{provider} changed the order or effect of the mixed batch")
  let mut state := after
  let mut rows := initial.push (extra, key)
  inventory provider store rows
  for intent in #[changed, extra, fresh, exhausted, { left with evidence := left.evidence.push 0 },
      changed, left, right, fresh] do
    let (expected, next) := state.ensure UInt64.size intent
    let actual ← store.ensure intent
    unless actual == expected do
      throw (IO.userError s!"{provider} returned {repr actual}, expected {repr expected}")
    if let .registered key := expected then
      if !rows.any (·.2 == key) then rows := rows.push (intent, key)
    inventory provider store rows
    state := next

def main (args : List String) : IO Unit := do
  let [phase, psql, sqlite, file] := args
    | throw (IO.userError "expected seed|recover PSQL SQLITE DATABASE")
  unless phase == "seed" || phase == "recover" do throw (IO.userError "expected seed or recover")
  exercise "SQLite" (← SQLiteRealizationRegistration.openRegistration sqlite file first.toUInt64 last)
    (phase == "seed")
  exercise "PostgreSQL" (← PostgresRealizationRegistration.openWith (Hydra.Sql.Postgres.transactionOn { cmd := psql }) first.toUInt64 last)
    (phase == "seed")
