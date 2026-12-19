import HydraCompletionSql.PromotionJson
import HydraCompletionSQLite.PromotionRoute
import HydraCompletionPostgres.PromotionRoute
import HydraCompletionLaws.PromotionRoute
import HydraSystemLaws.Execution.Promotion.SharedWriter.Supervisor
import HydraCompletionPostgresLaws.PromotionRoute
import HydraCompletionSQLiteLaws.PromotionRoute

open Hydra.Completion.Promotion
open Hydra.Completion.PromotionRoute (State Store View)

private def scope := "live:customer's\nstream"
private def oldRoute : Route := ⟨"old.example", 18446744073709551615⟩
private def middleRoute : Route := ⟨"middle.example", oldRoute.epoch + 1⟩
private def newRoute : Route := ⟨"new.example", middleRoute.epoch + 1⟩
private def position (offset : Nat) : Position := ⟨"test:lineage", offset⟩

private def first : Request :=
  ⟨"promote:one", scope, oldRoute, middleRoute, position 100⟩

private def second : Request :=
  ⟨"promote:two", scope, middleRoute, newRoute, position 120⟩

private def evidence (request : Request) (offset : Nat) : Receipt :=
  let applied := fun offset => { request.watermark with offset }
  ⟨request, ⟨request, applied offset⟩, ⟨request, .standby, applied (offset + 1)⟩,
    ⟨request, .writer, applied (offset + 2)⟩⟩

private def require (condition : Prop) [Decidable condition] (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

-- Exact compact bytes emitted by the original promotion coordinator. The
-- gate and ledgers compare request bytes and recover the first receipt.
private def legacyEncoding : IO Unit := do
  let request :=
    r#"{"candidate":{"epoch":18446744073709551616,"writer":"middle.example"},"# ++
    r#""expected":{"epoch":18446744073709551615,"writer":"old.example"},"# ++
    r#""operation":"promote:one","scope":"live:customer's\nstream","# ++
    r#""watermark":{"lineage":"test:lineage","offset":100}}"#
  let receipt :=
    r#"{"activated":{"applied":{"lineage":"test:lineage","offset":122},"request":"# ++ request ++
    r#","role":"writer"},"fence":{"request":"# ++ request ++
    r#","watermark":{"lineage":"test:lineage","offset":120}},"# ++
    r#""replayed":{"applied":{"lineage":"test:lineage","offset":121},"request":"# ++ request ++
    r#","role":"standby"},"request":"# ++ request ++ "}"
  let restored : Receipt ← IO.ofExcept (Lean.Json.parse receipt >>= Lean.fromJson?)
  require (restored = evidence first 120) "could not recover the original promotion receipt"
  require ((Lean.toJson first).compress = request) "changed the persisted promotion request"
  require ((Lean.toJson restored).compress = receipt) "changed the persisted promotion receipt"

private def checked (receipt : Receipt) : IO VerifiedPromotion :=
  match verify receipt with
  | some verified => pure verified
  | none => throw (IO.userError "fixture supplied invalid promotion evidence")

private def seed (store : Store) : IO Unit := do
  require ((← store.observe scope) = .unknown) "unexpected initial route"
  require ((← store.provision scope { oldRoute with writer := "" } (position 100)) = .invalid)
    "accepted an empty writer identity"
  require ((← store.provision scope oldRoute ⟨"", 100⟩) = .invalid)
    "accepted an empty lineage identity"
  require ((← store.provision scope oldRoute (position 100)) = .created) "provision scope"
  require ((← store.provision "separate" oldRoute (position 10)) = .created) "provision separate scope"
  require ((← store.routes.install (← checked (evidence first 120))) = .refused)
    "installation without a durable reservation changed authority"
  require ((← store.routes.begin { first with candidate := oldRoute }) = .refused)
    "an in-place route change was reserved"
  require ((← store.routes.begin { first with watermark := position 110 }) = .refused)
    "a mismatched watermark was reserved"
  require ((← store.observe scope) = .active oldRoute (position 100))
    "refused operations hid the active route"
  require ((← store.routes.begin first) = .pending) "reservation did not commit"
  require ((← store.observe scope) = .pending first) "reservation did not withhold the old route"
  require ((← store.observe "separate") = .active oldRoute (position 10))
    "reservation affected a different scope"

private def publish (store : Store) : IO Unit := do
  require ((← store.observe scope) = .pending first) "reopen lost the pending request"
  require ((← store.routes.begin { first with operation := "competing" }) = .refused)
    "a second operation opened an independent route from the old writer"
  require ((← store.routes.begin { first with candidate := newRoute }) = .conflict)
    "a changed request reused the pending operation"
  require ((← store.routes.begin first) = .pending) "could not recover the exact reservation"
  let receipt := evidence first 120
  require ((← store.routes.install (← checked receipt)) = .published receipt)
    "could not install the verified replacement"
  require ((← store.observe scope) = .active middleRoute (position 120))
    "route or final protection was not installed"

private def race (store other : Store) : IO Unit := do
  require ((← store.provision "race" oldRoute (position 15)) = .created) "provision racing scope"
  let left := { first with scope := "race", watermark := position 15 }
  let right := { left with operation := second.operation, candidate := newRoute }
  let start ← IO.Promise.new (α := Unit)
  let a ← IO.asTask (prio := .dedicated) (IO.wait start.result! *> store.routes.begin left)
  let b ← IO.asTask (prio := .dedicated) (IO.wait start.result! *> other.routes.begin right)
  start.resolve ()
  let winner ← match ← IO.ofExcept (← IO.wait a), ← IO.ofExcept (← IO.wait b) with
    | .pending, .refused => pure left
    | .refused, .pending => pure right
    | _, _ => throw (IO.userError "competing independent clients did not select one pending request")
  require ((← other.observe "race") = .pending winner) "winner was not the committed freeze"
  let early ← checked (evidence winner 20)
  let late ← checked (evidence winner 30)
  let start ← IO.Promise.new (α := Unit)
  let a ← IO.asTask (prio := .dedicated) (IO.wait start.result! *> store.routes.install early)
  let b ← IO.asTask (prio := .dedicated) (IO.wait start.result! *> other.routes.install late)
  start.resolve ()
  let published ← match ← IO.ofExcept (← IO.wait a), ← IO.ofExcept (← IO.wait b) with
    | .published first, .published second =>
      require (first = second) "exact concurrent retries observed different receipts"
      pure first
    | _, _ => throw (IO.userError "exact concurrent retries failed to recover one publication")
  require (published = early.receipt ∨ published = late.receipt) "publication changed the evidence"
  require ((← other.observe "race") = .active winner.candidate published.fence.watermark)
    "concurrent publication did not bind route and watermark to the recorded receipt"

private inductive Command where
  | begin (request : Request)
  | install (promotion : VerifiedPromotion)

private def compareStep (writer reader : Store) (state : State) (command : Command) : IO State := do
  let after ← match command with
    | .begin request =>
      let (expected, after) := state.begin request
      let actual ← writer.routes.begin request
      require (actual = expected)
        s!"{request.scope}/{request.operation} begin: expected {repr expected}, got {repr actual}"
      pure after
    | .install promotion =>
      let request := promotion.ready.request
      let (expected, after) := state.install promotion
      let actual ← writer.routes.install promotion
      require (actual = expected)
        s!"{request.scope}/{request.operation} install: expected {repr expected}, got {repr actual}"
      pure after
  let snapshot ← reader.observe state.scope
  require (snapshot = after.view)
    s!"{state.scope} snapshot: expected {repr after.view}, got {repr snapshot}"
  return after

private def generatedHistory (store other : Store) (epoch offset : Nat) (sharedEndpoint : Bool) :
    IO Unit := do
  let scope := s!"generated/{epoch}/{offset}/{sharedEndpoint}"
  let original : Route := ⟨"writer-a", epoch⟩
  let intermediate : Route := ⟨if sharedEndpoint then original.writer else "writer-b", epoch + 1⟩
  let latest : Route := ⟨"writer-c", epoch + 2⟩
  let reserve : Request := ⟨"first", scope, original, intermediate, position offset⟩
  let advance : Request := ⟨"second", scope, intermediate, latest, position (offset + 2)⟩
  let firstInstall ← checked (evidence reserve (offset + 2))
  let retryInstall ← checked (evidence reserve (offset + 4))
  let nextInstall ← checked (evidence advance (offset + 6))
  let changed := { reserve with candidate := latest }
  let changedInstall ← checked (evidence changed (offset + 3))
  let competing := { changed with operation := "other" }
  let competingInstall ← checked (evidence competing (offset + 3))
  require ((← store.provision scope original (position offset)) = .created) "provision generated scope"
  let commands : List Command :=
    [ .begin { reserve with expected.writer := "different-writer" },
      .begin { reserve with watermark := position (offset + 1) },
      .begin { reserve with candidate.epoch := original.epoch },
      .install firstInstall,
      .begin reserve,
      .begin changed,
      .install changedInstall,
      .begin competing,
      .install competingInstall,
      .begin reserve,
      .install firstInstall,
      .begin { advance with watermark := position offset },
      .begin advance,
      .begin reserve,
      .install retryInstall,
      .install nextInstall,
      .install changedInstall,
      .begin { reserve with operation := "stale" },
      .begin reserve,
      .install retryInstall ]
  let _ ← commands.foldlM (compareStep store other) (State.initial scope original (position offset))

private def compareGeneratedHistories (store other : Store) : IO Unit := do
  for epoch in [0, 1, 2 ^ 64] do
    for offset in [0, 31, 2 ^ 128] do
      for sharedEndpoint in [false, true] do
        generatedHistory store other epoch offset sharedEndpoint

private def compareLargeReceipt (store other : Store) : IO Unit := do
  let watermark : Position := ⟨String.ofList (List.replicate (17 * 1024) 'x'), 100⟩
  let longKey := String.ofList (List.replicate 4096 'λ')
  let request := { first with scope := "large\x00:" ++ longKey, operation := "once:" ++ longKey, watermark }
  let promotion ← checked (evidence request 120)
  require ((← store.provision request.scope request.expected watermark) = .created)
    "provision large-receipt scope"
  let start := State.initial request.scope request.expected watermark
  let pending ← compareStep store other start (.begin request)
  let published ← compareStep other store pending (.install promotion)
  let _ ← compareStep store other published (.begin request)

private def recover (store other : Store) : IO Unit := do
  let receipt := evidence first 120
  require ((← store.observe scope) = .active middleRoute (position 120))
    "reopen lost the published route or final protection"
  require ((← store.provision scope oldRoute (position 100)) = .existing)
    "could not recover the original scope binding"
  require ((← store.provision scope middleRoute (position 120)) = .conflict)
    "a reopened scope accepted a different initial binding"
  require ((← store.routes.begin first) = .completed receipt)
    "historical begin did not recover the exact receipt"
  require ((← store.routes.begin second) = .pending)
    "a later epoch could not reserve its predecessor"
  let later := evidence second 150
  require ((← store.routes.install (← checked later)) = .published later)
    "a second promotion could not install its route"
  require ((← store.routes.install (← checked receipt)) = .published receipt)
    "exact historical retry lost its receipt"
  require ((← store.routes.install (← checked (evidence first 130))) = .published receipt)
    "fresh observations replaced the exact operation's retained receipt"
  let changed := { first with candidate := newRoute }
  require ((← store.routes.install (← checked (evidence changed 130))) = .conflict)
    "historical retry accepted a different request under the operation identity"
  require ((← store.routes.begin { first with operation := "stale" }) = .refused)
    "a delayed fresh operation replaced a newer writer"
  require ((← store.observe scope) = .active newRoute (position 150))
    "historical observations rolled back route or protection"
  race store other
  compareGeneratedHistories store other
  compareLargeReceipt store other
  IO.println "Promotion routes matched the Lean model across generated histories."

-- Block or substitute each route write independently. In particular,
-- silent suppression of the companion statement must abort the first.
private def interruptedWrite (store : Store) (backend executable database : String) : IO Unit := do
  let sqlite := fun statement => IO.Process.run {
    cmd := executable
    args := #["-batch", "-bail", "-init", "/dev/null", "-ifexists", "--", database, statement] }
  let postgres := Hydra.Completion.Postgres.transactionOn {
    cmd := executable, args := #["--dbname", database] }
  let q := { first with scope := "interrupted" }
  let p ← checked (evidence q 125)
  let blocked {α} (verb table field : String) (action : IO α) := do
    if backend = "sqlite" then
      for failure in ["ABORT,'injected'", "IGNORE"] do
        discard <| sqlite s!"CREATE TRIGGER interrupt_write BEFORE {verb} ON hydra_promotion_{table}
          BEGIN SELECT RAISE({failure}); END;"
        let result ← action.toBaseIO
        discard <| sqlite "DROP TRIGGER interrupt_write;"
        let .error _ := result | throw (IO.userError s!"accepted {verb} {table} with RAISE({failure})")
    else
      for body in ["RETURN NULL;", s!"NEW.{field} := ''::bytea; RETURN NEW;"] do
        discard <| postgres s!"
          CREATE FUNCTION hydra_promotion_route.interrupt_write() RETURNS trigger LANGUAGE plpgsql AS
            $$ BEGIN {body} END $$;
          CREATE TRIGGER interrupt_write BEFORE {verb} ON hydra_promotion_route.{table}
            FOR EACH ROW EXECUTE FUNCTION hydra_promotion_route.interrupt_write();" false
        let result ← action.toBaseIO
        discard <| postgres s!"
          DROP TRIGGER interrupt_write ON hydra_promotion_route.{table};
          DROP FUNCTION hydra_promotion_route.interrupt_write();" false
        let .error _ := result | throw (IO.userError s!"accepted {verb} {table} with {body}")
  let provision := store.provision q.scope q.expected q.watermark
  blocked "INSERT" "routes" "initial_position" provision
  require ((← store.observe q.scope) = .unknown) "failed provisioning changed the scope"
  require ((← provision) = .created) "could not retry provisioning"
  blocked "INSERT" "operations" "request" (store.routes.begin q)
  blocked "UPDATE" "routes" "protected_position" (store.routes.begin q)
  require ((← store.observe q.scope) = .active q.expected q.watermark) "withdrawal leaked"
  require ((← store.routes.begin q) = .pending) "orphan reservation blocked retry"
  for (table, field) in [("operations", "receipt"), ("routes", "current_route")] do
    blocked "UPDATE" table field (store.routes.install p)
    require ((← store.observe q.scope) = .pending q) "partial publication changed the join"
    require ((← store.routes.begin q) = .pending) "receipt escaped rollback"
  require ((← store.routes.install p) = .published p.receipt) "could not retry publication"

-- Two independently persisted route reservations. The closed reply gates,
-- old process exclusion and candidate observations are supplied by the test.
private def sharedSwitch (client file : String) : IO Unit := do
  let reopen := fun suffix => Hydra.Completion.PromotionRoute.SQLite.openStore client (file ++ suffix : String)
  let left ← reopen ".left"
  let right ← reopen ".right"
  let sibling := { first with scope := "sibling" }
  for (store, q) in [(left, first), (right, sibling)] do
    require ((← store.provision q.scope oldRoute q.watermark) = .created) "missing shared route"
  require ((← left.routes.begin first) = .pending) "left reservation failed"
  let one ← checked (evidence first 120)
  let copy ← checked (evidence sibling 120)
  let two ← checked (evidence sibling 140)
  let plan : SharedWriter.Plan := ⟨"switch", oldRoute.writer, middleRoute.writer, [first, sibling]⟩
  let binding : SharedWriter.Binding := ⟨plan, "old#1", "new#1"⟩
  let some cell := SharedWriter.Claim.take ⟨0, false⟩ | throw (IO.userError "no claim")
  let projected : SharedWriter.Switch := ⟨binding, [one.ready, copy.ready], cell⟩
  require (SharedWriter.authorize plan plan projected.evidence).isSome
    "inventory alone should accept the projection"
  let observe (s : Store) (q : Request) (offset : Nat) : IO SharedWriter.RouteCut := do
    return ⟨← s.observe q.scope, ⟨q.scope, q.expected, position offset, some q⟩, some ⟨q⟩⟩
  let a ← observe (← reopen ".left") first 120
  let cuts (b : SharedWriter.RouteCut) (name : String) := if name = first.scope then a else b
  let unreserved ← observe right sibling 120
  require (projected.consume projected.ticket binding (cuts unreserved)).isNone
    "one aggregate reservation authorized two routes"
  require ((← right.routes.begin sibling) = .pending) "right reservation failed"
  let b ← observe (← reopen ".right") sibling 140
  require (projected.consume projected.ticket binding (cuts b)).isNone
    "the copied cutoff lost an independently protected reply"
  let exact : SharedWriter.Switch := ⟨binding, [two.ready, one.ready], cell⟩
  require (exact.consume projected.ticket binding (cuts b)).isNone
    "a sender crossed preparations at the same generation"
  let some issued := exact.consume exact.ticket binding (cuts b)
    | throw (IO.userError "independent reservations and cutoffs refused")
  let install (store : Store) (p : VerifiedPromotion) := do
    let some recovered := issued.recover binding p.activated
      | throw (IO.userError "exact confirmation failed")
    require ((← store.routes.install recovered) = .published p.receipt)
      "shared activation changed the retained cut"
  install left one
  require ((← (← reopen ".right").observe sibling.scope) = .pending sibling)
    "left publication consumed sibling"
  install (← reopen ".right") two
  for (suffix, p) in [(".left", one), (".right", two)] do
    let store ← reopen suffix
    require ((← store.routes.begin p.ready.request) = .completed p.receipt)
      "recovery lost an independent receipt"
    require ((← store.observe p.ready.request.scope) = .active middleRoute p.ready.fence.watermark)
      "recovery lost an independent cutoff"

def main (args : List String) : IO Unit := do
  legacyEncoding
  let [phase, backend, executable, database] := args
    | throw (IO.userError "expected seed|publish|recover sqlite|postgres CLIENT DATABASE")
  let openStore : IO Store := match backend with
    | "sqlite" => Hydra.Completion.PromotionRoute.SQLite.openStore executable database
    | "postgres" => Hydra.Completion.PromotionRoute.Postgres.openWith
        (Hydra.Completion.Postgres.transactionOn { cmd := executable, args := #["--dbname", database] })
    | _ => throw (IO.userError "unknown promotion route test backend")
  let store ← openStore
  match phase with
  | "seed" =>
    interruptedWrite store backend executable database
    seed store
    if backend = "sqlite" then sharedSwitch executable database
  | "publish" => publish store
  | "recover" => recover store (← openStore)
  | _ => throw (IO.userError "unknown promotion route test phase")
