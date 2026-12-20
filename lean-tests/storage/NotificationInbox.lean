import Mathlib.Data.Nat.Pairing
import HydraNotificationsJson.BuildDecisions
import HydraNotificationsJson.Occurrence
import HydraNotificationsSQLite.BuildDecisions
import HydraNotifications.Notifications.Subscribers
import HydraNotificationsLaws.Notifications.Subscribers
import HydraNotificationsSQLiteLaws.BuildDecisions

open Hydra.Controller.Notifications

private abbrev Row := Occurrence (Nat × Nat) Nat Nat
private abbrev Journal := Store (Nat × Nat) Nat Nat Row

private def db (sqlite file sql : String) : IO String := do
  let output ← IO.Process.run {cmd := sqlite, args := #["-batch", "-bail", file, sql]}
  return output.trimAscii.toString

-- Count actual admissions independently of the adapter's replies.
private def countAdmissions (sqlite path : String) : IO Unit := do
  discard <| db sqlite path "
    CREATE TABLE IF NOT EXISTS admissions(id BLOB);
    CREATE TRIGGER IF NOT EXISTS deposit AFTER INSERT ON hydra_notifications
      BEGIN INSERT INTO admissions VALUES(NEW.id); END;"

private def openDB (sqlite path : String) : IO Journal := do
  let history ← SQLite.provision sqlite path
  countAdmissions sqlite path
  return history.publisher "journal"

private def require (b : Bool) (msg : String) : IO Unit :=
  unless b do throw (IO.userError msg)

private def exercise (sqlite dir : String) : IO Unit := do
  let src := dir ++ "/sender"
  let dst := dir ++ "/inbox"
  let row := Subscribers.occurrence 5 17 42
  let other := Subscribers.occurrence 7 17 43
  let sender ← openDB sqlite src
  let inbox ← openDB sqlite dst
  let interrupted := {inbox with record := fun r => do
    let written ← inbox.record r
    if r.id = row.id then throw (IO.userError "lost after commit")
    return written}
  require ((← sender.record row) == .recorded) "first sender occurrence was not fresh"
  require ((← sender.record other) == .recorded) "second sender occurrence was not fresh"
  let .ok [((5, 17), .error err), ((7, 17), .ok (.acknowledgement .recorded))] ←
      reconcile sender (Inbox.receiver interrupted) [row.id]
    | throw (IO.userError "expected a lost reply followed by a successful delivery")
  require (err.toString == "lost after commit") s!"unexpected deposit failure {err}"
  require ((← sender.pending) == [row]) "expected only the interrupted occurrence pending at sender"
  require ((← inbox.pending) == [row, other]) "recipient did not receive both occurrences"
  require ((← inbox.acknowledge row row) == .recorded) "recipient acknowledgement was not recorded"
  let sender' ← openDB sqlite src
  let replacement ← openDB sqlite dst
  let recover := Inbox.receiver replacement
  let .ok [((5, 17), .ok (.acknowledgement .recorded))] ←
      reconcile sender' recover [other.id, (99, 17), other.id]
    | throw (IO.userError "expected exact interrupted occurrence despite irrelevant repeated hints")
  require ((← sender'.lookup row.id) == some ⟨row.binding, some row⟩)
    "sender receipt missing or changed"
  require ((← replacement.lookup row.id) == some ⟨row.binding, some row⟩)
    "recipient lost its receipt"
  let count := "SELECT count(*) FROM admissions;"
  require ((← db sqlite dst count) == "2") "the same inbox admitted a duplicate"
  let .ok [] ← reconcile sender' recover [row.id]
    | throw (IO.userError "sender attempted an acknowledged occurrence again")
  let wrong := Subscribers.occurrence 5 17 99
  require ((← recover.deliver wrong) == none) "recipient accepted a changed payload"
  require (!(← recover.verify wrong wrong)) "changed payload verified against the original binding"
  require (!(← recover.verify row other)) "a different occurrence verified as a receipt"
  let unrelated ← openDB sqlite (dir ++ "/different")
  let fresh := Inbox.receiver unrelated
  require (!(← fresh.verify row row)) "an empty replacement verified the original receipt"
  require ((← fresh.deliver row) == some row) "fresh inbox refused a new admission"
  require ((← db sqlite (dir ++ "/different") count) == "1")
    "fresh inbox did not admit its own copy"
  IO.println "Recovered the lost reply without erasing a recipient acknowledgement."

-- No hints at any point. Both attempted calls fail after committing at
-- different stores. Only one of the two subscriber keys remains pending.
private def subscribers (sqlite dir : String) : IO Unit := do
  let src := dir ++ "/publisher"
  let left := dir ++ "/left"
  let right := dir ++ "/right"
  let event := 2 ^ 65 + 1
  let a := Subscribers.occurrence event 11 47
  let b := Subscribers.occurrence event 12 47
  let publisher ← openDB sqlite src
  let first ← openDB sqlite left
  let second ← openDB sqlite right
  for row in [a, b] do
    require ((← publisher.record row) == .recorded)
      s!"subscriber {row.id.2} lost its independent slot"
  let lostDeposit := {first with record := fun row => do
    require ((← first.record row) == .recorded) "expected first admission to the left inbox"
    throw (IO.userError "left deposit reply lost")}
  let lostAck := {publisher with acknowledge := fun row receipt => do
    require (row == b && receipt == b) "acknowledged the wrong subscriber"
    require ((← publisher.acknowledge row receipt) == .recorded) "right receipt did not commit"
    throw (IO.userError "right acknowledgement reply lost")}
  let receivers := Subscribers.receiver (fun sub => if sub = 11 then lostDeposit else second)
  let .ok [(idA, .error ea), (idB, .error eb)] ← reconcile lostAck receivers []
    | throw (IO.userError "expected an uncertain result for each subscriber")
  require (idA == a.id && ea.toString == "left deposit reply lost")
    s!"unexpected left result {idA} {ea}"
  require (idB == b.id && eb.toString == "right acknowledgement reply lost")
    s!"unexpected right result {idB} {eb}"
  require ((← publisher.pending) == [a]) "uncertain replies incorrectly decided pending status"
  require ((← first.pending) == [a]) "left inbox received the wrong subscriber"
  require ((← second.pending) == [b]) "right inbox received the wrong subscriber"
  require ((← first.acknowledge a a) == .recorded) "could not acknowledge left downstream"
  let sender ← openDB sqlite src
  let retry ← openDB sqlite left
  let skipped ← openDB sqlite right
  let calls ← IO.mkRef ([] : List ((Nat × Nat) × WriteResult))
  let trace := fun (target : Journal) => {target with record := fun row => do
    let result ← target.record row
    calls.modify ((row.id, result) :: ·)
    return result}
  let replacement := Subscribers.receiver (fun sub => trace (if sub = 11 then retry else skipped))
  let .ok [(id, .ok (.acknowledgement .recorded))] ← reconcile sender replacement []
    | throw (IO.userError "replacement failed to acknowledge the pending subscriber")
  require (id == a.id) "replacement retried the wrong subscriber"
  for row in [a, b] do
    require ((← sender.lookup row.id) == some ⟨row.binding, some row⟩)
      s!"sender lost the receipt for subscriber {row.id.2}"
  require ((← retry.lookup a.id) == some ⟨a.binding, some a⟩)
    "left downstream acknowledgement changed"
  require ((← skipped.pending) == [b]) "right downstream state changed"
  let .ok [] ← reconcile sender replacement []
    | throw (IO.userError "acknowledged subscribers returned to the pending inventory")
  let inconsistent : Row := ⟨(event, 11), 12, 47⟩
  require ((← replacement.deliver inconsistent) == none) "inconsistent destination admitted"
  require (!(← replacement.verify a b)) "cross-subscriber receipt accepted"
  require ((← calls.get) == [(a.id, .replayed)])
    "expected exactly one attempted deposit, a left replay"
  for path in [left, right] do
    require ((← db sqlite path "SELECT count(*) FROM admissions;") == "1")
      s!"duplicate admission at {path}"
  IO.println "Recovered separate subscriber receipts after both replies and all hints were lost."

-- Both senders own local event 5 and owe the same subscriber the same
-- payload. Reopen both journals after interruption before the sender write.
private def publishers (sqlite dir : String) (withOrigin : Bool) : IO Unit := do
  let basePath := dir ++ (if withOrigin then "/scoped-" else "/unscoped-")
  let path := basePath ++ "shared"
  for origin in [11, 12] do
    let event := if withOrigin then Nat.pair origin 5 else 5
    let row := Subscribers.occurrence event 17 42
    let file := basePath ++ toString origin
    let sender ← openDB sqlite file
    let inbox ← openDB sqlite path
    require ((← sender.record row) == .recorded) "expected an independent publication"
    let cut := {sender with acknowledge := fun _ _ => throw (IO.userError "interrupted")}
    let .ok [(_, .error cause)] ← reconcile cut (Subscribers.receiver fun _ => inbox) []
      | throw (IO.userError "expected an interrupted sender write")
    require (cause.toString == "interrupted" && (← sender.pending) == [row])
      "the sender lost its pending publication"
    let retry ← openDB sqlite file
    let shared ← openDB sqlite path
    let .ok [(id, .ok (.acknowledgement .recorded))] ←
        reconcile retry (Subscribers.receiver fun _ => shared) []
      | throw (IO.userError "expected a verified inbox admission")
    require (id == row.id && (← retry.lookup id) == some ⟨row.binding, some row⟩)
      "the sender did not retain its exact receipt"
  let admissions ← db sqlite path "SELECT count(*) FROM admissions;"
  require (admissions == (if withOrigin then "2" else "1")) "unexpected number of shared inbox admissions"
  let key := if withOrigin then "publisher and event" else "local event alone"
  IO.println s!"Using {key}, two publishers acknowledged {admissions} inbox admission(s)."

-- The recipient owns its own receipt vocabulary. Check the first accepted
-- value survives conflicts and that a failed snapshot is never empty.
private def history (sqlite dir : String) : IO Unit := do
  let path := dir ++ "/history"
  let original ← SQLite.provision sqlite path
  let scope := "a'|\nλ\x00b"
  let first : Store String String String String := original.store scope
  let other : Store String String String String := original.store "a'|\nλ"
  let large := String.ofList (List.replicate 40000 'x')
  let a : Occurrence String String String := ⟨"a", scope, large⟩
  let b : Occurrence String String String := ⟨"b", "", scope⟩
  let changed := {a with binding := ⟨"", large⟩}
  require ((← first.acknowledge a scope) == .unknown) "acknowledged an absent occurrence"
  for row in [b, a] do
    require ((← first.record row) == .recorded) "missing new binding"
  require ((← first.pending) == [a, b]) "incomplete or unordered inventory"
  require ((← other.pending) == []) "pending rows leaked across scopes"
  require ((← other.record changed) == .recorded) "independent key unavailable"
  require ((← first.record changed) == .conflict) "changed destination replayed"
  require ((← first.acknowledge changed scope) == .conflict) "acknowledged wrong destination"
  require ((← first.acknowledge a scope) == .recorded) "receipt missing"
  let replacement ← SQLite.resume sqlite path original.identity
  let reopened : Store String String String String := replacement.store scope
  require ((← reopened.acknowledge a scope) == .replayed) "receipt failed to replay"
  require ((← reopened.acknowledge a "") == .conflict) "accepted a later receipt"
  require ((← reopened.record a) == .replayed) "exact binding failed to replay"
  require ((← reopened.lookup a.id) == some ⟨a.binding, some scope⟩) "first receipt changed"
  require ((← reopened.pending) == [b] && (← other.pending) == [changed]) "wrong pending scope"
  IO.FS.rename path (path ++ ".retained")
  let fresh ← SQLite.provision sqlite path
  let .error _ ← (SQLite.resume sqlite path original.identity).toBaseIO
    | throw (IO.userError "resumed an unrelated history")
  let .error _ ← reopened.pending.toBaseIO
    | throw (IO.userError "missing history appeared empty")
  let .error _ ← (reopened.record a).toBaseIO
    | throw (IO.userError "wrote to another history")
  let empty : Store String String String String := fresh.store scope
  require ((← empty.pending) == []) "guard did not protect the unrelated history"
  discard <| db sqlite path "DROP TABLE hydra_notifications;"
  let .error _ ← (SQLite.provision sqlite path).toBaseIO
    | throw (IO.userError "recreated a lost journal under its old identity")
  let .error _ ← empty.pending.toBaseIO
    | throw (IO.userError "lost table appeared empty")

private def provisioning (sqlite dir : String) : IO Unit := do
  let path := dir ++ "/provision"
  -- An existing index forces the second CREATE TABLE to fail. The first
  -- table must disappear too, so a later fresh provision can succeed.
  discard <| db sqlite path "
    CREATE TABLE unrelated (n INTEGER);
    CREATE INDEX hydra_notifications_lineage ON unrelated(n);"
  let .error _ ← (SQLite.provision sqlite path).toBaseIO
    | throw (IO.userError "provisioned despite a schema collision")
  let tables := "SELECT count(*) FROM sqlite_schema WHERE type = 'table'
    AND name IN ('hydra_notifications', 'hydra_notifications_lineage');"
  require ((← db sqlite path tables) == "0") "failed provision left a partial journal"
  discard <| db sqlite path "DROP INDEX hydra_notifications_lineage;"
  let peer ← IO.asTask (prio := .dedicated) (SQLite.provision sqlite path)
  let original ← SQLite.provision sqlite path
  let concurrent ← IO.ofExcept (← IO.wait peer)
  require (concurrent.identity == original.identity) "concurrent provision split the history"
  let store : Journal := original.publisher "test"
  require ((← store.record (Subscribers.occurrence 5 17 42)) == .recorded) "record failed"
  discard <| db sqlite path "DROP TABLE hydra_notifications_lineage;"
  let .error _ ← (SQLite.provision sqlite path).toBaseIO
    | throw (IO.userError "attached a new identity to retained rows")
  require ((← db sqlite path tables) == "1") "failed provision recreated the lost lineage"
  require ((← db sqlite path "SELECT count(*) FROM hydra_notifications;") == "1")
    "failed provision removed retained rows"

-- A view can still return a matching lineage or a plausible empty journal.
-- Check the original handle as well as reopening after each replacement.
private def replacements (sqlite dir : String) : IO Unit := do
  for table in ["hydra_notifications", "hydra_notifications_lineage"] do
    let path := dir ++ "/" ++ table
    let original ← SQLite.provision sqlite path
    let store : Journal := original.publisher "test"
    let row := Subscribers.occurrence 5 17 42
    require ((← store.record row) == .recorded) "record failed before replacement"
    let keep := if table == "hydra_notifications" then "0" else "1"
    discard <| db sqlite path s!"
      ALTER TABLE {table} RENAME TO retained;
      CREATE VIEW {table} AS SELECT * FROM retained WHERE {keep};"
    let .error _ ← store.pending.toBaseIO
      | throw (IO.userError s!"old handle accepted replacement view {table}")
    let .error _ ← (SQLite.resume sqlite path original.identity).toBaseIO
      | throw (IO.userError s!"resumed replacement view {table}")
  let path := dir ++ "/wal"
  require ((← db sqlite path "PRAGMA journal_mode = WAL;") == "wal") "WAL setup failed"
  let .error _ ← (SQLite.provision sqlite path).toBaseIO
    | throw (IO.userError "provisioned a WAL database")
  require ((← db sqlite path "PRAGMA journal_mode;") == "wal") "provision changed WAL mode"
  require ((← db sqlite path "SELECT count(*) FROM sqlite_schema;") == "0")
    "provision changed the WAL database schema"

-- A v1 key includes the kind. The v1 codec permits decision strings
-- outside the three emitted by the gateway, including the empty string.
open scoped Hydra.Controller.Notifications.OccurrenceJson in
private def legacyReceipt : IO Unit := do
  let subscriber := r#"{"generation":1,"name":"audit"}"#
  let event := r#"{"attempt":0,"generation":0,"history":"H","invocation":1,"jobset":"J","# ++
    r#""kind":"other","project":"P","request":2}"#
  let key := "[" ++ event ++ "," ++ subscriber ++ "]"
  let bytes := "[" ++ key ++ ",[" ++ subscriber ++
    r#",{"decision":"","job":["job"],"output":"out"}]]"#
  let restored : BuildDecisions.Row ← IO.ofExcept (Lean.Json.parse bytes >>= Lean.fromJson?)
  require ((Lean.toJson restored.id).compress == key && (Lean.toJson restored).compress == bytes)
    "changed the persisted notification key or receipt"
  let (original, sub) := restored.id
  require (BuildDecisions.V1.outboxScope original.history sub ==
    (r#"["build-decisions-v1",["H","# ++ subscriber ++ "]]")) "changed the outbox scope"
  let other := Subscribers.occurrence {original with kind := "build-decision"} sub restored.binding.payload
  let changed := Subscribers.occurrence original sub {restored.binding.payload with decision := "success"}
  let empty : State _ _ _ BuildDecisions.Row := fun _ => none
  let ledger := (empty.record restored.id restored.binding).2
  require ((ledger.record other.id other.binding).1 == .recorded && (ledger.record changed.id changed.binding).1 == .conflict)
    "aliased two event kinds or discarded a decision conflict"

-- The same physical inbox can contain an exact prior admission from
-- another source or subscription. Neither operation may accept its row.
private def buildDecisions (sqlite dir : String) : IO Unit := do
  let path := dir ++ "/decisions"
  let inbox ← SQLite.provision sqlite path
  let route : SQLite.BuildDecisions.Route := ⟨"status", 1, ⟨path, inbox.identity⟩⟩
  let event : BuildDecisions.Event := {
    history := "source", project := "p", jobset := "j", invocation := 1,
    attempt := 2, request := 3, generation := 4 }
  let row : BuildDecisions.Row :=
    Subscribers.occurrence event route.subscriber ⟨["build"], "out", "success"⟩
  let receiver ← route.receiver sqlite event.history
  require ((← receiver.deliver row) == some row) "build decision admission failed"
  require (← receiver.verify row row) "matching build decision receipt failed"
  let changed := { route with generation := 2 }
  for wrong in [← route.receiver sqlite "other", ← changed.receiver sqlite event.history] do
    require ((← wrong.deliver row) == none) "foreign build decision replay was accepted"
    require (!(← wrong.verify row row)) "foreign build decision receipt was accepted"

  -- Lose the inbox row after the successful insert. The receiver must
  -- confirm the admission independently before offering the sender a receipt.
  let src := dir ++ "/decision-sender"
  let sender ← SQLite.provision sqlite src
  let outbox := SQLite.BuildDecisions.outbox sender event.history route
  let fresh : BuildDecisions.Row :=
    Subscribers.occurrence {event with request := 4} route.subscriber row.binding.payload
  let inconsistent := {fresh with binding := {fresh.binding with destination := changed.subscriber}}
  require ((← receiver.deliver inconsistent) == none) "accepted inconsistent destination"
  require ((← db sqlite path "SELECT count(*) FROM hydra_notifications;") == "1")
    "a mismatched route reached the inbox"
  require ((← outbox.record fresh) == .recorded) "missing decision before verification cut"
  discard <| db sqlite path "
    CREATE TRIGGER lose AFTER INSERT ON hydra_notifications
      BEGIN DELETE FROM hydra_notifications WHERE scope = NEW.scope AND id = NEW.id; END;"
  let .ok [(id, .ok .rejectedReceipt)] ← reconcile outbox receiver []
    | throw (IO.userError "accepted a decision without a confirming read")
  require (id == fresh.id && (← outbox.pending) == [fresh]) "lost the unconfirmed decision"
  discard <| db sqlite path "DROP TRIGGER lose;"

  let resumed := SQLite.BuildDecisions.outbox (← SQLite.resume sqlite src sender.identity) event.history route
  let replacement ← route.receiver sqlite event.history
  let beforeAdmission ← IO.FS.readBinFile path
  let .ok [(id, .ok (.acknowledgement .recorded))] ← reconcile resumed replacement []
    | throw (IO.userError "did not recover the unconfirmed decision")
  require (id == fresh.id && (← resumed.lookup id) == some ⟨fresh.binding, some fresh⟩ &&
    (← replacement.verify fresh fresh)) "recovered the wrong decision or receipt"

  -- A concurrent acknowledgement can make an inventory stale. The sender
  -- short-circuits before the receiver, even with a mismatched route.
  let stale := {resumed with pending := pure [fresh]}
  let foreign ← route.receiver sqlite "other"
  let .ok [(_, .ok .alreadyAcknowledged)] ← reconcile stale foreign []
    | throw (IO.userError "prior receipt was treated as a new acknowledgement")
  require (!(← foreign.verify fresh fresh)) "the foreign receiver accepted the later decision"
  require (!(← BuildDecisions.retained resumed foreign fresh)) "ignored the receiver's scope"
  require (!(← BuildDecisions.retained resumed replacement row)) "accepted inbox admission alone"

  -- Deliberately violate continuity while preserving the inbox identity.
  -- The SQLite processes have exited before each snapshot or replacement.
  let admitted ← IO.FS.readBinFile path
  for (snapshot, expected) in [(admitted, true), (beforeAdmission, false), (admitted, true)] do
    IO.FS.writeBinFile path snapshot
    let reopened ← route.receiver sqlite event.history
    for hints in [[], [fresh.id, fresh.id]] do
      let .ok [] ← reconcile resumed reopened hints
        | throw (IO.userError "a hint revived an acknowledged sender row")
      require ((← resumed.lookup fresh.id) == some ⟨fresh.binding, some fresh⟩)
        "the publisher lost its exact receipt"
      require ((← BuildDecisions.retained resumed reopened fresh) == expected)
        "failed to distinguish a rolled-back inbox from a retained admission"
      require ((← reopened.verify fresh fresh) == expected) "the check changed admission"

-- Substitute a different history explicitly at the generic inbox port.
-- SQLite.resume would reject it under the original identity. Both histories
-- confirm the same admission, but a consumer retry distinguishes them.
private def consumerRetry (sqlite dir : String) : IO Unit := do
  let row : Row := Subscribers.occurrence 8 17 42
  let run := fun (label : String) (substitute : Bool) (hints : List (Nat × Nat)) => do
    let src := dir ++ "/" ++ label ++ "-sender"
    let dst := dir ++ "/" ++ label ++ "-recipient"
    let sender ← openDB sqlite src
    let history ← SQLite.provision sqlite dst
    let original : Store (Nat × Nat) Nat Nat String := history.store "consumer"
    let cut := {original with record := fun occurrence => do
      let .recorded ← original.record occurrence | throw (IO.userError "unexpected prior admission")
      throw (IO.userError "lost admission reply")}
    require ((← sender.record row) == .recorded) "missing publisher record"
    let .ok [(_, .error cause)] ← reconcile sender (Inbox.receiver cut) []
      | throw (IO.userError "expected an interrupted admission")
    require (cause.toString == "lost admission reply" && (← sender.pending) == [row] &&
      (← original.pending) == [row]) "wrong cut between admission and publisher acknowledgement"
    require ((← original.acknowledge row "first") == .recorded) "missing consumer receipt"
    let replacement : Store (Nat × Nat) Nat Nat String ← if substitute then do
        let other : Store (Nat × Nat) Nat Nat String :=
          (← SQLite.provision sqlite (dst ++ "-substitute")).store "consumer"
        require ((← other.record row) == .recorded && (← other.acknowledge row "second") == .recorded)
          "failed to construct the competing consumer history"
        pure other
      else
        pure ((← SQLite.resume sqlite dst history.identity).store "consumer")
    require ((← original.pending).isEmpty && (← replacement.pending).isEmpty)
      "different consumer pending inventories"
    let expected := if substitute then "second" else "first"
    require ((← replacement.lookup row.id) == some ⟨row.binding, some expected⟩)
      "unexpected consumer receipt before publisher retry"
    let retry ← openDB sqlite src
    let .ok [(id, .ok (.acknowledgement .recorded))] ← reconcile retry (Inbox.receiver replacement) hints
      | throw (IO.userError "publisher could not recover admission")
    require (id == row.id && (← retry.lookup id) == some ⟨row.binding, some row⟩ &&
      (← retry.pending).isEmpty) "different publisher receipt after recovery"
    let reply ← replacement.acknowledge row "first"
    require ((← replacement.lookup id) == some ⟨row.binding, some expected⟩)
      "consumer retry changed the retained receipt"
    return reply
  for (label, hints) in [("poll", []), ("hint", [row.id, row.id])] do
    require ((← run (label ++ "-same") false hints) == .replayed) "lost the original receipt"
    require ((← run (label ++ "-other") true hints) == .conflict) "missed the changed receipt"


-- Compare fixed interruptions by key with a sender that loses connectivity
-- after its first acknowledgement commits but before returning the reply.
private def compareHints (sqlite dir : String) : IO Unit := do
  let event : BuildDecisions.Event := {
    history := "source", project := "p", jobset := "j", invocation := 1,
    attempt := 2, request := 3, generation := 4 }
  let notice := fun source => Subscribers.occurrence source
    (⟨"status", 1⟩ : BuildDecisions.Subscriber) (⟨["build"], "out", "success"⟩ : BuildDecisions.Payload)
  let a := notice event
  let b := notice {event with generation := 5}
  let fresh := notice {event with invocation := 2, request := 4, generation := 0}
  let run := fun (name : String) (firstOnly : Bool) hints => do
    let src := dir ++ "/" ++ name ++ "-sender"
    let dst := dir ++ "/" ++ name ++ "-inbox"
    let sender ← SQLite.provision sqlite src
    let inbox ← SQLite.provision sqlite dst
    countAdmissions sqlite dst
    let route : SQLite.BuildDecisions.Route := ⟨"status", 1, ⟨dst, inbox.identity⟩⟩
    let outbox := SQLite.BuildDecisions.outbox sender event.history route
    let receiver ← route.receiver sqlite event.history
    for row in [a, b] do
      require ((← outbox.record row) == .recorded) "missing build decision"
    let committed ← IO.mkRef false
    let interrupted := {receiver with deliver := fun row => do
      let result ← receiver.deliver row
      if !firstOnly && row == a then throw (IO.userError "lost admission reply")
      return result}
    let lostAck := {outbox with acknowledge := fun row receipt => do
      if firstOnly then
        unless ← committed.get do
          let .recorded ← outbox.acknowledge row receipt | throw (IO.userError "first write refused")
          committed.set true
        throw (IO.userError "uncertain acknowledgement")
      let result ← outbox.acknowledge row receipt
      if row == b then throw (IO.userError "lost acknowledgement reply")
      return result}
    let .ok attempts ← reconcile lostAck interrupted hints
      | throw (IO.userError "could not read the original inventory")
    for (id, result) in attempts do
      let .error cause := result | throw (IO.userError "expected a lost reply")
      let expected := if firstOnly then "uncertain acknowledgement"
        else if id == a.id then "lost admission reply" else "lost acknowledgement reply"
      require (cause.toString == expected) "wrong interruption point"

    let reopened := SQLite.BuildDecisions.outbox (← SQLite.resume sqlite src sender.identity) event.history route
    let replacement ← route.receiver sqlite event.history
    let [first, last] := attempts.map Prod.fst | throw (IO.userError "expected two original attempts")
    let (pending, accepted) := if firstOnly && first == a.id then (b, a) else (a, b)
    require ((← reopened.pending) == [pending] && (← reopened.lookup pending.id) == some ⟨pending.binding, none⟩)
      "the wrong decision survived as pending"
    require ((← reopened.lookup accepted.id) == some ⟨accepted.binding, some accepted⟩)
      "lost the committed receipt"
    for row in [a, b] do
      require (← replacement.verify row row) "missing pre-cut inbox admission"
    let .ok [(id, .ok (.acknowledgement .recorded))] ← reconcile reopened replacement hints
      | throw (IO.userError "did not recover the interrupted admission")
    require (id == pending.id) "retried the acknowledged decision"
    require ((← reopened.record fresh) == .recorded) "fresh decision refused after recovery"
    let .ok [(next, .ok (.acknowledgement .recorded))] ← reconcile reopened replacement []
      | throw (IO.userError "fresh decision required a wake-up")
    require (next == fresh.id && (← reopened.pending).isEmpty) "unfinished build decisions"
    for row in [a, b, fresh] do
      require ((← reopened.lookup row.id) == some ⟨row.binding, some row⟩) "wrong sender receipt"
      require (← replacement.verify row row) "wrong retained inbox binding"
    require ((← db sqlite dst "SELECT count(*) FROM admissions;") == "3") "duplicate inbox deposit"
    return [first, last]
  let polled ← run "polled" false []
  let [first, last] := polled | throw (IO.userError "expected two polling attempts")
  let hinted ← run "hinted" false [last, fresh.id, last]
  require (polled.contains a.id && polled.contains b.id && hinted == [last, first])
    "duplicate and unknown hints did not reorder the two original attempts"
  let [before, after] ← run "outage-polled" true []
    | throw (IO.userError "expected two attempts despite sender outage")
  let reordered ← run "outage-hinted" true [after, fresh.id, after]
  require ([before, after].contains a.id && [before, after].contains b.id && reordered == [after, before])
    "the outage did not move the committed receipt to the other occurrence"

def main (args : List String) : IO Unit := do
  let [sqlite] := args | throw (IO.userError "expected the SQLite executable")
  legacyReceipt
  IO.FS.withTempDir fun root => do
    buildDecisions sqlite root.toString
    compareHints sqlite root.toString
    consumerRetry sqlite root.toString
    replacements sqlite root.toString
    provisioning sqlite root.toString
    history sqlite root.toString
    exercise sqlite root.toString
    subscribers sqlite root.toString
    publishers sqlite root.toString false
    publishers sqlite root.toString true
