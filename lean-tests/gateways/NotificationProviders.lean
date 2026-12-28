import HydraNotifications.Notifications.Inbox
import HydraNotificationsPostgres.Postgres
import HydraNotificationsSQLite.SQLite
import HydraWeb.Jobsets.Notifications
import HydraWebGatewayLaws.Jobsets.Notifications
import HydraTestSupport.Assertions

open Hydra.Controller.Notifications
open Hydra.TestSupport (require reject rejectWith)

private abbrev Row := Occurrence String String String
private abbrev Sender := Store String String String Row
private abbrev InboxStore := Store String String String String

private def first : Row := ⟨"a", "left", "λ'|\x00\n"⟩
private def second : Row := ⟨"b", "right", ""⟩
private def fresh : Row := ⟨"c", "left", "next"⟩

-- An invalid second value must fail before either native batch mutates SQL.
private inductive BatchField where
  | exactValue | lossy
  deriving DecidableEq

private instance : Lean.ToJson BatchField := ⟨fun _ => .null⟩
private instance : Lean.FromJson BatchField := ⟨fun _ => .ok .exactValue⟩

private def batches (provider : String) (store : Store String String BatchField BatchField) : IO Unit := do
  let a : Occurrence String String BatchField := ⟨"a", "left", .exactValue⟩
  let b : Occurrence String String BatchField := ⟨"b", "right", .exactValue⟩
  require ((← store.acknowledgeBatch #[(a, .exactValue)]) == #[.unknown]) "unknown batch receipt"
  require (store.recordBatch?.isSome && store.acknowledgeBatch?.isSome) "missing native batch"
  let lossy := fun (e : IO.Error) => e.toString == s!"lossy {provider} notification encoding"
  rejectWith (store.recordBatch #[a, ⟨"b", "right", .lossy⟩]) lossy "lossy record accepted"
  require (← store.pending).isEmpty "committed an invalid batch prefix"
  require ((← store.recordBatch #[b, a, b]) == #[.recorded, .recorded, .replayed]) "batch replay changed"
  rejectWith (store.acknowledgeBatch #[(b, .exactValue), (a, .lossy)]) lossy "lossy receipt accepted"
  require ((← store.pending) == [a, b]) "acknowledged an invalid batch prefix"
  let other : Occurrence String String BatchField := ⟨"a", "other", .exactValue⟩
  require ((← store.acknowledgeBatch #[(other, .exactValue), (b, .exactValue), (b, .exactValue)]) ==
    #[.conflict, .recorded, .replayed]) "batch replies lost input order"
  require ((← store.pending) == [a]) "batch changed the wrong receipt"

-- Exercise each provider as both sender and recipient. No hints survive.
private def seed (sender : Sender) (inbox : InboxStore) : IO Unit := do
  require ((← inbox.acknowledge first "") == .unknown) "acknowledged missing occurrence"
  for row in [second, first] do
    require ((← sender.record row) == .recorded) "expected a new sender occurrence"
  require ((← sender.pending) == [first, second]) "sender inventory changed"
  let deposit := {inbox with record := fun row => do
    let result ← inbox.record row
    require (result == .recorded) "expected initial deposit"
    if row == first then throw (IO.userError "lost deposit reply")
    return result}
  let ack := {sender with acknowledge := fun row receipt => do
    require (row == second && receipt == second) "unexpected acknowledgement"
    require ((← sender.acknowledge row receipt) == .recorded) "missing acknowledgement"
    throw (IO.userError "lost acknowledgement reply")}
  let .ok [(a, .error e₁), (b, .error e₂)] ← reconcile ack (Inbox.receiver deposit) []
    | throw (IO.userError "expected two lost replies")
  require (a == first.id && b == second.id && e₁.toString == "lost deposit reply" &&
    e₂.toString == "lost acknowledgement reply") "unexpected interruption"
  require ((← inbox.pending) == [first, second]) "incomplete admissions"
  require ((← inbox.acknowledge first "receipt") == .recorded) "missing recipient receipt"

private def recover (sender : Sender) (inbox : InboxStore) : IO Unit := do
  require ((← sender.pending) == [first] && (← inbox.pending) == [second]) "wrong retained inventory"
  require ((← sender.lookup first.id) == some ⟨first.binding, none⟩) "changed pending binding"
  let trace := {inbox with record := fun row => do
    let result ← inbox.record row
    require (row == first && result == .replayed) "unexpected second admission"
    return result}
  let .ok [(id, .ok (.acknowledgement .recorded))] ← reconcile sender (Inbox.receiver trace) []
    | throw (IO.userError "expected one exact replay")
  require (id == first.id && (← sender.pending) == []) "incorrect pending retry"
  for row in [first, second] do
    require ((← sender.lookup row.id) == some ⟨row.binding, some row⟩) "changed sender receipt"
  for changed in [⟨first.id, second.binding.destination, first.binding.payload⟩,
      ⟨first.id, first.binding.destination, second.binding.payload⟩] do
    require ((← inbox.record changed) == .conflict) "changed binding replayed"
    require ((← inbox.acknowledge changed "receipt") == .conflict) "changed binding acknowledged"
  require ((← inbox.acknowledge first "different") == .conflict) "accepted another receipt"
  require ((← inbox.acknowledge first "receipt") == .replayed) "first receipt lost"
  require ((← inbox.lookup first.id) == some ⟨first.binding, some "receipt"⟩) "changed admission"
  require ((← sender.record fresh) == .recorded) "replacement cannot publish"
  let .ok [("c", .ok (.acknowledgement .recorded))] ← reconcile sender (Inbox.receiver inbox) []
    | throw (IO.userError "replacement cannot deliver")
  require ((← inbox.pending) == [second, fresh]) "replay reopened completed work"

namespace Gateway

open Hydra.Web.Jobsets.BuildNotifications
open BuildDecisions (Event Subscriber Ledger)
open BuildDecisions.V1 (outboxScope inboxScope)

private def decorate (journal : JournalAccess) (wrap : Ledger → Ledger) : JournalAccess :=
  {journal with resume := fun identity => do
    let openLedger ← journal.resume identity
    return fun scope => wrap (openLedger scope)}

private def decision (history : String) (subscriber : Subscriber) (request : Nat) :
    BuildDecisions.Row :=
  let event : Event := ⟨history, "project", "jobset", 1, 0, request, 0, "build-decision"⟩
  Subscribers.occurrence event subscriber ⟨["job"], "out", "success"⟩

-- The same sender error occurs before one write and after the other.
-- This log models an independent effect with no deduplication of its own.
private def exercise (mode logPath history : String) (sender inbox : JournalAccess) : IO Unit := do
  let subscriber : Subscriber := ⟨"audit", 1⟩
  let a := decision history subscriber 0
  let b := decision history subscriber 1
  let outbox := (← sender.resume sender.pin.identity) (outboxScope history subscriber)
  let target := (← inbox.resume inbox.pin.identity) inboxScope
  let log := logPath ++ ".effects"
  let calls ← IO.mkRef (#[] : Array (Nat × WriteResult))
  let observed := decorate inbox fun ledger => {ledger with record := fun item => do
    let reply ← ledger.record item
    let number := item.id.1.request
    calls.modify (·.push (number, reply))
    if reply == .recorded || reply == .replayed then
      IO.FS.withFile log .append fun handle => handle.putStrLn (toString number)
    return reply}
  let route : Subscription := ⟨subscriber, observed⟩
  if mode == "seed" then
    for item in [a, b] do
      require ((← outbox.record item) == .recorded) "missing publication"
    let forwarded ← IO.mkRef (#[] : Array BuildDecisions.Row)
    let cut := decorate sender fun ledger => {ledger with acknowledge := fun item receipt => do
      require (item == receipt) "submitted a different receipt"
      forwarded.modify (·.push item)
      if item == b then
        require ((← ledger.acknowledge item receipt) == .recorded) "second write did not commit"
      throw (IO.userError "uncertain acknowledgement")}
    let [(x, .error left), (y, .error right)] ← route.sweep cut history
      | throw (IO.userError "expected two indistinguishable write errors")
    require (x == a.id && y == b.id && left.toString == "uncertain acknowledgement" &&
      right.toString == left.toString && (← forwarded.get) == #[a, b]) "wrong sender calls"
    require ((← calls.get) == #[(0, .recorded), (1, .recorded)]) "missing initial admissions"
    require ((← target.acknowledge a a) == .recorded) "downstream acknowledgement failed"
  else
    require ((← outbox.pending) == [a]) "unexpected replacement inventory"
    let [(key, .ok (.acknowledgement .recorded))] ← route.sweep sender history
      | throw (IO.userError "expected one confirmed retry")
    require (key == a.id && (← calls.get) == #[(0, .replayed)]) "retry repeated an admission"
    let receiver ← route.receiver history
    for item in [a, b] do
      require (← BuildDecisions.retained outbox receiver item) "missing retained receipt"
    require ((← target.lookup a.id) == some ⟨a.binding, some a⟩) "changed recipient receipt"
    let [] ← route.sweep sender history | throw (IO.userError "retried a settled occurrence")
    require ((← IO.FS.readFile log) == "0\n1\n0\n") "independent effect did not repeat on replay"

-- The same event addressed to a new subscriber generation has independent
-- obligations. Neither a downstream receipt nor a wake settles the sender.
private def service (mode history : String) (sender inbox : JournalAccess) : IO Unit := do
  let subscriber : Subscriber := ⟨"audit", 2⟩
  let item := decision history subscriber 0
  let outbox := (← sender.resume sender.pin.identity) (outboxScope history subscriber)
  let target := (← inbox.resume inbox.pin.identity) inboxScope
  let route : Subscription := ⟨subscriber, inbox⟩
  if mode == "seed" then
    require ((← outbox.record item) == .recorded) "new generation not published"
    let cut := decorate inbox fun ledger => {ledger with lookup := fun key => do
      require (key == item.id && (← ledger.lookup key) == some ⟨item.binding, none⟩)
        "missing admission before verification"
      throw (IO.userError "lost verification reply")}
    let blocked := decorate sender fun ledger => {ledger with acknowledge := fun _ _ => do
      throw (IO.userError "offered an unverified receipt")}
    let [(key, .error e)] ← {route with inbox := cut}.sweep blocked history
      | throw (IO.userError "expected verification error")
    require (key == item.id && e.toString == "lost verification reply") "wrong verification cut"
    require ((← target.acknowledge item item) == .recorded) "consumer could not finish"
    return
  let checkPending := do
    require ((← outbox.pending) == [item] && (← outbox.lookup item.id) == some ⟨item.binding, none⟩)
      "lost sender obligation"
    require ((← target.lookup item.id) == some ⟨item.binding, some item⟩) "lost consumer receipt"
  checkPending
  -- Reopen both journals each time. Only one side is ready in each pass.
  for ready in [true, false, true, false] do
    let recipient := decorate inbox fun ledger => {ledger with record := fun r => do
      require (r == item) "wrong contact"
      if !ready then throw (IO.userError "no contact")
      let result ← ledger.record r
      require (result == .replayed) "admitted a duplicate"
      return result}
    let journal := if !ready then sender else decorate sender fun ledger =>
      {ledger with acknowledge := fun r evidence => do
        require (r == item && evidence == item) "unexpected sender receipt"
        throw (IO.userError "no write")}
    let [(key, .error e)] ← {route with inbox := recipient}.sweep journal history
      | throw (IO.userError "alternation unexpectedly settled")
    require (key == item.id && e.toString == (if ready then "no write" else "no contact"))
      "wrong alternating failure"
    checkPending
  -- Suspend the first worker after verification. A replacement performs
  -- its own complete pass, then the suspended worker submits its receipt.
  let verified ← IO.mkRef 0
  let watched := decorate inbox fun ledger => {ledger with lookup := fun key => do
    let entry ← ledger.lookup key
    require (key == item.id && entry == some ⟨item.binding, some item⟩)
      "verified a different admission"
    verified.modify (· + 1)
    return entry}
  let workers := {route with inbox := watched}
  let interleaved := decorate sender fun ledger => {ledger with acknowledge := fun r evidence => do
    require (r == item && evidence == item && (← verified.get) == 1)
      "incorrect competing submission"
    let [(key, .ok (.acknowledgement .recorded))] ← workers.sweep sender history
      | throw (IO.userError "replacement did not settle")
    require (key == item.id && (← verified.get) == 2) "replacement skipped verification"
    ledger.acknowledge r evidence}
  let [(key, .ok (.acknowledgement .replayed))] ← workers.sweep interleaved history
    | throw (IO.userError "first worker did not replay the replacement receipt")
  let receiver ← route.receiver history
  require (key == item.id && (← BuildDecisions.retained outbox receiver item) &&
    (← target.lookup item.id) == some ⟨item.binding, some item⟩) "lost settlement"
  let [] ← route.sweep sender history | throw (IO.userError "settled item was retried")

  -- Violate the caller's receipt invariant at exactly the same cut. The
  -- inbox is genuine, but the first sender receipt belongs to another key.
  let other := decision history subscriber 1
  require ((← outbox.record other) == .recorded) "missing second occurrence"
  let invalid := decorate sender fun ledger => {ledger with acknowledge := fun r evidence => do
    require (r == other && evidence == other) "incorrect guarded submission"
    require ((← outbox.acknowledge other item) == .recorded) "missing competing write"
    ledger.acknowledge r evidence}
  let [(wrong, .ok (.acknowledgement .conflict))] ← route.sweep invalid history
    | throw (IO.userError "competing receipt did not conflict")
  require (wrong == other.id && (← receiver.verify other other) &&
    (← target.lookup other.id) == some ⟨other.binding, none⟩ &&
    (← outbox.lookup other.id) == some ⟨other.binding, some item⟩ &&
    !(← BuildDecisions.retained outbox receiver other)) "invalid receipt became settlement"
  let [] ← route.sweep sender history | throw (IO.userError "invalid first receipt was retried")
  let .ok [] ← reconcile outbox receiver [other.id, item.id, other.id]
    | throw (IO.userError "stale hints reconstructed a suppressed obligation")

-- Identical row errors can hide different inbox histories. Reopen both
-- journals before asking which submission needs a first admission.
private def admission (mode history : String) (sender inbox : JournalAccess) : IO Unit := do
  let subscriber : Subscriber := ⟨"audit", 3⟩
  let admitted := decision history subscriber 0
  let absent := decision history subscriber 1
  -- The recipient owns this evidence. It differs from the sender receipt.
  let processed := {admitted with binding := {admitted.binding with
    payload := {admitted.binding.payload with decision := "processed"}}}
  let settled := decision history subscriber 2
  let returned := decision history subscriber 3
  let peer := decision history subscriber 4
  let rows := [admitted, absent, returned, peer]
  let outbox := (← sender.resume sender.pin.identity) (outboxScope history subscriber)
  let target := (← inbox.resume inbox.pin.identity) inboxScope
  let route : Subscription := ⟨subscriber, inbox⟩
  let calls ← IO.mkRef (#[] : Array BuildDecisions.Row)
  let recipient := decorate inbox fun ledger => {ledger with
    lookup := fun key => do
      let entry ← ledger.lookup key
      if mode == "seed" && key == returned.id then
        require (entry == some ⟨returned.binding, none⟩ && (← target.lookup key) == entry &&
          (← outbox.lookup key) == entry) "missing returned deposit or pending sender"
        throw (IO.userError "uncertain inbox admission")
      return entry
    record := fun row => do
      calls.modify (·.push row)
      if mode == "seed" then
        if row == admitted || row == returned then
          let reply ← ledger.record row
          require (reply == .recorded) "expected the first inbox admission"
          if row == returned then return reply
        let pending : Option (Entry _ _ BuildDecisions.Row) := some ⟨row.binding, none⟩
        require ((← target.lookup row.id) == (if row == admitted then pending else none) &&
          (← outbox.lookup row.id) == pending) "wrong first deposit cut"
        throw (IO.userError "uncertain inbox admission")
      let result ← ledger.record row
      require (result == (if row == absent then .recorded else .replayed)) "wrong admission on retry"
      return result}
  let watched := {route with inbox := recipient}
  let receiver ← watched.receiver history
  let crossed := {admitted with binding := {admitted.binding with destination := ⟨"audit", 2⟩}}
  require ((← receiver.deliver crossed).isNone && (← calls.get).isEmpty)
    "a crossed destination reached the inbox"
  if mode == "seed" then
    require ((← outbox.record settled) == .recorded) "missing control occurrence"
    let [(key, .ok (.acknowledgement .recorded))] ← route.sweep sender history
      | throw (IO.userError "control occurrence was not settled")
    require (key == settled.id) "settled another occurrence"
    for row in rows do
      require ((← outbox.record row) == .recorded) "missing publication"
    let errors ← watched.sweep sender history
    require (errors.map Prod.fst == rows.map (·.id)) "wrong interrupted rows"
    for (_, reply) in errors do
      let .error cause := reply | throw (IO.userError "expected an uncertain admission")
      require (cause.toString == "uncertain inbox admission") "wrong admission error"
    -- A later matching admission can come from someone else.
    require ((← target.lookup peer.id).isNone && (← target.record peer) == .recorded)
      "peer did not fill an empty slot"
    require ((← target.acknowledge admitted processed) == .recorded) "missing consumer receipt"
  if mode == "recover" then
    let crossed := {watched with inbox := {recipient with resume := sender.resume}}
    reject (discard <| crossed.sweep sender history)
  require ((← outbox.pending) == rows && (← target.lookup absent.id).isNone &&
    (← target.lookup admitted.id) == some ⟨admitted.binding, some processed⟩ &&
    (← target.lookup returned.id) == some ⟨returned.binding, none⟩ &&
    (← target.lookup peer.id) == some ⟨peer.binding, none⟩)
    "uncertain admissions changed the sender or lost the original inbox receipt"
  if mode == "recover" then
    let replies ← watched.sweep sender history
    require (replies.map Prod.fst == rows.map (·.id) && (← outbox.pending).isEmpty)
      "wrong recovered occurrences"
    for (_, reply) in replies do
      let .ok (.acknowledgement .recorded) := reply
        | throw (IO.userError "expected a fresh sender receipt")
    for row in rows do
      require (← BuildDecisions.retained outbox receiver row) "lost exact admission or sender receipt"
    require ((← target.lookup admitted.id) == some ⟨admitted.binding, some processed⟩)
      "replay reset a consumer receipt"
  require ((← calls.get) == rows.toArray && (← BuildDecisions.retained outbox receiver settled))
    "settled occurrence was lost or attempted again"

-- Stop the outer worker between its inventory and a middle lookup.
-- A competing pass settles one row. A foreign receipt on another row
-- gives the same early answer, even though only the first is retained.
private def recheck (mode history : String) (sender inbox : JournalAccess) : IO Unit := do
  let sub : Subscriber := ⟨"audit", 4⟩
  let route : Subscription := ⟨sub, inbox⟩
  let early := decision history sub 0
  let won := decision history sub 1
  let wrong := decision history sub 2
  let last := decision history sub 3
  let rows := [early, won, wrong, last]
  let outbox := (← sender.resume sender.pin.identity) (outboxScope history sub)
  if mode == "seed" then
    for row in rows do
      require ((← outbox.record row) == .recorded) "missing race publication"
    return
  let target := (← inbox.resume inbox.pin.identity) inboxScope
  require ((← outbox.pending) == rows) "wrong race inventory"
  let peer := decorate sender fun ledger => {ledger with lookup := fun key => do
    if key != won.id then throw (IO.userError "deferred by peer")
    ledger.lookup key}
  let reads ← IO.mkRef #[]
  let deposits ← IO.mkRef #[]
  let checks ← IO.mkRef #[]
  let writes ← IO.mkRef #[]
  let watched := decorate inbox fun ledger => {ledger with
    record := fun row => do
      deposits.modify (·.push row)
      ledger.record row
    lookup := fun key => do
      checks.modify (·.push key)
      ledger.lookup key}
  let outer := decorate sender fun ledger => {ledger with
    lookup := fun key => do
      reads.modify (·.push key)
      if key == early.id then throw (IO.userError "early lookup failed")
      if key == won.id then
        let [(a, .error e), (b, .ok (.acknowledgement .recorded)), (c, .error g), (d, .error h)] ←
          route.sweep peer history | throw (IO.userError "peer did not win the race")
        require ([a, b, c, d] == rows.map (·.id) &&
          [e, g, h].all (·.toString == "deferred by peer")) "unexpected peer inventory or error"
        require ((← target.acknowledge won won) == .recorded) "wrong peer admission"
      if key == wrong.id then
        require ((← target.record wrong) == .recorded) "missing comparison admission"
        require ((← outbox.acknowledge wrong won) == .recorded) "missing foreign receipt"
      ledger.lookup key
    acknowledge := fun row receipt => do
      writes.modify (·.push (row, receipt))
      ledger.acknowledge row receipt}
  let [(a, .error cause), (b, .ok .alreadyAcknowledged), (c, .ok .alreadyAcknowledged),
      (d, .ok (.acknowledgement .recorded))] ← {route with inbox := watched}.sweep outer history
    | throw (IO.userError "unexpected lookup race results")
  require ([a, b, c, d] == rows.map (·.id) && cause.toString == "early lookup failed" &&
    (← reads.get).toList == [a, b, c, d]) "lost a row during the race"
  require ((← deposits.get) == #[last] && (← checks.get) == #[last.id] &&
    (← writes.get) == #[(last, last)]) "recheck crossed the lookup boundary"
  let receiver ← route.receiver history
  require ((← outbox.pending) == [early] && (← outbox.lookup won.id) == some ⟨won.binding, some won⟩ &&
    (← outbox.lookup wrong.id) == some ⟨wrong.binding, some won⟩ &&
    (← target.lookup won.id) == some ⟨won.binding, some won⟩ &&
    (← target.lookup wrong.id) == some ⟨wrong.binding, none⟩ &&
    (← target.lookup last.id) == some ⟨last.binding, none⟩ &&
    (← receiver.verify wrong wrong) && (← BuildDecisions.retained outbox receiver won) &&
    !(← BuildDecisions.retained outbox receiver wrong) &&
    (← BuildDecisions.retained outbox receiver last)) "confused early answers with settlement"

-- A different payload already owns one inbox slot. A genuine lost
-- admission reply on a later row is recoverable under the same pins.
private def occupied (mode history : String) (sender inbox : JournalAccess) : IO Unit := do
  let sub : Subscriber := ⟨"audit", 5⟩
  let blocked := decision history sub 0
  let prior := {blocked with binding := {blocked.binding with
    payload := {blocked.binding.payload with decision := "failure"}}}
  let retry := decision history sub 1
  let next : Subscriber := ⟨sub.name, sub.generation + 1⟩
  let independent := decision history next 0
  let opened ← sender.resume sender.pin.identity
  let outbox := opened (outboxScope history sub)
  let other := opened (outboxScope history next)
  let target := (← inbox.resume inbox.pin.identity) inboxScope
  let seed := mode == "seed"
  if seed then
    for row in [blocked, retry] do
      require ((← outbox.record row) == .recorded) "missing publication before collision"
    require ((← other.record independent) == .recorded) "missing independent generation"
    require ((← target.record prior) == .recorded) "missing competing inbox binding"
  require ((← outbox.pending) == [blocked, retry] && (← other.pending) == [independent] &&
    (← target.lookup prior.id) == some ⟨prior.binding, if seed then none else some blocked⟩ &&
    (← target.lookup retry.id) == (if seed then none else some ⟨retry.binding, some retry⟩))
    "wrong retained history before collision sweep"
  let reads ← IO.mkRef #[]
  let deposits ← IO.mkRef #[]
  let checks ← IO.mkRef #[]
  let writes ← IO.mkRef #[]
  let recipient := decorate inbox fun ledger => {ledger with
    record := fun row => do
      let status ← ledger.record row
      deposits.modify (·.push (row, status))
      if seed && row == retry then throw (IO.userError "lost sibling admission")
      return status
    lookup := fun key => do
      checks.modify (·.push key)
      ledger.lookup key}
  let publisher := decorate sender fun ledger => {ledger with
    lookup := fun key => do
      reads.modify (·.push key)
      ledger.lookup key
    acknowledge := fun row receipt => do
      writes.modify (·.push (row, receipt))
      ledger.acknowledge row receipt}
  let route : Subscription := ⟨sub, recipient⟩
  let [(x, .ok .noReceipt), (y, result)] ← route.sweep publisher history
    | throw (IO.userError "conflicting admission changed the sweep")
  require (x == blocked.id && y == retry.id && (← reads.get) == #[x, y] &&
    (← deposits.get) == #[(blocked, .conflict), (retry, if seed then .recorded else .replayed)] &&
    (← checks.get) == (if seed then #[] else #[retry.id]) &&
    (← writes.get) == (if seed then #[] else #[(retry, retry)])) "wrong collision callbacks"
  if seed then
    let .error cause := result | throw (IO.userError "expected lost admission")
    require (cause.toString == "lost sibling admission" && (← outbox.pending) == [blocked, retry])
      "unexpected sibling error"
    -- Even downstream evidence equal to the desired row cannot
    -- replace the binding of the admitted failure.
    require ((← target.acknowledge prior blocked) == .recorded &&
      (← target.acknowledge retry retry) == .recorded) "consumer receipt not recorded"
  else
    let .ok (.acknowledgement .recorded) := result
      | throw (IO.userError "sibling did not recover")
    let [(key, .ok (.acknowledgement .recorded))] ← (Subscription.mk next inbox).sweep sender history
      | throw (IO.userError "collision escaped the subscriber generation")
    require (key == independent.id && (← other.pending).isEmpty &&
      (← target.lookup independent.id) == some ⟨independent.binding, none⟩)
      "wrong independent admission"
    let receiver ← (Subscription.mk sub inbox).receiver history
    require ((← outbox.pending) == [blocked] && (← BuildDecisions.retained outbox receiver retry) &&
      !(← receiver.verify blocked blocked)) "collision displaced a recoverable admission"
  require ((← outbox.lookup blocked.id) == some ⟨blocked.binding, none⟩ &&
    (← target.lookup prior.id) == some ⟨prior.binding, some blocked⟩ &&
    (← target.lookup retry.id) == some ⟨retry.binding, some retry⟩) "lost original receipt"

-- A keeps a verified submission across downstream processing and B's
-- entire sweep. B loses the reply to its first write for the middle row.
private def delayed (mode history : String) (sender inbox : JournalAccess)
    (alternate : IO JournalAccess) : IO Unit := do
  let sub : Subscriber := ⟨"audit", 7⟩
  let peer : Subscriber := ⟨sub.name, sub.generation + 1⟩
  let early := decision history sub 0
  let middle := decision history sub 1
  let last := decision history sub 2
  let rows := [early, middle, last]
  let independent := decision history peer 1
  let processed := {middle with binding := {middle.binding with
    payload := {middle.binding.payload with decision := "processed"}}}
  let opened ← sender.resume sender.pin.identity
  let outbox := opened (outboxScope history sub)
  let other := opened (outboxScope history peer)
  if mode == "seed" then
    for row in rows.reverse do
      require ((← outbox.record row) == .recorded) "missing delayed publication"
    require ((← other.record independent) == .recorded) "missing parallel publication"
    return
  let target := (← inbox.resume inbox.pin.identity) inboxScope
  let route : Subscription := ⟨sub, inbox⟩
  let reads ← IO.mkRef #[]
  let deposits ← IO.mkRef #[]
  let checks ← IO.mkRef #[]
  let writes ← IO.mkRef #[]
  let watched := decorate inbox fun ledger => {ledger with
    record := fun row => do
      let reply ← ledger.record row
      deposits.modify (·.push (row, reply))
      return reply
    lookup := fun key => do
      let entry ← ledger.lookup key
      checks.modify (·.push (key, entry))
      return entry}
  let workers := {route with inbox := watched}
  let replacement := decorate sender fun ledger => {ledger with acknowledge := fun row receipt => do
    let reply ← ledger.acknowledge row receipt
    writes.modify (·.push (row, receipt, reply))
    if row == middle then throw (IO.userError "lost replacement reply")
    return reply}
  let first := decorate sender fun ledger => {ledger with
    lookup := fun key => do
      reads.modify (·.push key)
      if key == early.id then throw (IO.userError "early read failed")
      ledger.lookup key
    acknowledge := fun row receipt => do
      require (row == middle && receipt == middle && (← outbox.pending) == rows &&
        (← deposits.get) == #[(middle, .recorded)] &&
        (← checks.get) == #[(middle.id, some ⟨middle.binding, none⟩)])
        "first submission did not follow verified admission"
      require ((← target.acknowledge middle processed) == .recorded) "processing failed"
      let [(a, .ok (.acknowledgement .recorded)), (b, .error lost),
          (c, .ok (.acknowledgement .recorded))] ← workers.sweep replacement history
        | throw (IO.userError "unexpected replacement sweep")
      require ([a, b, c] == rows.map (·.id) && lost.toString == "lost replacement reply" &&
        (← writes.get).toList == rows.map (fun r => (r, r, .recorded)) &&
        (← outbox.pending).isEmpty && (← outbox.lookup middle.id) == some ⟨middle.binding, some middle⟩)
        "replacement did not commit before losing its reply"

      -- Even with an empty outbox, a misdirected inbox must fail the
      -- whole sweep. Keep the pin and change only the underlying history.
      let fallback ← alternate
      discard <| fallback.resume fallback.pin.identity
      let misplaced := {inbox with resume := fun pin => do
        require (pin == inbox.pin.identity) "reopened with a different pin"
        let .error _ ← (fallback.resume pin).toBaseIO
          | throw (IO.userError "accepted a different inbox")
        throw (IO.userError "inbox reopen failed")}
      let .error outage ← ({route with inbox := misplaced}.sweep sender history).toBaseIO
        | throw (IO.userError "inbox outage hidden by empty inventory")
      require (outage.toString == "inbox reopen failed") "wrong journal failed"
      let [] ← route.sweep sender history | throw (IO.userError "reopened a settled obligation")
      ledger.acknowledge row receipt}
  let results ← workers.sweep first history
  -- Preserve diagnostics from checks inside the suspended callback.
  if let [_, (_, .error cause), _] := results then throw cause
  let [(a, .error failed), (b, .ok (.acknowledgement .replayed)), (c, .ok .alreadyAcknowledged)] :=
    results | throw (IO.userError "delayed submission did not replay")
  require ([a, b, c] == rows.map (·.id) && (← reads.get) == #[a, b, c] &&
    failed.toString == "early read failed" &&
    (← deposits.get) == #[(middle, .recorded), (early, .recorded), (middle, .replayed), (last, .recorded)] &&
    (← checks.get) == #[(b, some ⟨middle.binding, none⟩), (a, some ⟨early.binding, none⟩),
      (b, some ⟨middle.binding, some processed⟩), (c, some ⟨last.binding, none⟩)])
    "wrong visit order or verification after processing"
  let receiver ← route.receiver history
  for row in rows do
    require (← BuildDecisions.retained outbox receiver row) "missing retained sender receipt"
  require ((← target.lookup b) == some ⟨middle.binding, some processed⟩ &&
    (← target.acknowledge middle middle) == .conflict &&
    (← target.acknowledge middle processed) == .replayed &&
    (← other.pending) == [independent] && (← target.lookup independent.id).isNone)
    "delayed replay changed downstream processing or crossed subscribers"

-- A wins admission and stays inside its Record callback while B verifies
-- that admission and wins the sender acknowledgement. Both calls return.
private def overlap (mode history : String) (sender inbox : JournalAccess) : IO Unit := do
  let sub : Subscriber := ⟨"audit", 9⟩
  let row := decision history sub 0
  let outbox := (← sender.resume sender.pin.identity) (outboxScope history sub)
  if mode == "seed" then
    require ((← outbox.record row) == .recorded) "missing concurrent publication"
    return
  let admitted ← IO.Promise.new (α := Bool)
  let release ← IO.Promise.new (α := Unit)
  let run := fun (first : Bool) => do
    let seen ← IO.mkRef #[]
    let watched := decorate inbox fun ledger => {ledger with record := fun r => do
      let answer ← ledger.record r
      seen.modify (·.push (r, answer))
      if first then
        admitted.resolve true
        IO.wait release.result!
      return answer}
    let route : Subscription := ⟨sub, watched⟩
    let [(key, .ok (.acknowledgement reply))] ← route.sweep sender history
      | throw (IO.userError "missing concurrent acknowledgement")
    let (deposit, ack) : WriteResult × WriteResult :=
      if first then (.recorded, .replayed) else (.replayed, .recorded)
    require (key == row.id && (← seen.get) == #[(row, deposit)] && reply == ack)
      "reassigned a journal reply between workers"
  let task ← IO.asTask (prio := .dedicated) do
    try run true
    finally admitted.resolve false
  let peer ← (do
    try
      require (← IO.wait admitted.result!) "first sweep stopped before admission"
      run false
    finally release.resolve () : IO Unit).toBaseIO
  let first ← IO.wait task
  IO.ofExcept peer
  IO.ofExcept first
  let receiver ← Subscription.receiver ⟨sub, inbox⟩ history
  require ((← outbox.pending).isEmpty && (← BuildDecisions.retained outbox receiver row))
    "concurrent sweeps lost settlement"

private def journal (mode dir psql sqlite name : String) (remote : Bool) : IO JournalAccess := do
  let file := dir ++ "/" ++ name ++ ".identity"
  let database := dir ++ "/" ++ name ++ ".sqlite"
  let service : Hydra.Sql.Postgres.Service := ⟨psql, dir ++ "/service.conf", name⟩
  if mode == "seed" then
    let identity ← if remote then do pure (← Postgres.provision service).identity
      else do pure (← SQLite.provision sqlite database).identity
    IO.FS.writeFile file identity
  let identity ← IO.FS.readFile file
  if remote then
    return ⟨.remote "postgres" identity, fun pin => do
      let resumed ← Postgres.resume service pin
      return fun scope => resumed.publisher scope⟩
  return ⟨.sqlite database identity, fun pin => do
    let resumed ← SQLite.resume sqlite database pin
    return fun scope => resumed.publisher scope⟩

-- Withhold the real SQLite command response until another worker has
-- settled the row. Its deposit status and the earlier read distinguish
-- an unsent admission from a successful commit with a hidden response.
private def interrupted (mode history gate : String) (sender inbox blocked : JournalAccess)
    (committed : Bool) : IO Unit := do
  let sub : Subscriber := ⟨"audit", if committed then 11 else 10⟩
  let row := decision history sub 0
  let processed := {row with binding := {row.binding with
    payload := {row.binding.payload with decision := "processed"}}}
  let outbox := (← sender.resume sender.pin.identity) (outboxScope history sub)
  let target := (← inbox.resume inbox.pin.identity) inboxScope
  let calls ← IO.mkRef #[]
  let watched := decorate inbox fun ledger => {ledger with record := fun item => do
    let answer ← ledger.record item
    calls.modify (·.push (item, answer))
    return answer}
  let route : Subscription := ⟨sub, watched⟩
  if mode == "seed" then
    require ((← outbox.record row) == .recorded && (← target.lookup row.id).isNone)
      "expected one fresh obligation"
    let ready : System.FilePath := gate ++ ".ready"
    let resume := gate ++ ".resume"
    let commit := gate ++ ".commit"
    if committed then IO.FS.writeFile commit ""
    let witness := (← blocked.resume blocked.pin.identity) inboxScope
    let first : Subscription := ⟨sub, blocked⟩
    let task ← IO.asTask (prio := .dedicated) (first.sweep sender history)
    let peer ← (do
      try
        for _ in [:500] do
          if ← ready.pathExists then break
          IO.sleep 20
        require (← ready.pathExists) "SQLite worker did not reach the admission cut"
        let expected : Option (Entry _ _ BuildDecisions.Row) := if committed then some ⟨row.binding, none⟩ else none
        require ((← witness.lookup row.id) == expected && (← target.lookup row.id) == expected &&
          (← target.pending).contains row == committed && (← outbox.pending) == [row])
          "wrong first effect or sender already settled"
        let [(key, .ok (.acknowledgement .recorded))] ← route.sweep sender history
          | throw (IO.userError "peer did not settle the pending sender")
        let reply : WriteResult := if committed then .replayed else .recorded
        require (key == row.id && (← calls.get) == #[(row, reply)] && (← outbox.pending).isEmpty)
          "peer changed the admission order"
        require (!(← IO.hasFinished task)) "first sweep returned before peer settlement"
      finally IO.FS.writeFile resume "" : IO Unit).toBaseIO
    let result ← IO.wait task
    IO.ofExcept peer
    let [(key, .error cause)] ← IO.ofExcept result
      | throw (IO.userError "missing interrupted inbox reply")
    require (key == row.id && cause.toString.contains "exited with status 75")
      s!"unexpected interrupted inbox result {cause}"
    IO.FS.removeFile ready
    IO.FS.removeFile resume
    if committed then IO.FS.removeFile commit
    require ((← target.acknowledge row processed) == .recorded) "consumer could not retain its own receipt"
  let receiver ← route.receiver history
  if mode == "recover" then
    let [] ← route.sweep sender history | throw (IO.userError "settled row reached the retry sweep")
    require ((← calls.get).isEmpty && (← receiver.deliver row) == some row &&
      (← calls.get) == #[(row, .replayed)]) "direct replay lost the original admission"
    require ((← receiver.deliver processed).isNone &&
      (← calls.get) == #[(row, .replayed), (processed, .conflict)])
      "the consumer receipt was accepted as a replacement payload"
  require ((← outbox.pending).isEmpty && (← outbox.lookup row.id) == some ⟨row.binding, some row⟩ &&
    !(← target.pending).contains row && (← target.lookup row.id) == some ⟨row.binding, some processed⟩ &&
    (← BuildDecisions.retained outbox receiver row)) "interruption lost or exchanged receipts"

def run (mode dir psql sqlite interrupt : String) : IO Unit := do
  let mut previous : Array (JournalAccess × JournalAccess) := #[]
  for (name, pgSender, pgInbox) in [("ss", false, false), ("sp", false, true),
      ("ps", true, false), ("pp", true, true)] do
    let sender ← journal mode dir psql sqlite (name ++ "_sender") pgSender
    let inbox ← journal mode dir psql sqlite (name ++ "_inbox") pgInbox
    IO.println s!"Checking notification journals {name} ({mode})"
    exercise mode (dir ++ "/" ++ name) "publisher" sender inbox
    service mode "publisher" sender inbox
    admission mode "publisher" sender inbox
    recheck mode "publisher" sender inbox
    occupied mode "publisher" sender inbox
    overlap mode "publisher" sender inbox
    unless pgInbox do
      let blocked ← journal "recover" dir psql interrupt (name ++ "_inbox") false
      for committed in [false, true] do
        interrupted mode "publisher" (dir ++ "/interrupted") sender inbox blocked committed
    delayed mode "publisher" sender inbox
      (journal "recover" dir psql sqlite (if pgInbox then "ps_sender" else "ss_sender") pgInbox)
    -- Equal decision observations do not make the histories interchangeable
    -- under an existing pin. Redirect just one endpoint after each run.
    for (original, recipient) in previous do
      let route : Subscription := ⟨⟨"audit", 2⟩, recipient⟩
      let swapped := {route with inbox := {recipient with resume := inbox.resume}}
      reject (discard <| route.sweep {original with resume := sender.resume} "publisher")
      reject (discard <| swapped.sweep original "publisher")
      let expected := if mode == "seed" then [decision "publisher" route.subscriber 0] else []
      let ledger := (← original.resume original.pin.identity) (outboxScope "publisher" route.subscriber)
      require ((← ledger.pending) == expected) "redirect changed the original sender"
    previous := previous.push (sender, inbox)

end Gateway

def main (args : List String) : IO Unit := do
  let [mode, psql, sqlite, dir, interrupt] := args
    | throw (IO.userError "expected mode psql sqlite directory interrupted-sqlite")
  let service : Hydra.Sql.Postgres.Service := ⟨psql, dir ++ "/service.conf", "notifications"⟩
  let database := dir ++ "/notifications.sqlite"
  let pgFile := dir ++ "/postgres.identity"
  let localFile := dir ++ "/sqlite.identity"
  let outbox := "journal"
  let inbox := "journal\x00'λ"
  match mode with
  | "seed" =>
    let pg ← Postgres.provision service
    let localDB ← SQLite.provision sqlite database
    batches "PostgreSQL" (pg.store "batch")
    batches "SQLite" (localDB.store "batch")
    IO.FS.writeFile pgFile pg.identity
    IO.FS.writeFile localFile localDB.identity
    Gateway.run mode dir psql sqlite interrupt
    seed (pg.publisher outbox) (localDB.store inbox)
    seed (localDB.publisher outbox) (pg.store inbox)
  | "recover" =>
    let identity ← IO.FS.readFile pgFile
    let pg ← Postgres.resume service identity
    let localDB ← SQLite.resume sqlite database (← IO.FS.readFile localFile)
    Gateway.run mode dir psql sqlite interrupt
    let recipient : InboxStore := pg.store inbox
    recover (pg.publisher outbox) (localDB.store inbox)
    recover (localDB.publisher outbox) recipient
    reject (discard <| Postgres.resume service localDB.identity)
    discard <| service.transaction "UPDATE hydra_notifications.lineage SET identity =
      uuid_send(gen_random_uuid()) || uuid_send(gen_random_uuid())" false
    reject (discard <| recipient.pending)
    reject (discard <| recipient.record first)
    reject (discard <| Postgres.resume service identity)
  | _ => throw (IO.userError "expected seed or recover")
