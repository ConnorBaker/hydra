import HydraAdmission.LiveAdmission
import HydraAdmissionSQLite.GrantProposalJournal
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistrySQLite.RealizationRegistration
import HydraCompletionSQLite.Reserved
import HydraAdmissionLaws.LiveAdmission
import HydraTestSupport.Assertions

open Hydra.Completion
open Hydra.Controller
open Hydra.Scheduler (Snapshot)
open Hydra.TestSupport (expect)

private abbrev Call := Hydra.GrantProposal.Call UInt64 UInt64 String
private abbrev AdmissionObservation := AdmissionLoop.Observation UInt64 UInt64 String

-- The same public snapshot and solver reply can name different grant
-- calls. Resolve only the capture supplied to this invocation.
private def checkBinding : IO Unit := do
  let old : Call := ⟨⟨31, 4⟩, 5, ⟨7, none, "old descriptor"⟩⟩
  let fresh : Call := ⟨old.key, 6, ⟨9, some 2, "new descriptor"⟩⟩
  let capture := fun (call : Call) => Planning.Offers.capture "reused" #[⟨"cpu", 2, 0⟩]
    #[⟨call.key, .realization, #[⟨⟨"choice", "worker", #[1]⟩, call, rfl⟩]⟩]
  let prior ← IO.ofExcept (capture old)
  let current ← IO.ofExcept (capture fresh)
  expect (prior.snapshot == current.snapshot) "private grant fields leaked into snapshot"
  let reply ← IO.ofExcept prior.snapshot.plan
  let replay := fun (_ : Snapshot) => pure (.ok reply : Except String Snapshot.Plan)
  for (offers, call) in [(prior, old), (current, fresh)] do
    let .ok calls ← Planning.candidates offers replay
      | throw (IO.userError "valid selection rejected")
    expect (decide (calls = #[call])) "planner reply crossed local grant bindings"
  let #[choice] := reply.selected | throw (IO.userError "expected one placement")
  for selection in [{ choice with requestId := "31/5" },
      { choice with alternative.machine := "other" }, { choice with alternative.charges := #[2] }] do
    let changed := { reply with selected := #[selection] }
    let .error (.invalidPlan _) ← Planning.candidates current
        (fun _ => pure (.ok changed : Except String Snapshot.Plan))
      | throw (IO.userError "same-sized plan substituted a different offer")

  -- A zero charge does not license a second request with the same ID.
  -- The first schema error wins, even over overload or stale correlation.
  let free : Snapshot.Alternative := ⟨"choice", "worker", #[0]⟩
  let dup : Snapshot := ⟨"s", #[⟨"cpu", 1, 0⟩],
    #[⟨"x", .evaluation, #[free]⟩, ⟨"x", .realization, #[free]⟩]⟩
  for s in [dup, { dup with resources := #[⟨"cpu", 1, 2⟩] }] do
    let .error reason := s.plan | throw (IO.userError "planned a duplicate request")
    expect (reason == "duplicate request identifier \"x\"") "schema error order"
    for id in [s.id, "stale"] do
      let .error msg := s.validate ⟨id, #[⟨"x", .realization, free⟩]⟩
        | throw (IO.userError "validated an ambiguous request")
      expect (reason == msg) "validation masked the first schema error"

-- Drive the same registration, dropped grant reply and recovery against
-- both completion contracts. Admission must leave the winner intact.
private def fixture {Decision Read : Type} [DecidableEq Read] (sqlite : System.FilePath)
    (openPool : System.FilePath → String → UInt64 → IO (ReservedStore UInt64 UInt64 String Decision Read))
    (success : Decision) (terminal : Read) : IO Unit := IO.FS.withTempDir fun directory => do
  let runs ← SQLiteJobsetRunRegistry.openRegistry sqlite (directory / "runs.sqlite")
  let intents ← SQLiteRealizationRegistration.openRegistration sqlite (directory / "intents.sqlite") 64 68
  let journalFile := directory / "proposals.sqlite"
  let authorityFile := directory / "capacity.sqlite"
  let journal ← SQLiteGrantProposalJournal.openJournal sqlite journalFile "one ordered inventory"
  let store ← openPool authorityFile "shared work" 1
  let scope := "demo".toUTF8
  let .accepted run ← runs.ensure scope "trigger".toUTF8 "recheck".toUTF8 "held inputs".toUTF8
    | throw (IO.userError "fixture could not register its evaluator run")
  let .registered realizationKey ← intents.ensure
    ⟨⟨run.attempt, ["ci", "job"], "out"⟩, 0, "attributed derivation".toUTF8⟩
    | throw (IO.userError "fixture could not register the realization")
  let evaluationKey : Key := ⟨run.attempt.invocation, 0⟩
  let evaluation : Call := ⟨evaluationKey, 100, ⟨7, none, "evaluate held inputs"⟩⟩
  let realization : Call := ⟨realizationKey, 200, ⟨8, none, "build ci.job.out"⟩⟩
  let competitor : Call := ⟨⟨90, 0⟩, 901, ⟨9, none, "work in another scope"⟩⟩
  let readCount ← IO.mkRef (0 : Nat)
  let inventory : IO (LiveAdmission.Inventory UInt64 UInt64 String) := do
    readCount.modify (· + 1)
    let evaluations ← LiveAdmission.evaluations runs scope (fun _ run => ⟨run.attempt.invocation, 0⟩)
      (fun _ run => do
        expect (run.binding == "held inputs".toUTF8) "wrong retained evaluator inputs"
        return #[⟨"evaluate", "evaluator", 100, 7, "evaluate held inputs"⟩])
    let realizations ← LiveAdmission.realizations intents (fun intent => do
      expect (intent.origin.name == ["ci", "job"] && intent.evidence == "attributed derivation".toUTF8)
        "wrong retained realization evidence"
      return #[⟨"realize", "builder", 200, 8, "build ci.job.out"⟩])
    return ⟨s!"frame-{← readCount.get}", evaluations ++ realizations⟩
  let authorized : AdmissionLoop.Authorize UInt64 UInt64 String := fun _ action => some <$> action
  let .stopped ← LiveAdmission.run journal store "shared work" 1 inventory
    (fun _ => pure (.ok ⟨"unrelated frame", #[]⟩)) authorized (pure .stop) (fun log => do
      let #[.candidateReadFailed _] := log
        | throw (IO.userError "uncorrelated planner response did not fail the candidate read"))
    | throw (IO.userError "unexpected stop before the first frame")
  expect (decide ((← store.authority evaluationKey) = .unknown ∧
    (← store.authority realizationKey) = .unknown) && (← journal.pending).isEmpty)
    "planning reserved an unknown request"
  -- Start with just the evaluator. The planner's answer races a route change
  -- twice. Replanning must see the newly available builder, then defer it too.
  let reachable ← IO.mkRef (some evaluation.key)
  let routes : IO (Call → Bool) := do
    let key ← reachable.get
    return fun call => some call.key == key
  let plans ← IO.mkRef (#[] : Array (Array Snapshot.Kind))
  let changeRoutes (snapshot : Snapshot) : IO (Except String Snapshot.Plan) := do
    plans.modify (·.push (snapshot.requests.map (·.kind)))
    reachable.set (if (← plans.get).size == 1 then some realization.key else none)
    return snapshot.plan
  let unexpected : AdmissionLoop.Authorize UInt64 UInt64 String := fun _ _ =>
    throw (IO.userError "an unavailable call reached authorization")
  let .stopped ← LiveAdmission.run journal store "shared work" 1 inventory changeRoutes unexpected
      (pure .stop) (fun log => do
        let #[.deferred first .policy, .deferred second .policy] := log
          | throw (IO.userError "a withdrawn route survived until submission")
        expect (decide (first = evaluation ∧ second = realization))
          "a route change deferred the wrong candidate") (routes := routes)
    | throw (IO.userError "route change interrupted admission")
  expect (decide ((← plans.get) = #[#[.evaluation], #[.realization]]))
    "planning did not refresh routes on deferral"
  let failed : IO (Call → Bool) :=
    throw (IO.userError "route observation unavailable")
  for read in [routes, failed] do
    let .stopped ← LiveAdmission.run journal store "shared work" 1 inventory changeRoutes unexpected
        (pure .stop) (fun log => expect log.isEmpty "missing routes caused a submission or failure")
        (routes := read)
      | throw (IO.userError "missing routes interrupted admission")
  expect (decide ((← plans.get) = #[#[.evaluation], #[.realization], #[], #[]] ∧
    (← store.authority evaluationKey) = .unknown ∧ (← store.authority realizationKey) = .unknown) &&
    (← journal.pending).isEmpty) "absent routes exposed offers or reserved work"
  let frames ← IO.mkRef (#[] : Array Snapshot)
  let planner (snapshot : Snapshot) : IO (Except String Snapshot.Plan) := do
    frames.modify (·.push snapshot)
    if (← frames.get).size == 4 then
      store.reserve competitor.key
      let .grant (.recorded (.granted 0)) ← store.grant competitor.key competitor.operation competitor.request
        | throw (IO.userError "fixture could not acquire the last slot after observation")
    return snapshot.plan
  let submitted ← IO.mkRef (#[] : Array Call)
  let losesReply := { store with grant := fun key operation request => do
    submitted.modify (·.push ⟨key, operation, request⟩)
    let result ← store.grant key operation request
    if key == evaluationKey then throw (IO.userError "grant reply lost after comparison")
    return result }
  let .stopped ← LiveAdmission.run journal losesReply "shared work" 1 inventory planner authorized
    (pure .stop) (fun log => do
      let #[.submission call (.submitted attempt none)] := log
        | throw (IO.userError "expected one attempted grant and no receipt")
      let .error _ := attempt.result
        | throw (IO.userError "expected uncertain first grant result")
      expect (decide (call = evaluation)) "changed evaluation call")
    | throw (IO.userError "unexpected stop after the first submitted frame")
  expect (decide ((← journal.pending) = #[evaluation] ∧
    (← store.authority realizationKey) = .unknown) && (← store.held) == #[(evaluationKey, 0)])
    "a lost reply omitted the held evaluation or reserved the omitted realization"
  let .committed ← store.resolve evaluationKey 7 0 success
    | throw (IO.userError "the held evaluator did not record its outcome")

  -- An authority receipt can be observed on every restart while the
  -- caller's journal still fails to settle. A competing fresh operation
  -- for the generation must remain blocked on each of these passes.
  let journalSql (sql : String) : IO Unit := do
    discard <| IO.Process.run { cmd := sqlite.toString, args := #[journalFile.toString, sql] }
  journalSql "CREATE TRIGGER refuse_settlement BEFORE UPDATE OF receipt ON hydra_grant_proposals
    BEGIN SELECT RAISE(ABORT, 'settlement unavailable'); END;"
  let rival := { evaluation with operation := 101 }
  for _ in [:2] do
    let recovering ← SQLiteGrantProposalJournal.openJournal sqlite journalFile "one ordered inventory"
    let authority ← openPool authorityFile "shared work" 1
    let arrivals ← IO.mkRef (#[] : Array Call)
    let racing := { authority with lookupGrantReceipt := fun key operation request => do
      let receipt ← authority.lookupGrantReceipt key operation request
      arrivals.modify (·.push rival)
      return receipt }
    let #[.recovered original (.lookedUp (.ok (some (.recorded (.granted 0)))) (some (.error _))),
        .deferred fresh .pendingCall] ← AdmissionLoop.reconcile recovering racing arrivals.get unexpected
      | throw (IO.userError "observed receipt hid failed settlement or permitted a new submission")
    expect (decide (original = evaluation ∧ fresh = rival ∧ (← recovering.pending) = #[evaluation]))
      "failed settlement lost the original pending operation"
  journalSql "DROP TRIGGER refuse_settlement;"

  let restarted ← SQLiteGrantProposalJournal.openJournal sqlite journalFile "one ordered inventory"
  let reopened ← openPool authorityFile "shared work" 1
  let worker := { reopened with grant := fun key operation request => do
    submitted.modify (·.push ⟨key, operation, request⟩)
    reopened.grant key operation request }
  let cycles ← IO.mkRef (0 : Nat)
  let authorize : AdmissionLoop.Authorize UInt64 UInt64 String := fun _ action => do
    if (← cycles.get) == 1 then return none
    some <$> action
  let expectRefusal (call : Call) (attempt : ReservationGrantTrace.Run call) : IO Unit := do
    expect (decide (call = realization)) "the capacity refusal changed the realization call"
    let .ok .reservationRefused := attempt.result
      | throw (IO.userError "the grant should recheck the slot against the concurrent hold")
    expect (decide ((← restarted.pending) = #[realization])) "the exact refused proposal was lost"
  let observe (log : Array AdmissionObservation) : IO Unit := do
    cycles.modify (· + 1)
    match ← cycles.get with
    | 1 =>
      let #[.recovered call (.lookedUp (.ok (some (.recorded (.granted 0)))) (some (.ok .settled)))] := log
        | throw (IO.userError "a terminal but held evaluator must consume the slot without another grant")
      expect (decide (call = evaluation)) "recovery changed the evaluation grant identity"
    | 2 =>
      let #[.deferred call .policy] := log
        | throw (IO.userError "the realization must run through the current authorization policy")
      expect (decide (call = realization ∧ (← reopened.authority realizationKey) = .unknown) &&
        (← restarted.pending).isEmpty) "policy refusal reserved or prepared work"
    | 3 =>
      let #[.submission call (.submitted attempt none)] := log
        | throw (IO.userError "expected a validated plan to lose the race for the last slot")
      expectRefusal call attempt
    | 4 =>
      let #[.recovered original (.lookedUp (.ok none) none), .deferred retry .policy] := log
        | throw (IO.userError "a pending retry ignored the missing route")
      expect (decide (original = realization ∧ retry = realization ∧ (← restarted.pending) = #[realization]))
        "route loss replaced or discarded a pending operation"
    | 5 =>
      let #[.recovered original (.lookedUp (.ok none) none), .submission call (.submitted attempt none)] := log
        | throw (IO.userError "expected only the original prepared call, with no new offer")
      expect (decide (original = realization)) "the original refused operation changed on recovery"
      expectRefusal call attempt
    | _ =>
      let #[.recovered original (.lookedUp (.ok none) none),
        .submission call (.submitted attempt (some (.ok .settled)))] := log
        | throw (IO.userError "periodic reconciliation failed to admit the original realization")
      expect (decide (call = realization ∧ original = realization))
        "periodic reconciliation changed the realization binding"
      let .ok (.grant (.recorded (.granted 0))) := attempt.result
        | throw (IO.userError "the first realization grant was not accepted")
  let .stopped ← LiveAdmission.run restarted worker "shared work" 1 inventory planner authorize (do
    match ← cycles.get with
    | 1 =>
      expect (← reopened.release evaluationKey 0) "fixture could not release the completed evaluation"
      return .reconcile
    | 2 | 3 | 4 => return .reconcile
    | 5 =>
      expect (← reopened.release competitor.key 0) "fixture could not release the competing slot"
      return .reconcile
    | _ => return .stop) observe (routes := do
      -- The original evaluator is offline even during receipt recovery.
      let cycle ← cycles.get
      return fun call => call.key == realizationKey && cycle != 3)
    | throw (IO.userError "unexpected stop during the reopened controller")
  expect (decide ((← reopened.read evaluationKey) = terminal)) "recovery changed the accepted completion"
  let #[first, held, deferred, raced, offline, blocked, recovered] ← frames.get
    | throw (IO.userError "expected seven observed planning frames")
  expect (decide (first.requests.map (·.kind) = #[.evaluation, .realization] ∧
    held.requests.map (·.kind) = #[.realization] ∧
    offline.requests = #[] ∧ blocked.requests = #[] ∧ recovered.requests = #[] ∧
    (#[first, held, deferred, raced, offline, blocked, recovered].map fun frame => frame.resources.map (·.held)) =
      #[#[0], #[1], #[0], #[0], #[1], #[1], #[1]]))
    "a planning frame omitted charged work or retained a prepared or settled generation"
  expect (decide ((← submitted.get) = #[evaluation, realization, realization, realization] ∧ (← readCount.get) = 11))
    "expected fresh inventory reads and only exact submission retries"

private def policyFallThrough (sqlite : System.FilePath) : IO Unit :=
  IO.FS.withTempDir fun directory => do
    let journal ← SQLiteGrantProposalJournal.openJournal sqlite (directory / "journal.sqlite") "scheduler"
    let store ← ReservedSQLite.openStore sqlite (directory / "capacity.sqlite") "work" 1
    let evaluationKey : Key := ⟨1, 0⟩
    let realizationKey : Key := ⟨2, 0⟩
    let competitorKey : Key := ⟨3, 0⟩
    let inventory := fun (round : Nat) =>
      (⟨s!"round/{round}", #[
        ⟨evaluationKey, .evaluation, #[
          ⟨"offline", "evaluator-c", 12, 5, "evaluate inputs on c"⟩,
          ⟨"first", "evaluator-a", 10, 1, "evaluate inputs on a"⟩,
          ⟨"second", "evaluator-b", 11, 2, "evaluate inputs on b"⟩]⟩,
        ⟨realizationKey, .realization, #[
          ⟨"realize", "builder", 20, 3, "realize selected output"⟩]⟩
      ]⟩ : LiveAdmission.Inventory UInt64 UInt64 String)
    let frames ← IO.mkRef (#[] : Array Snapshot)
    let round ← IO.mkRef (0 : Nat)
    let authorize : AdmissionLoop.Authorize UInt64 UInt64 String := fun call action => do
      if call.key != evaluationKey then return some (← action)
      if (← round.get) == 0 then
        store.reserve competitorKey
        let .grant (.recorded (.granted 0)) ← store.grant competitorKey 30 ⟨4, none, "competing work"⟩
          | throw (IO.userError "fixture could not occupy the last slot")
      return none
    let planner (snapshot : Snapshot) : IO (Except String Snapshot.Plan) := do
      frames.modify (·.push snapshot)
      return snapshot.plan
    let observe (log : Array AdmissionObservation) : IO Unit := do
      if (← round.get) == 0 then
        let #[.deferred first .policy] := log
          | throw (IO.userError "a newly held slot must prevent a second submission")
        expect (first.operation == 10 && (← store.held) == #[(competitorKey, 0)])
          "the first deferral did not leave only the competing hold"
      else
        let #[.deferred first .policy, .deferred second .policy,
          .submission realization (.submitted attempt (some (.ok .settled)))] := log
          | throw (IO.userError "policy deferrals prevented fresh eligible work from using the slot")
        expect (first.operation == 10 && second.operation == 11 && realization.key == realizationKey)
          "a deferral removed another exact alternative or changed a grant"
        let .ok (.grant (.recorded (.granted 0))) := attempt.result
          | throw (IO.userError "the realization did not win admission")
      expect (decide ((← store.authority evaluationKey) = .unknown) && (← journal.pending).isEmpty)
        "the policy-deferred evaluation was prepared or reserved"
      round.modify (· + 1)
    let .stopped ← LiveAdmission.run journal store "work" 1 (inventory <$> round.get) planner authorize
      (do
        if (← round.get) == 1 then
          expect (← store.release competitorKey 0) "fixture could not release the competitor"
          return .reconcile
        return .stop) observe (routes := pure fun call => call.request.claimant != 5)
      | throw (IO.userError "unexpected stop with a policy-deferred offer")
    let observed ← frames.get
    expect (observed.map (·.resources.map (·.held)) == #[#[0], #[1], #[0], #[0], #[0]])
      "a replanning batch did not observe current holds"
    expect (decide (observed.toList.map (·.id)).Nodup)
      "a replanning batch reused a snapshot identity"

-- A stable first-fit order must not let one failing authorization monopolize
-- a free slot. Losing the reply *after* commit has a different capacity cut.
private def authorizationFailure (sqlite : System.FilePath) (committed : Bool) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let openJournal := SQLiteGrantProposalJournal.openJournal sqlite (dir / "calls.sqlite") "retry"
    let openStore := ReservedSQLite.openStore sqlite (dir / "holds.sqlite") "shared" 1
    let first : Call := ⟨⟨31, 0⟩, 1, ⟨7, none, "first"⟩⟩
    let other : Call := ⟨⟨32, 0⟩, 3, ⟨9, none, "other"⟩⟩
    let inventory : LiveAdmission.Inventory UInt64 UInt64 String := ⟨"ordered", #[
      ⟨first.key, .evaluation, #[⟨"a", "one", 1, 7, "first"⟩, ⟨"b", "two", 2, 8, "rival"⟩]⟩,
      ⟨other.key, .realization, #[⟨"c", "three", 3, 9, "other"⟩]⟩]⟩
    let authorized ← IO.mkRef (#[] : Array UInt64)
    let grants ← IO.mkRef (#[] : Array UInt64)
    for round in [:3] do
      let journal ← openJournal
      let store ← openStore
      let traced := { store with grant := fun key op request => do
        grants.modify (·.push op)
        let result ← store.grant key op request
        if committed && key == first.key then throw (IO.userError "grant reply lost")
        return result }
      let authorize : AdmissionLoop.Authorize UInt64 UInt64 String := fun call action => do
        authorized.modify (·.push call.operation)
        if call.key == first.key then
          if committed then discard action
          throw (IO.userError "authorization unavailable")
        return some (← action)
      let plans ← IO.mkRef (#[] : Array Snapshot)
      let planner := fun (snapshot : Snapshot) => do
        plans.modify (·.push snapshot)
        if !committed && round < 2 && (← plans.get).size == 2 then return .error "planner refused"
        return snapshot.plan
      let log ← IO.mkRef (#[] : Array AdmissionObservation)
      let advice ← IO.mkRef (#[] : Array (Option Hydra.Scheduler.PhaseAdvice.Effect))
      let .stopped ← LiveAdmission.run journal traced "shared" 1 (pure inventory) planner authorize
          (pure .stop) log.set (some fun row => advice.modify (·.push row.phaseAdvice))
          (some fun _ _ => pure .unavailable)
        | throw (IO.userError "interrupted authorization fixture")
      let events ← log.get
      let frames ← plans.get
      if committed && round > 0 then
        if round == 1 then
          let #[.recovered original (.lookedUp (.ok (some (.recorded (.granted 0)))) (some (.ok .settled)))] :=
              events | throw (IO.userError "missing recovered commit")
          expect (decide (original = first)) "settled a different proposal"
        else expect events.isEmpty "retried a settled grant"
        expect ((← journal.pending).isEmpty && (← store.held) == #[(first.key, 0)] &&
          (← authorized.get) == #[1] && (← grants.get) == #[1]) "reissued a committed grant"
        continue
      let some (AdmissionLoop.Observation.authorizationFailed failed cause) := events[0]?
        | throw (IO.userError "lost the original authorization error")
      expect (decide (failed = first) && cause.toString == "authorization unavailable")
        "incorrect authorization diagnosis"
      let #[before, after] := frames | throw (IO.userError "authorization failure starved fresh work")
      expect (before.id != after.id && before.requests.size == 2 &&
        after.requests.map (·.kind) == #[.realization] && after.resources.map (·.held) ==
          #[if committed then 1 else 0]) "reused an uncertain generation or stale capacity"
      let second := if committed || round < 2 then none else some Hydra.Scheduler.PhaseAdvice.Effect.unavailable
      expect ((← advice.get) == #[some .unavailable, second]) "lost the unavailable forecast observation"
      if committed then
        expect (events.size == 1 && decide ((← journal.pending) = #[first]) &&
          (← store.held) == #[(first.key, 0)]) "lost the pending call or ignored its hold"
      else if round < 2 then
        let #[_, .candidateReadFailed refusal] := events | throw (IO.userError "lost planner refusal")
        expect (refusal.toString == "planner refused" && (← store.held).isEmpty &&
          (← journal.pending).isEmpty && (← grants.get).isEmpty) "submitted after planner refusal"
      else
        let #[_, .submission selected (.submitted result (some (.ok .settled)))] := events
          | throw (IO.userError "eligible second generation never received its turn")
        let .ok (.grant (.recorded (.granted 0))) := result.result
          | throw (IO.userError "eligible second generation lost the slot")
        expect (decide (selected = other) && (← authorized.get) == #[1, 1, 1, 3] &&
          (← grants.get) == #[3] && (← store.held) == #[(other.key, 0)] && (← journal.pending).isEmpty)
          "wrong operation or duplicate authorization after replanning"

-- A stale planner can repeat a denied proposal before a changed descriptor
-- for that generation. Only a later batch may consider the alternative for authorization.
private def repeatedDenial (sqlite : System.FilePath) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let journal ← SQLiteGrantProposalJournal.openJournal sqlite (dir / "journal") "scheduler"
    let store ← ReservedSQLite.openStore sqlite (dir / "pool") "work" 1
    let first : Call := ⟨⟨1, 0⟩, 5, ⟨7, none, "old"⟩⟩
    let other := { first with request.descriptor := "new" }
    let next := { first with key.generation := 1 }
    let seen ← IO.mkRef (#[] : Array Call)
    let pass : AdmissionLoop.PlanningPass UInt64 UInt64 String := ⟨3, fun batch available => do
      if batch == 0 then return #[first]
      expect (!available first && available other && (available next == (batch == 1))) "wrong exact exclusions"
      return if batch == 1 then #[first, other, next] else #[other]⟩
    let log ← AdmissionLoop.reconcilePass journal store (pure pass) fun call _ => do
      seen.modify (·.push call)
      return none
    let #[.deferred a .policy, .deferred b .earlierCandidate, .deferred c .earlierCandidate,
        .deferred d .policy, .deferred e .policy] := log
      | throw (IO.userError "changed order of denied and competing proposals")
    expect (decide (#[a,b,c,d,e] = #[first,first,other,next,other] ∧ (← seen.get) = #[first,next,other]) &&
      (← journal.pending).isEmpty && (← store.held).isEmpty) "policy changed the journal or lost the alternative"

def main (args : List String) : IO Unit := do
  let [sqlite] := args | throw (IO.userError "expected pinned sqlite executable")
  checkBinding
  repeatedDenial sqlite
  fixture sqlite (ReservedSQLite.openStore sqlite) .succeeded (.terminal .succeeded)
  let receipt := ByteArray.mk #[0, 255, 42]
  fixture sqlite (ReservedSQLite.openEvidenceStore sqlite) (.succeeded receipt) (.terminal (.succeeded receipt))
  policyFallThrough sqlite
  authorizationFailure sqlite false
  authorizationFailure sqlite true
