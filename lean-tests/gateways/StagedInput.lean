import HydraQueueSQLite.DurableQueue
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistrySQLite.RealizationRegistration
import HydraCompletionSQLite.ResourceReserved
import HydraAdmission.EvaluationEnrollment
import HydraWeb.Jobsets.Remote
import HydraEvaluationNixCache.InputStaging
import HydraEvaluationLinux.ManagedIets.Detached
import HydraEvaluationSQLite.JournalAuthority
import HydraEvaluationSQLite.Journal
import HydraEvaluationApi.InputQuote
import Std.Time
import HydraEvaluationNixCacheLaws.InputStaging
import HydraWebGatewayLaws.Jobsets.Remote

/-! Staging failures at a protected evaluator. Test missing tools without
a daemon and, on Linux, two private daemons with an incomplete supplier.
No provider executable or system manager runs. -/

open Lean Hydra.Evaluator Hydra.Web.Jobsets
open Hydra.Controller.RemoteEvaluationWork (Descriptor)
open Hydra.Evaluator.InputStaging (Artifact Route)

private def source := "/nix/store/00000000000000000000000000000000-jobs.nix"
private def artifact : Artifact := ⟨"sha256-AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=", 128⟩
private def other : Artifact := ⟨"sha256-BAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=", 128⟩
private def token : ByteArray := ⟨Array.replicate 32 7⟩

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def checkIdentity : IO Unit := do
  for a in [artifact, other] do IO.ofExcept (a.validate source)
  let storePrefix := "/nix/store/00000000000000000000000000000000-"
  let longest := String.ofList (List.replicate 211 'a')
  for name in ["jobs?.nix", "...-ok", longest] do
    IO.ofExcept (artifact.validate (storePrefix ++ name))
  for name in ["", ".", "..", ".-jobs", "..-jobs", longest ++ "a"] do
    check (!(artifact.validate (storePrefix ++ name)).isOk) "accepted an invalid store name"
  for path in ["./jobs.nix", source ++ "/default.nix", source ++ "#jobs", source ++ "^out"] do
    check (!(artifact.validate path).isOk) "accepted a source other than one store root"
  let badPadding := (artifact.narHash.dropEnd 2).toString ++ "B="
  for invalid in [{ artifact with narSize := 0 }, { artifact with narHash := "sha256-bad" },
      { artifact with narHash := badPadding }] do
    check (!(invalid.validate source).isOk) "accepted an invalid NAR identity"

-- Derive the gateway descriptor from its wire configuration, independently
-- construct the expected worker descriptor, and compare the exact bindings.
private def profiles (managed : Bool) (alternate : Option String) (source : String) (artifact : Artifact) :
    IO (Profiles.Profile × Profiles.Profile) := do
  let remote : RemoteProfile ← IO.ofExcept <| fromJson? (Json.mkObj [
    ("project", toJson "ci"), ("jobset", toJson "main"), ("profile", toJson "jobs"),
    ("managedExecution", toJson managed), ("nixEvalJobs", toJson alternate),
    ("inputArtifact", toJson artifact)])
  let actual ← IetsDurableEvaluator.bindingDescriptor (remote.managedExecution.getD false)
    remote.nixEvalJobs remote.inputArtifact
  let legacy ← match alternate with
    | some exe => some <$> IO.ofExcept (Profiles.nixEvalJobsDescriptor exe managed)
    | none => pure (if managed then some ManagedIets.profileDescriptor else none)
  let expected := (legacy.getD (Json.mkObj [])).setObjVal! "inputArtifact" (toJson artifact)
  check (actual == some expected && (← IetsDurableEvaluator.bindingDescriptor managed alternate) == legacy)
    "gateway omitted the artifact or changed an unstaged descriptor"
  let profile : Profiles.Profile := { key := remote.profile, source, bindingDescriptor := actual }
  let worker : Profiles.Profile ← IO.ofExcept (fromJson? (toJson profile))
  check (decide ((← IO.ofExcept worker.inputArtifact?) = some artifact))
    "worker did not recover the exact input artifact"
  for invalid in [expected.setObjVal! "inputArtifact" .null,
      expected.setObjVal! "cache" (toJson "https://elsewhere.invalid")] do
    let altered := { worker with bindingDescriptor := some invalid }
    check (!(altered.launchBinding "/worker/iets").isOk) "accepted a malformed staging descriptor"
  return (worker, { profile with bindingDescriptor := legacy })

-- Exercise the detached capture entry point directly. The manager would
-- normally supply this handoff. The input must be checked after fresh begin.
private def detached (authority : ManagedIets.Detached.Authority) (id : JournalAuthority.Id)
    (request : Profiles.Request) (profile : Profiles.Profile) (executable : String) (route : Option Route) :
    IO Profiles.CaptureResult := do
  let nonce ← ManagedIets.freshNonce
  let file := authority.execution.directory / s!"{nonce}.capture.json"
  let wire := Json.mkObj [("authority", toJson authority), ("invocation", toJson request.attempt.invocation),
    ("number", toJson request.attempt.number), ("profile", toJson profile),
    ("producerExecutable", toJson executable), ("operation", toJson (token.data.map UInt8.toNat)),
    ("nonce", toJson nonce), ("journalAuthority", toJson id.val), ("inputStaging", toJson route)]
  ManagedIets.writeHandoff file wire.compress
  let (attempt, result) ← ManagedIets.Detached.execute file.toString
  check (attempt == request.attempt) "managed capture returned a different attempt"
  return result

private structure Warm where
  root : String
  identity : Artifact
  healthy : Route
  missing : String

private def exercise (sqlite dir : System.FilePath) (managed : Bool) (alternate : Option String)
    (warm : Option Warm) : IO Unit := do
  let db := dir / "journal"
  let id ← JournalAuthority.SQLite.provision sqlite db
  let journal := (← SQLiteJournal.openProtected sqlite db id).store
  let authority : ManagedIets.Detached.Authority :=
    ⟨⟨dir, dir / "missing-manager", dir / "missing-worker"⟩, sqlite, db⟩
  let source := warm.map (·.root) |>.getD source
  let artifact := warm.map (·.identity) |>.getD artifact
  let (profile, plain) ← profiles managed alternate source artifact
  let route : Route ← match warm with
    | none => pure ⟨profile.key, dir / "missing-nix", dir / "missing-nix-store", "https://cache.invalid"⟩
    | some w => do
      -- Confirm the exact input through the healthy cache before changing
      -- just the route. A daemon hit cannot excuse a missing supplier NAR.
      let stage ← IO.ofExcept (profile.prepareInput (some w.healthy))
      stage
      pure { w.healthy with cache := w.missing }
  let iets := (dir / "missing-iets").toString
  let executable := alternate.getD iets
  let offered ← IetsDurableEvaluator.binding profile iets
  let work ← IO.ofExcept (Descriptor.create ⟨19, 3⟩ id.val profile.key offered token true)
  let retained ← IO.ofExcept (Descriptor.decode work.encode)
  let request : Profiles.Request := ⟨retained.attempt, retained.profile⟩
  let binding := retained.profileBinding.toUTF8
  check (retained.requiresAuthority && retained.authority == id.val && retained.operation == token &&
    binding == offered) "placement changed the staged profile or its authority"
  let service := fun (p : Profiles.Profile) (routes : Array Route) => do
    let done ← IO.Promise.new (α := Option Profiles.CaptureResult)
    let worker ← Profiles.openService journal iets #[p] (inputStaging := routes)
      (observeCapture := fun _ result => done.resolve (some result))
      (managedIets := some (authority.start (journalAuthority := some id)
        (inputStaging := routes)))
    return (worker, done.result?)
  for routes in [#[], #[route, route], #[{ route with profile := "other" }]] do
    check (!(← (service profile routes).toBaseIO).isOk) "accepted missing, duplicate or unrelated route"
  check (!(← (service plain #[route]).toBaseIO).isOk) "route silently enabled for an unstaged profile"
  let (worker, done) ← service profile #[route]
  check ((← IO.ofExcept (worker.profileBinding? profile.key)) == some binding &&
      binding == profile.binding executable) "worker and gateway disagree on staged binding"
  let .error .invalidOperation ← worker.start request (some binding)
    | throw (IO.userError "unattributed staged start")
  let .error .invalidOperation ← worker.start request none (some token)
    | throw (IO.userError "unbound staged start")
  let changed (a : Artifact) : IO Profiles.Profile := do
    let descriptor ← IetsDurableEvaluator.bindingDescriptor managed alternate (some a)
    pure { profile with bindingDescriptor := descriptor }
  let resized ← changed { artifact with narSize := artifact.narSize + 1 }
  let rehashed ← changed other
  for drift in [plain, resized, rehashed, { profile with source := source ++ "-other" }] do
    let .error .bindingMismatch ← worker.start request (some (drift.binding executable)) (some token)
      | throw (IO.userError "omitted or changed artifact reached begin")
  if managed then
    for invalid in [none, some { route with profile := "other" }] do
      let result ← (detached authority id request profile executable invalid).toBaseIO
      check (!result.isOk) "invalid route reached detached capture"
  let .unknown ← journal.reader.readPage request.attempt 0 1
    | throw (IO.userError "refusal created a journal entry")
  let result ← if managed then
      detached authority id request profile executable (some route)
    else do
      let .ok .admitted ← worker.start request (some binding) (some token)
        | throw (IO.userError "fresh staged begin was refused")
      let some (some result) ← IO.wait done
        | throw (IO.userError "lost capture outcome")
      pure result
  let .ok (.sealed 0 (.error (.prelaunchRejected _))) := result
    | throw (IO.userError "expected staging refusal before producer launch")
  let .page page ← (IetsJournal.reader journal.reader).readPage request.attempt 0 1
    | throw (IO.userError "missing admitted attempt")
  check (page.source == Profiles.journalBinding binding (some token) && page.reports.isEmpty &&
    page.terminal == some ⟨0, .prelaunchRejected "evaluator input staging failed"⟩)
    "staging rejection changed the source, emitted reports or exposed private route details"

  -- A replacement worker can use another physical cache. It cannot rebind
  -- the same attempt to a different artifact or operation.
  let restored := (warm.map (·.healthy)).getD { route with cache := "https://replacement.invalid" }
  let (retry, replayed) ← service profile #[restored]
  let .ok .existing ← retry.start request (some binding) (some token)
    | throw (IO.userError "exact staged retry did not recover the admitted attempt")
  if managed then
    -- The attempt and binding match. Neither a different authority nor an
    -- unqualified open may replay it or submit a new capture.
    let handoffs : IO (Array String) := do
      let files := (← dir.readDir).map (·.fileName)
      return (files.filter (·.endsWith ".capture.json")).qsort (· < ·)
    let before ← handoffs
    let otherId ← JournalAuthority.fresh
    for expected in [some otherId, none] do
      let start := authority.start (journalAuthority := expected) (inputStaging := #[route])
      let result ← (start request.attempt profile executable token).toBaseIO
      check (!result.isOk) "detached replay accepted the wrong journal authority"
      check ((← handoffs) == before) "authority failure submitted a detached capture"
    let .ok .existing ← detached authority id request profile executable (some route)
      | throw (IO.userError "a second managed owner repeated capture")
  else
    let some (some (.ok .existing)) ← IO.wait replayed
      | throw (IO.userError "a staged retry repeated capture")
  let .page recovered ← (IetsJournal.reader journal.reader).readPage request.attempt 0 1
    | throw (IO.userError "lost staged attempt on replay")
  check (recovered.source == page.source && recovered.terminal == page.terminal && recovered.reports.isEmpty)
    "exact replay changed a staged refusal"
  let (competing, _) ← service profile #[route]
  let .error .bindingConflict ← competing.start request (some binding) (some ⟨Array.replicate 32 8⟩)
    | throw (IO.userError "changed operation recovered a staged attempt")
  let (replacement, _) ← service rehashed #[route]
  let .error .bindingConflict ← replacement.start request (some (rehashed.binding executable)) (some token)
    | throw (IO.userError "changed artifact recovered a staged attempt")

open Hydra.Controller Hydra.Completion in
-- Use the real evaluation enrollment, named grant descriptors and file
-- comparison. Only the second daemon receives the payload before planning.
private def locality (sqlite dir : System.FilePath) (w : Warm) (second : Route)
    (payload : String) (payloadSize : Nat) (evaluator : String) : IO Unit := do
  let (profile, plain) ← profiles false none w.root w.identity
  let exe := "/worker/iets"
  let binding ← IetsDurableEvaluator.binding profile exe
  let measure := profile.estimateInput exe binding
  let cold := w.identity.narSize + payloadSize
  check (payloadSize > 0 && (← measure w.healthy) == some cold &&
    (← measure second) == some cold) "cold evaluation must include the referenced payload"
  let altered := { profile with evaluationArgs := #["other"] }
  check ((← plain.estimateInput exe (plain.binding exe) second).isNone &&
    (← altered.estimateInput exe binding second).isNone &&
    (← measure { second with profile := "other" }).isNone &&
    (← measure { second with nix := dir / "missing" }).isNone)
    "unbound input or missing measurement supplied a price"
  for bad in [{ w.identity with narHash := other.narHash },
      { w.identity with narSize := w.identity.narSize + 1 }] do
    let wrong := { profile with bindingDescriptor := some (Json.mkObj [("inputArtifact", toJson bad)]) }
    check (bad.validate w.root |>.isOk) "invalid negative control"
    check (← wrong.estimateInput exe (wrong.binding exe) second).isNone
      "accepted a different root identity"
  discard <| IO.Process.run {
    cmd := second.nix.toString
    args := #["copy", "--from", second.cache, "--to", "daemon", "--", payload] }
  let dir ← IO.FS.realPath dir
  let left ← JournalAuthority.SQLite.provision sqlite (dir / "left")
  let right ← JournalAuthority.SQLite.provision sqlite (dir / "right")
  let command (file : String) (authority : Option String) (routes : Array Route) := do
    let config := dir / "evaluator.json"
    IO.FS.writeFile config (Json.mkObj [
      ("sqlite", toJson sqlite), ("iets", toJson exe), ("journal", toJson (dir / file)),
      ("prelaunchAuthority", toJson authority), ("profiles", toJson #[profile]),
      ("inputStaging", toJson routes)]).compress
    IO.Process.output { cmd := evaluator, args := #["--estimate-input", config.toString, profile.key] }
  for (file, authority, routes) in [("left", some right.val, #[second]),
      ("right", none, #[second]), ("right", some right.val, #[]),
      ("right", some right.val, #[second, second]),
      ("right", some right.val, #[{ second with nix := dir / "missing" }])] do
    let result ← command file authority routes
    check (result.exitCode != 0 && result.stdout.isEmpty)
      "unavailable evaluator input supplied an observation"
  let observe (file : String) (id : JournalAuthority.Id) (routes : Array Route) : IO InputQuote := do
    let result ← command file (some id.val) routes
    check (result.exitCode == 0) "evaluator input command failed"
    IO.ofExcept (Json.parse result.stdout >>= fromJson?)
  let first ← observe "left" left #[w.healthy]
  let next ← observe "right" right #[second]
  check (first.transferBytes == cold && next.transferBytes == w.identity.narSize)
    "wrong input estimate on the protected evaluator"
  let now := first.startedMs
  let offer (worker authority : String) (op claimant : UInt64) (units : Nat) :=
    toJson (⟨⟨worker, op, claimant, #[⟨"slot", units⟩]⟩, authority⟩ : EvaluationEnrollment.Alternative)
  let producer := Json.mkObj [("profile", toJson profile.key), ("authority", .null),
    ("operation", toJson (token.data.map UInt8.toNat)), ("journalSource", toJson (binding.data.map UInt8.toNat))]
  let enrollment := Json.mkObj [("producer", producer), ("selections", .arr #[]),
    ("evaluationPlacements", .arr #[offer "A" left.val 1 11 1, offer "B" right.val 2 12 2])]
  -- Hold registration inputs fixed. Every invalid B observation is still
  -- cheaper and would change the grant if accepted.
  for trial in ["omitted", "authority", "binding", "old", "future", "both", "valid"] do
    let dir := dir / trial
    IO.FS.createDir dir
    let registrations := dir / "jobs"
    let ledger := dir / "ledger"
    let pool := "evaluation"
    let limits : Array ResourceReservation.Limit := #[⟨"slot", 2⟩]
    let store ← ResourceReservedSQLite.openStore sqlite ledger pool limits
    let some lineage := store.authority.lineage | throw (IO.userError "no ledger identity")
    let registry ← SQLiteJobsetRunRegistry.openRegistry sqlite registrations
    discard <| SQLiteRealizationRegistration.openRegistration sqlite registrations
      DurableQueue.firstRealization DurableQueue.lastRealization
    let .accepted run ← registry.ensure "jobs".toUTF8 "next".toUTF8 ByteArray.empty enrollment.compress.toUTF8
      | throw (IO.userError "failed to register evaluation")
    let key : Key := ⟨run.attempt.invocation, run.attempt.number⟩
    let expanded ← IO.ofExcept (EvaluationEnrollment.expand enrollment run.attempt)
    let #[a, b] ← IO.ofExcept (expanded.getObjValAs? (Array Json) "placements")
      | throw (IO.userError "missing evaluator alternatives")
    let row (entry : Json) (observed : InputQuote) : IO Json := do
      let work ← IO.ofExcept (entry.getObjValAs? String "descriptor" >>= Descriptor.decode)
      check (work.authority == observed.authority && work.attempt == run.attempt &&
        work.operation == token && work.profile == observed.profile &&
        work.profileBinding == observed.profileBinding) "wrong evaluation call"
      let worker ← IO.ofExcept (entry.getObjVal? "worker")
      let descriptor ← IO.ofExcept (DurableQueue.Capacity.Mode.descriptor (.named limits) entry)
      return entry.setObjVal! "request" (toJson (Planning.requestId key))
        |>.setObjVal! "alternative" worker |>.setObjVal! "machine" worker
        |>.setObjVal! "kind" (toJson "evaluation") |>.setObjVal! "evaluationInput" (toJson observed)
        |>.setObjVal! "descriptor" (toJson descriptor)
    let x ← row a first
    let y ← row b next
    let replace (q : InputQuote) := y.setObjVal! "evaluationInput" (toJson q)
    let rows := match trial with
      | "omitted" => #[x]
      | "authority" => #[x, replace { next with authority := left.val }]
      | "binding" => #[x, replace { next with profileBinding := next.profileBinding ++ " " }]
      | "old" => #[x, replace { next with startedMs := now - 1 }]
      | "future" => #[x, replace { next with finishedMs := now + 59000 }]
      | "both" => #[x, y.setObjVal! "transferBytes" (toJson next.transferBytes)]
      | _ => #[x, y]
    let file := dir / "locality.json"
    IO.FS.writeFile file (Json.mkObj [
      ("domain", toJson lineage.domain), ("ledger", toJson lineage.identity), ("pool", toJson pool),
      ("snapshotId", toJson "1/0/0"), ("originMs", toJson now), ("validUntilMs", toJson (now + 60000)),
      ("offers", toJson rows)]).compress
    let config := Json.mkObj [("sqlite", toJson sqlite), ("registrations", toJson registrations),
      ("ledger", toJson ledger), ("pool", toJson pool), ("resourceLimits", toJson limits),
      ("evaluationScopes", toJson #["jobs"]), ("localityForecast", toJson file)]
    discard <| DurableQueue.run (← IO.ofExcept (fromJson? config)) true
    let some grant ← store.authority.dispatch key | throw (IO.userError "no held evaluator grant")
    let (entry, op, claimant, slots) := if trial == "valid" then (b, 2, 12, 2) else (a, 1, 11, 1)
    let descriptor ← IO.ofExcept (DurableQueue.Capacity.Mode.descriptor (.named limits) entry)
    check (grant.operation == op && grant.claimant == claimant && grant.descriptor == descriptor &&
      (← store.capacity) == #[⟨"slot", 2, slots⟩]) s!"{trial} lost the exact call or changed the hard charge"
  let stage ← IO.ofExcept (profile.prepareInput (some second))
  stage
  check ((← observe "right" right #[second]).transferBytes == 0 && (← measure w.healthy) == some cold)
    "staging did not warm only the selected evaluator"
  let missing := { second with cache := w.missing }
  let confirm ← IO.ofExcept (profile.prepareInput (some missing))
  check ((← observe "right" right #[missing]).transferBytes == 0 && !(← confirm.toBaseIO).isOk)
    "a warm metadata estimate cannot establish supplier archive availability"

def main (args : List String) : IO Unit := do
  let (sqlite, warm) ← match args with
    | [sqlite] => pure (sqlite, none)
    | [sqlite, nix, nixStore, root, raw, healthy, missing, second, secondStore, payload, size, evaluator] => do
      let identity : Artifact ← IO.ofExcept (Json.parse raw >>= fromJson?)
      let w : Warm := ⟨root, identity, ⟨"jobs", nix, nixStore, healthy⟩, missing⟩
      let some n := size.toNat? | throw (IO.userError "invalid payload size")
      IO.FS.withTempDir fun dir =>
        locality sqlite dir w ⟨"jobs", second, secondStore, healthy⟩ payload n evaluator
      pure (sqlite, some w)
    | _ => throw (IO.userError "expected SQLITE [NIX NIX_STORE ROOT ARTIFACT HEALTHY MISSING SECOND SECOND_STORE PAYLOAD SIZE EVALUATOR]")
  checkIdentity
  for managed in [false, true] do
    for useAlternate in [false, true] do
      IO.FS.withTempDir fun dir => do
        let dir ← IO.FS.realPath dir
        exercise sqlite dir managed (if useAlternate then some (dir / "missing-nix-eval-jobs").toString else none) warm
