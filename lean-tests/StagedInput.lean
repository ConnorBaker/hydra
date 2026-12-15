import HydraWeb.Jobsets.Remote
import HydraEvaluation.InputStaging
import HydraEvaluationLinux.ManagedIets.Detached
import HydraEvaluationSQLite.JournalAuthority
import HydraEvaluationSQLite.Journal

/-! Staging failures at a protected evaluator. Test missing tools without
a daemon and, on Linux, a warm private daemon with an incomplete supplier.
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

def main (args : List String) : IO Unit := do
  let (sqlite, warm) ← match args with
    | [sqlite] => pure (sqlite, none)
    | [sqlite, nix, nixStore, root, raw, healthy, missing] => do
      let identity : Artifact ← IO.ofExcept (Json.parse raw >>= fromJson?)
      pure (sqlite, some (⟨root, identity, ⟨"jobs", nix, nixStore, healthy⟩, missing⟩ : Warm))
    | _ => throw (IO.userError "expected SQLITE [NIX NIX_STORE ROOT ARTIFACT HEALTHY MISSING]")
  checkIdentity
  for managed in [false, true] do
    for useAlternate in [false, true] do
      IO.FS.withTempDir fun dir => do
        let dir ← IO.FS.realPath dir
        exercise sqlite dir managed (if useAlternate then some (dir / "missing-nix-eval-jobs").toString else none) warm
