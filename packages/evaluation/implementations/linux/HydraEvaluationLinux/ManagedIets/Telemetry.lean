module

public import HydraEvaluationApi.JournalAuthority
public import HydraEvaluation.PhaseTelemetry
import HydraMetering.PhaseRecording
public import HydraMeteringLinux.SystemdTelemetry

/-! Observe the transient Iets service from its separate capture owner.
The trusted operator supplies responsive private local directories, the same host's
cgroup mount and a bounded systemctl command. Samples give no evidence of
successful evaluation, service exit or resource release. -/

namespace Hydra.Evaluator.ManagedIets

/-- A fresh command nonce can safely name a private handoff and recording. -/
public def validNonce (nonce : String) : Bool :=
  nonce.length == 32 && nonce.toList.all ("0123456789abcdef".contains ·)

/-- The helper, manager and external observer refer to the same producer unit. -/
public def commandUnit (nonce : String) : String := s!"hydra-iets-{nonce}.service"

namespace Telemetry

open Lean
open Hydra.Usage

/-- Opt in one managed profile to finite live observation. -/
public structure Config where
  /-- Existing private local directory for recordings. -/
  directory : System.FilePath
  /-- Trusted systemctl or a wrapper with a time limit. -/
  systemctl : System.FilePath
  /-- Local cgroup v2 mount. -/
  cgroupRoot : System.FilePath
  /-- Machine identifier used by the scheduler. -/
  worker : String
  /-- Operator-supplied class of comparable workloads. -/
  workKey : String
  /-- Evaluator profile to observe. -/
  profile : String
  /-- Delay between observations in milliseconds. -/
  intervalMs : Nat
  /-- Maximum number of intervals to retain. -/
  intervals : Nat
  /-- Optional absolute GNU stat path for checking and retaining the cgroup epoch. -/
  stat : Option System.FilePath := none
  deriving FromJson, ToJson

/-- Check the handoff without depending on the availability of the meter. -/
public def Config.check (config : Config) : IO Unit := do
  unless !config.stat.any (!·.isAbsolute) &&
      [config.directory, config.systemctl, config.cgroupRoot].all System.FilePath.isAbsolute &&
      [config.worker, config.workKey, config.profile].all (!·.trimAscii.isEmpty) do
    throw (IO.userError "managed telemetry requires absolute paths and nonblank worker, work key and profile")
  unless 0 < config.intervalMs && config.intervalMs ≤ 60000 &&
      0 < config.intervals && config.intervals ≤ 65536 do
    throw (IO.userError "managed telemetry requires 1–60000 ms and 1–65536 intervals")

/-- The attachment uses the authority checked when opening the protected journal. -/
public structure Attachment where
  /-- Settings for the selected profile. -/
  config : Config
  /-- Identity checked by the detached capture owner. -/
  authority : JournalAuthority.Id

private structure Started where
  authority : String
  invocation : UInt64
  attempt : UInt64
  nonce : String
  invocationId : String
  startedUsec : Nat
  -- Older markers suffice for interval replay only.
  source : Option (Array Nat) := none
  deriving FromJson, ToJson

private def marker (directory : System.FilePath) (nonce : String) : System.FilePath :=
  directory / s!"{nonce}.started.json"

-- One local producer per nonce. Refuse overwrites, including a preexisting
-- staging file. A reader may observe absence, never a partially written file.
private def publish (path : System.FilePath) (value : Json) : IO Unit := do
  let staging := path.withExtension "pending"
  let output ← IO.FS.Handle.mk staging .writeNew
  try
    output.putStr value.compress
    output.flush
    IO.FS.hardLink staging path
  finally
    IO.FS.removeFile staging

/-- Called only in the managed helper after a successful producer spawn.
The timestamp is a post-spawn observation, not a process creation time.
The start marker belongs to the private command directory. -/
public def markStarted (directory : System.FilePath) (nonce : String)
    (attempt : Journal.Attempt) (source : Array Nat) : BaseIO Unit := do
  let startedUsec := (← IO.monoNanosNow) / 1000
  unless validNonce nonce && (← IO.getEnv "HYDRA_IETS_TELEMETRY") == some nonce do return
  let some invocationId ← IO.getEnv "INVOCATION_ID" | return
  let some authority ← IO.getEnv "HYDRA_IETS_TELEMETRY_AUTHORITY" | return
  unless JournalAuthority.valid authority do return
  let record : Started :=
    ⟨authority, attempt.invocation, attempt.number, nonce, invocationId, startedUsec, some source⟩
  discard <| IO.asTask (prio := .dedicated) (publish (marker directory nonce) (toJson record))

/-- Accept a private start marker only for this exact execution. A legacy
marker without a journal binding supplies no observation. -/
public def readMarker (execution : Usage.Execution) (wire : String) : Option (String × Nat) := do
  let record : Started ← (Json.parse wire >>= fromJson?).toOption
  let marked : Usage.Execution :=
    ⟨record.authority, ⟨record.invocation, record.attempt⟩, record.nonce⟩
  if marked = execution ∧ SystemdTelemetry.validInvocation record.invocationId then
    return (record.invocationId, record.startedUsec)
  none

/-- A single marker cannot label two different execution identities, even
if the unit name and manager invocation are reused. -/
public theorem readMarker_unique {x y : Usage.Execution} {wire a b}
    (left : readMarker x wire = some a) (right : readMarker y wire = some b) :
    x = y ∧ a = b := by
  unfold readMarker at left right
  cases h : (Json.parse wire >>= fromJson? (α := Started)).toOption <;>
    rw [h] at left right <;> simp only [Option.bind, Bind.bind] at left right
  · contradiction
  split at left <;> try contradiction
  split at right <;> try contradiction
  rename_i hx hy
  exact ⟨hx.1.symm.trans hy.1, Option.some.inj (left.symm.trans right)⟩

/-- A source-sensitive lookup needs the original command bytes. Compare
before any narrowing conversion so a malformed natural cannot alias a byte. -/
public def matchesSource (wire : String) (source : ByteArray) : Bool :=
  decide (((Json.parse wire >>= fromJson? (α := Started)).toOption.bind (·.source)) =
    some (source.data.map UInt8.toNat))

/-- One post-spawn marker cannot certify distinct attributed inputs. -/
public theorem source_unique {wire : String} {a b : ByteArray}
    (first : matchesSource wire a) (second : matchesSource wire b) : a = b := by
  simp only [matchesSource, decide_eq_true_eq] at first second
  apply ByteArray.ext
  simpa [Function.comp_def] using congrArg (Array.map UInt8.ofNat) (Option.some.inj (first.symm.trans second))

-- Keep the path and epoch separate. A path suffix must never be mistaken
-- for a device and inode, including when the next observer omits stat.
private structure Binding where
  markerText : String
  root : String
  profile : String
  worker : String
  workKey : String
  unit : String
  invocation : String
  cgroup : String
  epoch : Option String
  deriving FromJson, ToJson, DecidableEq

private def binding (wire : String) (config : Config) (meter : SystemdTelemetry.Attachment) :
    Binding :=
  ⟨wire, config.cgroupRoot.toString, config.profile, config.worker, config.workKey,
    meter.unit, meter.invocation, meter.cgroup.toString, meter.epoch⟩

/-- Check the retained command-side binding before taking a sample. The
output directory and sampling cadence may change on another observation. -/
public def acceptsBinding (saved wire : String) (config : Config)
    (meter : SystemdTelemetry.Attachment) : Bool :=
  decide ((Json.parse saved >>= fromJson?).toOption = some (binding wire config meter) ∧
    saved = (toJson (binding wire config meter)).compress)

/-- Two observers accepted by the same binding and start marker agree on
the journal execution and meter even if neither produced an interval. -/
public theorem retry_binding {saved first later a b x y start stop}
    {p q : SystemdTelemetry.Attachment}
    (original : acceptsBinding saved first a p)
    (retry : acceptsBinding saved later b q)
    (left : readMarker x first = some start) (right : readMarker y later = some stop) :
    x = y ∧ start = stop ∧ a.cgroupRoot = b.cgroupRoot ∧
    a.profile = b.profile ∧ a.worker = b.worker ∧ a.workKey = b.workKey ∧
    p.unit = q.unit ∧ p.invocation = q.invocation ∧ p.cgroup = q.cgroup ∧ p.epoch = q.epoch := by
  simp only [acceptsBinding, decide_eq_true_eq] at original retry
  have same := Option.some.inj (original.1.symm.trans retry.1)
  simp only [binding, Binding.mk.injEq] at same
  obtain ⟨rfl, root, profile, worker, key, unit, invocation, group, epoch⟩ := same
  obtain ⟨execution, started⟩ := readMarker_unique left right
  exact ⟨execution, started, congrArg System.FilePath.mk root, profile, worker, key,
    unit, invocation, congrArg System.FilePath.mk group, epoch⟩

-- The protected command directory survives observation loss. Use the same
-- exclusive publication as the marker. A race can cost a sample, never an
-- overwrite. Reread the published file even on first attachment.
private def bindMeter (directory : System.FilePath) (nonce wire : String) (config : Config)
    (meter : SystemdTelemetry.Attachment) : IO Bool := do
  let path := directory / s!"{nonce}.meter.json"
  unless ← path.pathExists do publish path (toJson (binding wire config meter))
  return acceptsBinding (← IO.FS.readFile path) wire config meter

private def encodeReading (r : PhaseSampler.Reading) : Json :=
  Json.mkObj [("incarnation", toJson r.incarnation), ("clockUsec", toJson r.clockUsec),
    ("cpuUsec", toJson r.cpuUsec), ("runnableMilli", toJson r.runnableMilli), ("memoryBytes", toJson r.memoryBytes)]

private def decodeReading (raw : Json) : Except String PhaseSampler.Reading := do
  return ⟨← raw.getObjValAs? String "incarnation", ← raw.getObjValAs? Nat "clockUsec",
    ← raw.getObjValAs? (Option Nat) "cpuUsec", ← raw.getObjValAs? (Option Nat) "runnableMilli",
    ← raw.getObjValAs? (Option Nat) "memoryBytes"⟩

/-- Check a retained envelope against the independently selected command,
meter and private marker. This does not authenticate the storage medium. -/
public def checked (target : PhaseTelemetry.Target) (wire : String) (envelope : Json) :
    Option (PhaseRecording.Recording × List PhaseSampler.Reading) := do
  let recording ← (fromJson? (α := PhaseRecording.Recording) envelope).toOption
  let unit ← (envelope.getObjValAs? String "unit").toOption
  let raw ← (envelope.getObjValAs? (Array Json) "readings").toOption
  let readings ← (raw.mapM decodeReading).toOption
  if readMarker target.execution wire = some (target.incarnation, target.startedUsec) ∧
      unit = commandUnit target.execution.id ∧ target.accepts recording readings.toList then
    return (recording, readings.toList)
  none

public theorem checked_binding {target : PhaseTelemetry.Target} {wire envelope recording readings}
    (ok : checked target wire envelope = some (recording, readings)) :
    readMarker target.execution wire = some (target.incarnation, target.startedUsec) ∧
    (envelope.getObjValAs? String "unit").toOption = some (commandUnit target.execution.id) ∧
    (fromJson? (α := PhaseRecording.Recording) envelope).toOption = some recording ∧
    target.accepts recording readings := by
  simp only [checked, Bind.bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_, parsed, _, unit, _, _, _, _, ok⟩ := ok
  split at ok
  · rename_i validated
    cases ok
    exact ⟨validated.1, validated.2.1 ▸ unit, parsed, validated.2.2⟩
  · contradiction

/-- Two readers accepting the same envelope for a fixed cgroup path
agree on its epoch, including whether the optional observation was made. -/
public theorem checked_epoch {x y : SystemdTelemetry.Attachment}
    {a b : PhaseTelemetry.Target} {first later envelope ra rb xs ys}
    (original : checked a first envelope = some (ra, xs))
    (reopened : checked b later envelope = some (rb, ys))
    (left : a.scope = x.scope) (right : b.scope = y.scope)
    (path : x.cgroup = y.cgroup) : x.epoch = y.epoch := by
  obtain ⟨_, _, parsed, valid⟩ := checked_binding original
  obtain ⟨_, _, again, accepted⟩ := checked_binding reopened
  obtain rfl := Option.some.inj (parsed.symm.trans again)
  obtain ⟨_, _, _, _, _, before, _⟩ := PhaseTelemetry.Target.identity valid
  obtain ⟨_, _, _, _, _, after, _⟩ := PhaseTelemetry.Target.identity accepted
  rw [left] at before
  rw [right] at after
  exact SystemdTelemetry.Attachment.epoch_eq path (Option.some.inj (before.symm.trans after))

/-- An independently attributed recording and each of its measured CPU
increments belong to one physical launch, even under a replacement observer.
A CPU total requires a complete series of known nondecreasing counters. -/
public theorem attached {Launch : Type} {provider : PhaseTelemetry.Provider Launch}
    {target : PhaseTelemetry.Target} {wire envelope recording readings}
    (ok : checked target wire envelope = some (recording, readings))
    (origin : provider.evidence target readings) :
    readMarker target.execution wire = some (target.incarnation, target.startedUsec) ∧
    (envelope.getObjValAs? String "unit").toOption = some (commandUnit target.execution.id) ∧
    ∃ launch first tail last,
      provider.started launch target.execution target.startedUsec ∧
      provider.owns launch target.worker target.scope target.incarnation ∧
      (∀ r ∈ readings, provider.measured launch r) ∧
      (∀ y, provider.owns y target.worker target.scope target.incarnation → y = launch) ∧
      readings = first :: tail ∧
      PhaseAccounting.Chain first tail recording.profile.points.toList last ∧
      ∀ n, PhaseAccounting.cpuTotal recording.profile.points.toList = some n ↔
        recording.profile.points.toList ≠ [] ∧ (first :: tail).IsChain PhaseAccounting.Advances ∧
        ∃ start, first.cpuUsec = some start ∧ last.cpuUsec = some (start + n) := by
  obtain ⟨binding, unit, _, verified⟩ := checked_binding ok
  obtain ⟨x, started, owner, samples, unique⟩ := PhaseTelemetry.Provider.attached verified origin
  obtain ⟨first, tail, last, rows, _, chain, _⟩ := PhaseTelemetry.Target.intervals verified
  exact ⟨binding, unit, x, first, tail, last, started, owner, samples, unique, rows, chain, chain.cpu_exact⟩

/-- Rereading the same private marker after replacing the observer preserves
physical ownership when worker and meter scope are unchanged. The two
prefixes can overlap and their sums require reconciliation. -/
public theorem reread {Launch : Type} {provider : PhaseTelemetry.Provider Launch}
    {a b : PhaseTelemetry.Target} {wire left right ra rb xs ys}
    (first : checked a wire left = some (ra, xs)) (later : checked b wire right = some (rb, ys))
    (worker : a.worker = b.worker) (scope : a.scope = b.scope)
    (before : provider.evidence a xs) (after : provider.evidence b ys) :
    a.execution = b.execution ∧ a.startedUsec = b.startedUsec ∧
    ∃ launch, provider.started launch a.execution a.startedUsec ∧
      ∀ r ∈ xs ++ ys, provider.measured launch r := by
  obtain ⟨ea, _, _, va⟩ := checked_binding first
  obtain ⟨eb, _, _, vb⟩ := checked_binding later
  obtain ⟨execution, same⟩ := readMarker_unique ea eb
  obtain ⟨incarnation, clock⟩ := Prod.mk.inj same
  obtain ⟨x, started, _, leftSamples, unique⟩ := PhaseTelemetry.Provider.attached va before
  obtain ⟨y, _, owns, rightSamples, _⟩ := PhaseTelemetry.Provider.attached vb after
  rw [← worker, ← scope, ← incarnation] at owns
  obtain rfl := unique y owns
  refine ⟨execution, clock, _, started, ?_⟩
  intro r mem
  exact (List.mem_append.mp mem).elim (leftSamples r) (rightSamples r)

private def awaitStart (directory : System.FilePath) (execution : Usage.Execution) :
    IO (Option String) := do
  let path := marker directory execution.id
  for _ in [:400] do
    if ← IO.checkCanceled then return none
    if ← path.pathExists then
      return some (← IO.FS.readFile path)
    IO.sleep 25
  return none

private def delay (ms : Nat) : IO Unit := do
  let deadline := (← IO.monoMsNow) + ms
  repeat
    let now ← IO.monoMsNow
    if now ≥ deadline || (← IO.checkCanceled) then return
    IO.sleep (min 25 (deadline - now)).toUInt32

/-- Validate the observer settings and read the private marker for this nonce.
Nothing observed here identifies a meter or supplies launch permission. -/
public def readStart (attachment : Attachment) (directory : System.FilePath)
    (attempt : Journal.Attempt) (nonce : String) : IO (Option String) := do
  unless validNonce nonce do return none
  attachment.config.check
  awaitStart directory ⟨attachment.authority.val, attempt, nonce⟩

/-- Observe from a dedicated task in the detached capture process. A successful
first reading establishes the offset. Keep the offset and termination reason
outside the native profile, in a recording envelope distinct from an array of
launch-aligned profiles. Loss before a complete interval supplies no recording. -/
public def observe (attachment : Attachment) (directory : System.FilePath)
    (attempt : Journal.Attempt) (nonce : String) (source : ByteArray) : IO Unit := do
  let some wire ← readStart attachment directory attempt nonce | return
  unless matchesSource wire source do return
  let config := attachment.config
  let execution : Usage.Execution := ⟨attachment.authority.val, attempt, nonce⟩
  let some (invocationId, startedUsec) := readMarker execution wire | return
  let unit := commandUnit nonce
  let some meter ← SystemdTelemetry.attachPinned config.systemctl config.cgroupRoot unit
      invocationId config.stat
    | return
  unless ← bindMeter directory nonce wire config meter do return
  let samples ← IO.mkRef (#[] : Array PhaseSampler.Reading)
  let source := PhaseTelemetry.source execution
    meter.invocation config.worker config.workKey meter.scope .elapsed do
      if ← IO.checkCanceled then return none
      let some reading ← meter.read | return none
      samples.modify (·.push reading)
      return some reading
  let some recording ← PhaseRecording.collectFrom source .postSpawn startedUsec
      config.intervals (delay config.intervalMs) | return
  -- A final stale reading can stop the sampler without forming a point.
  let retained := (← samples.get).extract 0 (recording.profile.points.size + 1)
  let envelope := ((toJson recording).setObjVal! "unit" (toJson unit)).setObjVal!
    "readings" (toJson (retained.map encodeReading))
  let target : PhaseTelemetry.Target :=
    ⟨execution, invocationId, config.worker, config.workKey, meter.scope, startedUsec⟩
  unless (checked target wire envelope).isSome do return
  publish (config.directory / s!"{nonce}.json") envelope

end Telemetry

end Hydra.Evaluator.ManagedIets
