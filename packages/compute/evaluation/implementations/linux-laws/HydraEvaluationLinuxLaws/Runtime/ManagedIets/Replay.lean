module

public import HydraEvaluationLinux.ManagedIets
public import HydraEvaluationLinux.ManagedIets.Telemetry
public import HydraEvaluationLinux.ManagedIets.Detached
public import HydraEvaluationLaws.PhaseTelemetry
public import HydraEvaluationSQLite.Journal
public import HydraMeteringLaws.PhaseAccounting
public import HydraMeteringLinuxLaws.SystemdTelemetry
public import HydraFoundationProof.WP
import all HydraEvaluationLinux.ManagedIets
import all HydraEvaluationLinux.ManagedIets.Telemetry
import all HydraEvaluationLinux.ManagedIets.Detached
import all HydraEvaluation.ManagedIets.Descriptor
import all HydraEvaluation.PhaseTelemetry
import all HydraEvaluationApi.Capture
import all HydraEvaluationNixCache.DerivationPublication
import all HydraEvaluationSQLite.Journal
import all HydraEvaluationApi.JournalAuthority

/-! Pure command argument, telemetry marker, exit claim, and detached replay
laws for managed local evaluation helpers. -/

namespace Hydra.Evaluator.ManagedIets

/-- With the provider fixed by the receipt, equal command arguments recover
the original configured options and input, including their order. -/
public theorem Provider.argv_injective {provider : Provider} {a b : Array String} {x y : String}
    (same : provider.argv a x = provider.argv b y) : a = b ∧ x = y := by
  unfold argv at same; have len := congrArg Array.size same; simp only [Array.size_append] at len
  obtain ⟨eq, source⟩ := Array.append_inj same (by simpa only [Array.size_append] using Nat.add_right_cancel len)
  exact ⟨(Array.append_right_inj _).mp eq, by simpa using source⟩

namespace Telemetry

open Lean Hydra.Usage

/-- A single marker cannot label two different execution identities, even
if the unit name and manager invocation are reused. -/
public theorem readMarker_unique {x y : Usage.Execution} {wire a b}
    (left : readMarker x wire = some a) (right : readMarker y wire = some b) :
    x = y ∧ a = b := by
  unfold readMarker at left right
  cases h : (Json.parse wire >>= fromJson? (α := Started)).toOption <;> rw [h] at left right <;> simp only [Option.bind, Bind.bind] at left right
  · contradiction
  split at left <;> try contradiction
  split at right <;> try contradiction
  rename_i hx hy; exact ⟨hx.1.symm.trans hy.1, Option.some.inj (left.symm.trans right)⟩

/-- One post-spawn marker cannot certify distinct attributed inputs. -/
public theorem source_unique {wire : String} {a b : ByteArray}
    (first : matchesSource wire a) (second : matchesSource wire b) : a = b := by
  simp only [matchesSource, decide_eq_true_eq] at first second
  exact ByteArray.ext (by simpa [Function.comp_def] using congrArg (Array.map UInt8.ofNat) (Option.some.inj (first.symm.trans second)))

/-- Two observers accepted by the same binding and start marker agree on
the journal execution and meter even if neither produced an interval. -/
public theorem retry_binding {saved first later a b x y start stop}
    {p q : SystemdTelemetry.Attachment}
    (original : acceptsBinding saved first a p) (retry : acceptsBinding saved later b q)
    (left : readMarker x first = some start) (right : readMarker y later = some stop) :
    x = y ∧ start = stop ∧ a.cgroupRoot = b.cgroupRoot ∧
    a.profile = b.profile ∧ a.worker = b.worker ∧ a.workKey = b.workKey ∧
    p.unit = q.unit ∧ p.invocation = q.invocation ∧ p.cgroup = q.cgroup ∧ p.epoch = q.epoch := by
  simp only [acceptsBinding, decide_eq_true_eq] at original retry
  have same := Option.some.inj (original.1.symm.trans retry.1); simp only [binding, Binding.mk.injEq] at same
  obtain ⟨rfl, root, profile, worker, key, unit, invocation, group, epoch⟩ := same; obtain ⟨execution, started⟩ := readMarker_unique left right
  exact ⟨execution, started, congrArg System.FilePath.mk root, profile, worker, key, unit, invocation, congrArg System.FilePath.mk group, epoch⟩

public theorem checked_binding {target : PhaseTelemetry.Target} {wire envelope recording readings}
    (ok : checked target wire envelope = some (recording, readings)) :
    readMarker target.execution wire = some (target.incarnation, target.startedUsec) ∧
    (envelope.getObjValAs? String "unit").toOption = some (commandUnit target.execution.id) ∧
    (fromJson? (α := PhaseRecording.Recording) envelope).toOption = some recording ∧
    target.accepts recording readings := by
  simp only [checked, Bind.bind, Option.bind_eq_some_iff] at ok; obtain ⟨_, parsed, _, unit, _, _, _, _, ok⟩ := ok
  split at ok
  · rename_i validated; cases ok; exact ⟨validated.1, validated.2.1 ▸ unit, parsed, validated.2.2⟩
  · contradiction

/-- Two readers accepting the same envelope for a fixed cgroup path
agree on its epoch, including whether the optional observation was made. -/
public theorem checked_epoch {x y : SystemdTelemetry.Attachment}
    {a b : PhaseTelemetry.Target} {first later envelope ra rb xs ys}
    (original : checked a first envelope = some (ra, xs))
    (reopened : checked b later envelope = some (rb, ys))
    (left : a.scope = x.scope) (right : b.scope = y.scope) (path : x.cgroup = y.cgroup) : x.epoch = y.epoch := by
  obtain ⟨_, _, parsed, valid⟩ := checked_binding original; obtain ⟨_, _, again, accepted⟩ := checked_binding reopened
  obtain rfl := Option.some.inj (parsed.symm.trans again)
  obtain ⟨_, _, _, _, _, before, _⟩ := PhaseTelemetry.Target.identity valid; obtain ⟨_, _, _, _, _, after, _⟩ := PhaseTelemetry.Target.identity accepted
  rw [left] at before; rw [right] at after; exact SystemdTelemetry.Attachment.epoch_eq path (Option.some.inj (before.symm.trans after))

/-- An independently attributed recording and each of its measured CPU
increments belong to one physical launch, even under a replacement observer.
A CPU total requires a complete series of known nondecreasing counters. -/
public theorem attached {Launch : Type} {provider : PhaseTelemetry.Provider Launch}
    {target : PhaseTelemetry.Target} {wire envelope recording readings}
    (ok : checked target wire envelope = some (recording, readings)) (origin : provider.evidence target readings) :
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
    ∃ launch, provider.started launch a.execution a.startedUsec ∧ ∀ r ∈ xs ++ ys, provider.measured launch r := by
  obtain ⟨ea, _, _, va⟩ := checked_binding first; obtain ⟨eb, _, _, vb⟩ := checked_binding later
  obtain ⟨execution, same⟩ := readMarker_unique ea eb; obtain ⟨incarnation, clock⟩ := Prod.mk.inj same
  obtain ⟨x, started, _, leftSamples, unique⟩ := PhaseTelemetry.Provider.attached va before; obtain ⟨y, _, owns, rightSamples, _⟩ := PhaseTelemetry.Provider.attached vb after
  rw [← worker, ← scope, ← incarnation] at owns; obtain rfl := unique y owns
  exact ⟨execution, clock, _, started, fun r mem => (List.mem_append.mp mem).elim (leftSamples r) (rightSamples r)⟩

end Telemetry

section ExitClaimSection

open Lean Journal Hydra.WP Std.WP

/-- Inputs to the private command check, before provider-specific argument
assembly. The nonce names the command, not its detached capture service. -/
public structure ExitClaim where
  /-- The journal invocation and attempt number assigned to this command. -/
  attempt : Attempt
  /-- The attributed source binding in the journal. -/
  source : ByteArray
  /-- The evaluator adapter that determines argument assembly. -/
  provider : Provider
  /-- The executable path passed to process creation. -/
  executable : System.FilePath
  /-- Ordered options supplied to the evaluator before argument assembly. -/
  options : Array String
  /-- The final evaluator input argument, such as the flake attribute. -/
  input : String
  /-- The protected directory holding the command handoff and exit receipt. -/
  directory : System.FilePath
  /-- The command identifier shared by those two file names. -/
  nonce : String

namespace ExitClaim

private def command (c : ExitClaim) : Command :=
  ⟨c.attempt.invocation, c.attempt.number, c.source.data.map UInt8.toNat,
    c.provider, c.executable, c.provider.argv c.options c.input, c.directory, c.nonce⟩

/-- One read of the actual supervisor's command receipt. -/
public def observe (c : ExitClaim) (reports : Nat) : IO UInt32 := c.command.observe reports

/-- Both the decoded fields and the compact JSON must match. -/
public def Recorded (c : ExitClaim) (reports : Nat) (code : UInt32) (wire : String) : Prop :=
  let record : CommandExit := ⟨c.command, code.toNat, reports⟩
  (Json.parse wire).bind fromJson? = .ok record ∧ (toJson record).compress = wire

section
set_option experimental.vcgen true

/-- Acceptance identifies an actual file read, its canonical encoding, the
full command, local report count and untruncated command exit code. -/
public theorem recorded {c : ExitClaim} {reports code} {s t : World}
    (ok : c.observe reports s = .ok code t) :
    ∃ wire, IO.FS.readFile (c.directory / s!"{c.nonce}.exit.json") s = .ok wire t ∧
      c.Recorded reports code wire := by
  apply Triple.of_ok ok; unfold observe Command.observe; vcgen
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
  obtain ⟨⟨⟨cmd, count⟩, bound⟩, canonical⟩ := ‹((_ ∧ _) ∧ _) ∧ _›; subst_vars
  refine ⟨_, by simpa [Command.receipt, command] using (by assumption : IO.FS.readFile _ _ = .ok _ _), ?_⟩
  unfold Recorded; cases ‹CommandExit›; simp_all [UInt32.toNat_ofNat', Nat.mod_eq_of_lt]

private theorem command_injective {c d : ExitClaim} (same : c.command = d.command) : c = d := by
  rcases c with ⟨⟨i, j⟩, src, p, exe, opts, input, dir, nonce⟩; rcases d with ⟨⟨k, l⟩, other, q, exe', opts', input', dir', nonce'⟩
  obtain ⟨rfl, rfl, bytes, rfl, rfl, argv, rfl, rfl⟩ := Command.mk.inj same; obtain ⟨rfl, rfl⟩ := Provider.argv_injective argv
  cases ByteArray.ext (by simpa [Function.comp_def] using congrArg (Array.map UInt8.ofNat) bytes); rfl

/-- Even when providers can produce the same argv, a single observed
receipt fixes the provider, ordered options, source and command nonce. -/
public theorem Recorded.unique {c d : ExitClaim} {n m code alt wire}
    (left : c.Recorded n code wire) (right : d.Recorded m alt wire) : c = d ∧ n = m ∧ code = alt := by
  obtain ⟨cmd, result, count⟩ := CommandExit.mk.inj (Except.ok.inj (left.1.symm.trans right.1))
  exact ⟨command_injective cmd, count, UInt32.toNat_inj.mp result⟩

/-- Relate the handoff read at helper entry to the command named by this claim.
The helper accepts decoded fields without checking canonical input text. -/
public def Supplied (c : ExitClaim) (s : World) : Prop :=
  ∃ wire u, IO.FS.readFile c.command.handoff s = .ok wire u ∧
    (Json.parse wire).bind fromJson? = .ok c.command

/-- Compact exit receipt emitted by the helper. A later read requires a
separate link to this write in the protected directory. -/
public def payload (c : ExitClaim) (reports : Nat) (code : UInt32) : String :=
  (toJson (⟨c.command, code.toNat, reports⟩ : CommandExit)).compress

private def launch (c : ExitClaim) (env : Array (String × Option String)) : IO.Process.SpawnArgs :=
  { stdin := .null, stdout := .piped, cmd := c.executable.toString,
    args := c.provider.argv c.options c.input, env, inheritEnv := false }

/-- Count the lines forwarded by the helper. A count does not authenticate
the JSONL contents reaching the supervisor. -/
public def forwarded (input : IO.FS.Handle) (output : IO.FS.Stream) : IO Nat :=
  forIn Lean.Loop.mk 0 fun _ n => do
    let line ← input.getLine
    if line.isEmpty then return .done n
    output.putStr line; output.flush; return .yield (n + 1)

/-- After consuming the decoded command, the helper spawns the selected
executable with its ordered arguments and waits for that same child. It
writes the child's status and forwarded count to a new receipt. This trace
does not assert that the manager joined the whole process group. -/
public def Issued (c : ExitClaim) (reports : Nat) (code : UInt32) (s t : World) : Prop :=
  ∃ wire u env child x y z out v a b file d e,
    IO.FS.readFile c.command.handoff s = .ok wire u ∧ (Json.parse wire).bind fromJson? = .ok c.command ∧
    IO.FS.removeFile c.command.handoff u = .ok () x ∧ IO.Process.spawn (launch c env) x = .ok child y ∧
    (liftM (Telemetry.markStarted c.directory c.nonce c.attempt c.command.source) : IO Unit) y = .ok () z ∧
    (liftM IO.getStdout : IO IO.FS.Stream) z = .ok out v ∧ forwarded child.stdout out v = .ok reports a ∧
    child.wait a = .ok code b ∧ IO.FS.Handle.mk c.command.receipt .writeNew b = .ok file d ∧
    file.putStr (c.payload reports code) d = .ok () e ∧ file.flush e = .ok () t

/-- The command file used by the helper. -/
public def handoff (c : ExitClaim) : String := c.command.handoff.toString

@[local spec high]
private theorem spec_forwarded_loop (input : IO.FS.Handle) (output : IO.FS.Stream)
    (post : Nat → World → Prop) (eposts : IO.Error → World → Prop) :
    Triple (forIn Lean.Loop.mk 0 fun _ __s => do
        let line ← input.getLine
        if line.isEmpty = true then pure (.done __s)
        else do output.putStr line; output.flush; pure (.yield (__s + 1)))
      (fun s => (∀ n s', forwarded input output s = .ok n s' → post n s') ∧
        (∀ e s', forwarded input output s = .error e s' → eposts e s'))
      post eposts := Hydra.WP.Spec.call_EIO (forwarded input output) post eposts

/-- Successful helper execution yields its spawn, wait and receipt-write trace. -/
public theorem issued {c : ExitClaim} {s t : World} (input : c.Supplied s) (done : execute c.handoff s = .ok () t) :
    ∃ reports code, c.Issued reports code s t := by
  obtain ⟨wire, u, raw, parsed⟩ := input; unfold execute at done; dsimp only at done
  rw [show ({ toString := c.handoff } : System.FilePath) = c.command.handoff by simp [handoff]] at done
  erw [EIO.bind_of_ok _ raw] at done; rw [parsed] at done; apply Triple.of_ok done; vcgen
  cases (by assumption : Except.ok c.command = Except.ok _); subst_vars
  exact ⟨_, _, wire, u, _, _, _, _, _, _, _, _, _, _, _, _, raw, parsed, ‹_›, ‹_›, BaseIO.toEIO_eq_ok.mpr ‹_›, BaseIO.toEIO_eq_ok.mpr ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩

/-- Relate the successful helper and supervisor observations. The protected
read must deliver this helper's receipt, and JSON decoding must preserve
that particular record. Neither fact follows from equal path names. -/
public theorem attributed {c d : ExitClaim} {s t u v : World} {reports code}
    (input : c.Supplied s) (done : execute c.handoff s = .ok () t)
    (delivery : ∀ n z, c.Issued n z s t →
      IO.FS.readFile (d.directory / s!"{d.nonce}.exit.json") u = .ok (c.payload n z) v)
    (codec : ∀ n z, c.Issued n z s t → c.Recorded n z (c.payload n z))
    (seen : d.observe reports u = .ok code v) :
    c = d ∧ c.Issued reports code s t := by
  obtain ⟨n, z, run⟩ := issued input done; obtain ⟨wire, read, accepted⟩ := recorded seen
  rw [delivery n z run] at read; cases read
  obtain ⟨same, rfl, rfl⟩ := (codec n z run).unique accepted; exact ⟨same, run⟩

/-- The supervisor's actual exit check, including the manager status. -/
public def completion (c : ExitClaim) (reports : Nat) (manager : UInt32) : IO (UInt32 × Option String) :=
  c.command.completion reports manager

/-- Only the manager's successful return can add the unit to a checked
command outcome. Even a positive reply needs a trusted execution boundary
to establish what physical activity the manager waited for. -/
public theorem completed {c d : ExitClaim} {s t u v : World} {reports code manager unit}
    (input : c.Supplied s) (done : execute c.handoff s = .ok () t)
    (delivery : ∀ n z, c.Issued n z s t →
      IO.FS.readFile (d.directory / s!"{d.nonce}.exit.json") u = .ok (c.payload n z) v)
    (codec : ∀ n z, c.Issued n z s t → c.Recorded n z (c.payload n z))
    (seen : d.completion reports manager u = .ok (code, unit) v) :
    c = d ∧ c.Issued reports code s t ∧ unit = if manager == 0 then some (commandUnit c.nonce) else none := by
  have ⟨hobs, hunit⟩ : d.observe reports u = .ok code v ∧ unit = if manager == 0 then some (commandUnit d.nonce) else none := by
    apply Triple.of_ok seen; unfold completion Command.completion; vcgen <;> (subst_vars; simp_all [observe, Command.unit, command])
  obtain ⟨rfl, issuedCommand⟩ := attributed input done delivery codec hobs
  exact ⟨rfl, issuedCommand, hunit⟩

/-- The actual capture callback returned a command result after attempting
to archive its manager observation. A return alone gives no archive receipt. -/
public def ArchiveObserved (c : ExitClaim) (reports : Nat) (manager : UInt32)
    (authority : Option JournalAuthority.Id) (code : UInt32) (unit : Option String) (s t : World) : Prop :=
  c.command.completeAndRetain reports manager authority s = .ok (code, unit) t

/-- Archiving can advance IO state. The callback still delivers exactly
the checked command exit and the unit chosen by the manager's status. -/
public theorem archived {c : ExitClaim} {reports manager authority code unit} {s t : World}
    (seen : c.ArchiveObserved reports manager authority code unit s t) :
    (∃ u, c.observe reports s = .ok code u) ∧ unit = if manager == 0 then some (commandUnit c.nonce) else none := by
  unfold ArchiveObserved Command.completeAndRetain Command.completion at seen
  apply Triple.of_ok seen; vcgen; all_goals (subst_vars; simp_all [observe, Command.unit, command])

/-- An independently checked recording of this command identifies the
same unit as the successful completion callback. Sampling is optional and
does not authorize settlement. -/
public theorem measured {c : ExitClaim} {reports code unit u v}
    {target : PhaseTelemetry.Target} {wire envelope recording readings}
    (identity : target.execution.id = c.nonce) (attempt : target.execution.attempt = c.attempt)
    (seen : c.completion reports 0 u = .ok (code, unit) v)
    (sample : Telemetry.checked target wire envelope = some (recording, readings)) :
    ∃ name, unit = some name ∧ (envelope.getObjValAs? String "unit").toOption = some name ∧
      recording.profile.execution.authority = target.execution.authority ∧
      recording.profile.execution.attempt = s!"{c.attempt.invocation}/{c.attempt.number}" ∧
      recording.profile.execution.occurrence = c.nonce := by
  have hunit : unit = some (commandUnit c.nonce) := by apply Triple.of_ok seen; unfold completion Command.completion; vcgen; simp_all [Command.unit, command]
  obtain ⟨_, name, _, accepted⟩ := Telemetry.checked_binding sample; have source := (PhaseTelemetry.Target.identity accepted).1
  rw [identity] at name; rw [source]; exact ⟨commandUnit c.nonce, hunit, name, rfl, by rw [← attempt]; rfl, identity⟩

end
end ExitClaim
end ExitClaimSection

/-! The detached callback checks an existing begin in the same protected
journal as the service handle. A matching source does not reveal whether a
producer or prelaunch refusal won. After a miss, the detached owner
checks the decision again at the protected begin. -/

namespace Detached

open Journal Hydra.WP Std.WP

set_option experimental.vcgen true

variable {authority : Authority} {id : JournalAuthority.Id}
  {handle : SQLiteJournal.Protected id} {o s t u v : World}
  {attempt : Attempt} {page : Page ByteArray ByteArray ByteArray}

open DerivationPublication in
/-- Even a returned rejection for a selected positive follows a verified
publication of that exact report. The underlying append receives the
original bytes and position and determines the entire verdict. -/
public theorem beforeAppend_selected {config : DerivationPublication.Config} {cap : Option Nat}
    {store : Store ByteArray ByteArray ByteArray} {attempt ordinal bytes report raw verdict} {s t : World}
    (decoded : IetsJournal.decodeReport bytes = .ok (report, raw))
    (positive : report.result.isOk = true)
    (selected : config.selections.any (·.name == report.name) = true)
    (done : (beforeAppend config cap store).append attempt ordinal bytes s = .ok verdict t) :
    ∃ u, publish config report s = .ok .verified u ∧ store.append attempt ordinal bytes u = .ok verdict t := by
  unfold beforeAppend at done; dsimp only at done; apply Triple.of_ok done; vcgen
  all_goals (rw [decoded] at *; simp_all)

private theorem openProtected_store
    (opened : SQLiteJournal.openProtected authority.sqlite authority.database id o = .ok handle s) :
    handle.store.reader.readPage = SQLiteJournal.readPage authority.sqlite authority.database (some id) false ∧
    handle.store.begin = SQLiteJournal.beginAttempt authority.sqlite authority.database (some id) := by
  apply Triple.of_ok opened; unfold SQLiteJournal.openProtected SQLiteJournal.openAt SQLiteJournal.Protected
  vcgen; all_goals (subst_vars; unfold SQLiteJournal.Protected.store; rw [JournalAuthority.Box.get_wrap])

private theorem lookup
    (opened : SQLiteJournal.openProtected authority.sqlite authority.database id o = .ok handle s)
    (read : handle.store.reader.readPage attempt 0 1 u = .ok (.page page) v) :
    SQLiteJournal.readBeginSource authority.sqlite authority.database (some id) attempt u = .ok (some page.source) v := by
  rw [(openProtected_store opened).1] at read; unfold SQLiteJournal.readBeginSource
  rw [EIO.bind_of_ok _ read]; exact Triple.ok_of (by vcgen)

private theorem operation_roundtrip (op : ByteArray) :
    ByteArray.mk ((op.data.map UInt8.toNat).map UInt8.ofNat) = op := by cases op; simp [Array.map_map, Function.comp_def]

/-- A hit on the begin lookup decides replay or conflict using the
entire profile binding and operation token. The call returns at the
lookup's final state, without submitting a new capture. -/
public theorem Authority.retained {nonce : String}
    (opened : SQLiteJournal.openProtected authority.sqlite authority.database id o = .ok handle s)
    (generated : freshNonce t = .ok nonce u)
    (read : handle.store.reader.readPage attempt 0 1 u = .ok (.page page) v)
    (publication : Option DerivationPublication.Config)
    (telemetry : Option Telemetry.Config) (staging : Array InputStaging.Route) (cap : Option Nat)
    (operation : ByteArray) (profile : Profiles.Profile) (exe : String) :
    authority.start publication (some id) telemetry staging cap attempt profile exe operation t =
      .ok (if page.source == Profiles.journalBinding (profile.binding exe) (some operation)
        then .replayed else .conflict) v := by
  unfold Authority.start startWith
  simp only [Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rw [EIO.bind_of_ok _ generated, EIO.bind_of_ok _ (lookup opened read)]
  simp only [Handoff.source, operation_roundtrip]; exact Triple.ok_of (by vcgen)

/-- With two well-formed tokens, replay of a retained attributed binding
identifies both the operation and the configured profile bytes. -/
public theorem Authority.replayed_iff {nonce : String} {binding token operation : ByteArray}
    (opened : SQLiteJournal.openProtected authority.sqlite authority.database id o = .ok handle s)
    (generated : freshNonce t = .ok nonce u)
    (read : handle.store.reader.readPage attempt 0 1 u = .ok (.page page) v)
    (bound : page.source = Profiles.journalBinding binding (some token))
    (original : Profiles.validOperation token) (valid : Profiles.validOperation operation)
    (publication : Option DerivationPublication.Config)
    (telemetry : Option Telemetry.Config) (staging : Array InputStaging.Route) (cap : Option Nat)
    (profile : Profiles.Profile) (exe : String) :
    authority.start publication (some id) telemetry staging cap attempt profile exe operation t =
      .ok .replayed v ↔ binding = profile.binding exe ∧ token = operation := by
  rw [Authority.retained opened generated read, bound]
  constructor
  · intro hit; split at hit
    · exact Profiles.journalBinding_attributed_eq original valid (eq_of_beq ‹_›)
    · cases hit
  · rintro ⟨rfl, rfl⟩; simp

section Owner

open Lean

variable {c : Authority} {file wire : String} {got : Attempt} {profile : Profiles.Profile} {exe : String} {op : ByteArray}
  {result : Profiles.CaptureResult}

/-- Decode the file actually read by the capture owner against the protected
request. Transmission of these bytes from the service is a separate premise. -/
public def Authority.Supplied (c : Authority) (id : JournalAuthority.Id) (file wire : String)
    (attempt : Attempt) (profile : Profiles.Profile) (exe : String) (op : ByteArray) (s : World) : Prop :=
  ∃ u nonce publication telemetry staging cap,
    IO.FS.readFile ⟨file⟩ s = .ok wire u ∧
    (Json.parse wire).bind fromJson? = .ok (⟨c, attempt.invocation, attempt.number, profile,
      exe, op.data.map UInt8.toNat, nonce, publication, some id.val, telemetry, staging, cap⟩ : Handoff)

private abbrev Observer := Option (Task (Except IO.Error Unit))

/-- A failed begin, conflict or replay ends this capture before the backend.
Only creation allows the run to continue. -/
@[expose] public def Permits (decision : Except IO.Error BeginResult) (result : Profiles.CaptureResult) : Prop :=
  match decision with
  | .error e => result = .error (.beginFailed e)
  | .ok .replayed => result = .ok .existing
  | .ok .conflict => result = .error .beginConflict
  | .ok .created => True

private def cleanup (observer : IO.Ref Observer) : BaseIO Unit := do
  if let some task ← observer.get then IO.cancel task

private def acknowledging (begin : IO BeginResult) (publish : BeginResult → IO Unit) : IO BeginResult := do
  let result ← begin
  try publish result catch error =>
    discard (IO.eprintln s!"unable to acknowledge managed capture: {error}").toBaseIO
  return result

/-- After a noncreating begin the remaining effects are those of the
best-effort acknowledgement and observer cleanup for this same handoff. -/
public def Stopped (wire : String) (begin : IO BeginResult) (s t : World) : Prop :=
  ∃ request : Handoff, (Json.parse wire).bind fromJson? = .ok request ∧
    let observer := IO.mkRef (none : Observer) s
    let reply := (acknowledging begin (request.acknowledge wire)).toBaseIO observer.state
    (cleanup observer.val reply.state).state = t

private theorem seal_trace {Event Outcome : Type} {store : Store ByteArray ByteArray ByteArray} {src n}
    {outcome : Outcome} {run : (Event → IO Unit) → IO Outcome} {encode : Event → ByteArray}
    {marker : Outcome → Option ByteArray}
    (ok : (Capture.runStream store attempt src run encode marker s).val = .ok (.sealed n outcome)) :
    ∃ bytes a b receipt, marker outcome = some bytes ∧
      store.seal attempt ⟨n, bytes⟩ a = .ok receipt b ∧ (receipt = .sealed ∨ receipt = .replayed) := by
  apply Triple.of_BaseIO (show Capture.runStream store attempt src run encode marker s =
      .mk (.ok (.sealed n outcome)) (Capture.runStream store attempt src run encode marker s).state from by
    cases h : Capture.runStream store attempt src run encode marker s; simp_all)
  unfold Capture.runStream; vcgen <;> grind

/-- The capture result hides the optional unit. Keep both possibilities
when identifying the acknowledged bytes at the protected store. -/
public def Acknowledged (store : Store ByteArray ByteArray ByteArray)
    (attempt : Attempt) (src : ByteArray) (n : Nat) (outcome : Except Iets.RunError Unit) : Prop :=
  ∃ marker bytes a b receipt, IetsJournal.observeTerminal outcome = some marker ∧
    (bytes = marker ∨ ∃ unit, IetsJournal.encodeJoined attempt src unit marker = some bytes) ∧
    store.seal attempt ⟨n, bytes⟩ a = .ok receipt b ∧ (receipt = .sealed ∨ receipt = .replayed)

private theorem capture_seal {cfg : Configuration} {store : Store ByteArray ByteArray ByteArray}
    {src args telemetry provider prepare identity n outcome}
    (ok : (capture cfg store attempt src exe args telemetry provider prepare identity s).val = .ok (.sealed n outcome)) :
    Acknowledged store attempt src n outcome := by
  unfold capture Capture.run at ok; simp only [BaseIO.bind_eq] at ok
  generalize h : Capture.runStream store attempt src _ _ _ _ = answer at ok
  generalize (ST.Ref.get (_ : IO.Ref Observer) : BaseIO Observer) _ = task at ok
  rcases answer with ⟨(_ | (_ | ⟨_, value, unit⟩ | _)), _⟩ <;> rcases task with ⟨(_ | _), _⟩ <;>
    simp only [BaseIO.bind_eq, BaseIO.pure_eq] at ok <;> cases ok
  all_goals
    obtain ⟨bytes, a, b, receipt, marked, ack, accepted⟩ := seal_trace (congrArg ST.Out.val h); dsimp only at marked
    cases logical : IetsJournal.observeTerminal outcome with
    | none => rw [logical] at marked; cases marked
    | some marker => rw [logical] at marked; refine ⟨marker, bytes, a, b, receipt, logical, ?_, ack, accepted⟩; cases unit with
      | none => cases marked; exact .inl rfl | some name => exact .inr ⟨name, marked⟩

private theorem onAppend_preserves (j : Store ByteArray ByteArray ByteArray)
    (publication : Option DerivationPublication.Config) (key : String) :
    (publication.elim j fun p => DerivationPublication.onAppend p key j).begin = j.begin ∧
    (publication.elim j fun p => DerivationPublication.onAppend p key j).seal = j.seal := by
  cases publication with | none => exact ⟨rfl, rfl⟩ | some p => dsimp only [Option.elim]; unfold DerivationPublication.onAppend; split <;> exact ⟨rfl, rfl⟩

private theorem acknowledged_at {j : Store ByteArray ByteArray ByteArray} {key : String}
    {publication : Option DerivationPublication.Config} {cap : Option Nat} {src n outcome}
    {wrapped : Store ByteArray ByteArray ByteArray}
    (same : wrapped.seal = (SQLiteJournal.withAdmission c.sqlite c.database (some id) cap
      (publication.elim j fun p => DerivationPublication.onAppend p key j)).seal)
    (accepted : Acknowledged wrapped attempt src n outcome) : Acknowledged j attempt src n outcome := by
  obtain ⟨marker, bytes, a, b, receipt, observed, encoded, sealed, good⟩ := accepted
  have preserve := (onAppend_preserves j publication key).2; rw [same] at sealed
  cases cap with
  | none => simp only [SQLiteJournal.withAdmission, preserve] at sealed; exact ⟨marker, bytes, a, b, receipt, observed, encoded, sealed, good⟩
  | some limit =>
    apply Triple.of_ok sealed; unfold SQLiteJournal.withAdmission SQLiteJournal.admit; rw [preserve]; vcgen
    · rcases good with rfl | rfl <;> contradiction
    · subst_vars; exact ⟨marker, bytes, _, _, _, observed, encoded, by assumption, good⟩

private theorem captured {cfg : Configuration} {store : Store ByteArray ByteArray ByteArray}
    {src args telemetry provider prepare identity}
    (run : capture cfg store attempt src exe args telemetry provider prepare identity s = .mk result t) :
    let observer := IO.mkRef (none : Observer) s
    let reply := (store.begin attempt src).toBaseIO observer.state
    Permits reply.val result ∧ (reply.val ≠ .ok .created → (cleanup observer.val reply.state).state = t) := by
  have a := congrArg ST.Out.val run; have b := congrArg ST.Out.state run
  dsimp only at a b ⊢; rw [← a, ← b]; unfold capture Capture.run Capture.runStream; simp only [BaseIO.bind_eq]
  generalize (store.begin attempt src).toBaseIO (IO.mkRef (none : Observer) s).state = answer
  rcases answer with ⟨(_ | (_ | _ | _)), u⟩
  case ok.created => exact ⟨True.intro, fun h => (h rfl).elim⟩
  all_goals
    simp only [Permits, BaseIO.pure_eq, cleanup, BaseIO.bind_eq]
    cases ((ST.Ref.get (IO.mkRef (none : Observer) s).val : BaseIO Observer) u).val with
    | none => dsimp only; simp only [BaseIO.pure_eq]; exact ⟨rfl, fun _ => trivial⟩
    | some _ => dsimp only; rw [BaseIO.bind_eq, BaseIO.pure_eq]; exact ⟨rfl, fun _ => rfl⟩

private theorem acknowledge_val (begin : IO BeginResult) (publish : BeginResult → IO Unit) (q : World) :
    ((acknowledging begin publish).toBaseIO q).val = (begin.toBaseIO q).val := by
  have ht : Triple (acknowledging begin publish) (fun s => s = q)
      (fun r _ => Except.ok r = (begin.toBaseIO q).val) (fun e _ => Except.error e = (begin.toBaseIO q).val) := by
    unfold acknowledging; vcgen
    all_goals first | rw [EIO.toBaseIO_eq_ok.mpr ‹_›] | rw [EIO.toBaseIO_eq_error.mpr ‹_›]
  have hwp := ht.le_wp q rfl; rw [EIO.wp_apply_eq] at hwp
  cases ha : acknowledging begin publish q with
  | ok r u => rw [ha] at hwp; rw [EIO.toBaseIO_eq_ok.mpr ha]; exact hwp
  | error e u => rw [ha] at hwp; rw [EIO.toBaseIO_eq_error.mpr ha]; exact hwp

private theorem owner
    (fileRead : c.Supplied id file wire attempt profile exe op s) (done : execute file s = .ok (got, result) t) :
    got = attempt ∧ ∃ w x handle y,
      IO.FS.removeFile ⟨file⟩ w = .ok () x ∧ SQLiteJournal.openProtected c.sqlite c.database id x = .ok handle y ∧
      let begin := handle.store.begin attempt (Profiles.journalBinding (profile.binding exe) (some op))
      let decision := (begin.toBaseIO (IO.mkRef (none : Option (Task (Except IO.Error Unit))) y).state).val
      Permits decision result ∧ (decision ≠ .ok .created → Stopped wire begin y t) ∧
      ∀ n outcome, result = .ok (.sealed n outcome) →
        Acknowledged handle.store attempt (Profiles.journalBinding (profile.binding exe) (some op)) n outcome := by
  generalize hresEq : result = resultOut; subst result; generalize hidEq : id = idParam; subst id
  obtain ⟨u, nonce, publication, telemetry, staging, cap, read, decoded⟩ := fileRead
  have parsed : JournalAuthority.parse idParam.val = .ok idParam := by simp [JournalAuthority.parse, idParam.property]
  unfold execute at done
  rw [EIO.bind_of_ok _ read, decoded, EIO.bind_of_ok _ (by rw [IO.ofExcept_ok_eq (ε := String), EIO.pure_eq])] at done
  simp only [parsed] at done; apply Triple.of_ok done; vcgen
  · cases (by assumption : (_, _) = (got, resultOut)); rfl
  · cases (by assumption : (_, _) = (got, resultOut)); cases (by assumption : Except.ok idParam = Except.ok _); subst_vars
    have h := captured (by assumption)
    unfold Handoff.source Handoff.attempt at h; dsimp only at h
    simp only [operation_roundtrip, (onAppend_preserves _ publication _).1] at h; erw [acknowledge_val] at h
    refine ⟨_, _, _, _, ‹_›, ‹_›, h.1, fun missed => ⟨_, decoded, h.2 missed⟩, ?_⟩
    rintro n outcome rfl
    have ack := capture_seal (congrArg ST.Out.val (by assumption))
    unfold Handoff.source Handoff.attempt at ack; dsimp only at ack; simp only [operation_roundtrip] at ack
    exact acknowledged_at (c := c) (id := idParam) (publication := publication) (key := profile.key) (cap := cap) rfl ack

/-- The protected owner consumes the supplied file and uses the selected
database for this attempt and the full attributed binding. On replay,
conflict or error the IO state is exactly the one after handling the begin
and closing out the observer, even if acknowledgement failed. -/
public theorem Authority.admission
    (fileRead : c.Supplied id file wire attempt profile exe op s) (done : execute file s = .ok (got, result) t) :
    got = attempt ∧ ∃ w x handle y,
      IO.FS.removeFile ⟨file⟩ w = .ok () x ∧ SQLiteJournal.openProtected c.sqlite c.database id x = .ok handle y ∧
      let begin := handle.store.begin attempt (Profiles.journalBinding (profile.binding exe) (some op))
      let decision := (begin.toBaseIO (IO.mkRef (none : Option (Task (Except IO.Error Unit))) y).state).val
      Permits decision result ∧ (decision ≠ .ok .created → Stopped wire begin y t) := by
  obtain ⟨key, w, x, h, y, removed, opened, permits, stopped, _⟩ := owner fileRead done
  exact ⟨key, w, x, h, y, removed, opened, permits, stopped⟩

/-- A returned seal requires creation and an accepted terminal write on
the very same protected handle. An existing seal can answer the write.
The caller must establish journal continuity between the two transactions. -/
public theorem Authority.seal_acknowledged {n outcome}
    (fileRead : c.Supplied id file wire attempt profile exe op s)
    (done : execute file s = .ok (got, .ok (.sealed n outcome)) t) :
    got = attempt ∧ ∃ x handle y z,
      SQLiteJournal.openProtected c.sqlite c.database id x = .ok handle y ∧
      handle.store.begin attempt (Profiles.journalBinding (profile.binding exe) (some op))
        (IO.mkRef (none : Option (Task (Except IO.Error Unit))) y).state = .ok .created z ∧
      Acknowledged handle.store attempt (Profiles.journalBinding (profile.binding exe) (some op)) n outcome := by
  obtain ⟨eq, _, x, h, y, _, opened, allowed, _, accepted⟩ := owner fileRead done; refine ⟨eq, x, h, y, ?_⟩
  cases hbeg : h.store.begin attempt (Profiles.journalBinding (profile.binding exe) (some op))
      (IO.mkRef (none : Option (Task (Except IO.Error Unit))) y).state with
  | error e z => rw [EIO.toBaseIO_eq_error.mpr hbeg] at allowed; simp [Permits] at allowed
  | ok decision z => rw [EIO.toBaseIO_eq_ok.mpr hbeg] at allowed; cases decision <;> simp [Permits] at allowed; exact ⟨z, opened, rfl, accepted _ _ rfl⟩

/-- A sealed capture needs a fresh protected begin. It does not by itself
establish a successful launch, a manager join or a charge release. -/
public theorem Authority.sealed {n outcome}
    (fileRead : c.Supplied id file wire attempt profile exe op s)
    (done : execute file s = .ok (got, .ok (.sealed n outcome)) t) :
    got = attempt ∧ ∃ x handle y z,
      SQLiteJournal.openProtected c.sqlite c.database id x = .ok handle y ∧
      handle.store.begin attempt (Profiles.journalBinding (profile.binding exe) (some op))
        (IO.mkRef (none : Option (Task (Except IO.Error Unit))) y).state = .ok .created z := by
  obtain ⟨eq, x, h, y, z, opened, begin, _⟩ := Authority.seal_acknowledged fileRead done
  exact ⟨eq, x, h, y, z, opened, begin⟩

/-- Physical premise for the protected SQLite writer. Project the committed
begin and prelaunch requests at this attempt, in transaction order, to
their source bytes. The insert changes a row precisely on an empty prefix.
Neither the read-only probe nor the order of service submissions fixes this
prefix. -/
public def Authority.ReplyAt (c : Authority) (id : JournalAuthority.Id)
    (attempt : Attempt) (src : ByteArray) (y : World) (prior : List ByteArray) : Prop :=
  let receipt := match prior with
    | [] => "created"
    | first :: _ => if first == src then "replayed" else "conflict"
  ∃ z, JournalAuthority.SQLite.transaction c.sqlite c.database (some id)
    (SQLiteJournal.beginSql attempt src) (write := true) (readOnly := false)
    (IO.mkRef (none : Observer) y).state = .ok receipt z

private theorem beginAttempt_of_reply {src : ByteArray} {y : World} {prior : List ByteArray}
    (reply : c.ReplyAt id attempt src y prior) :
    ∃ z, SQLiteJournal.beginAttempt c.sqlite c.database (some id) attempt src
      (IO.mkRef (none : Observer) y).state =
      .ok (match prior with | [] => .created | first :: _ => if first == src then .replayed else .conflict) z := by
  obtain ⟨z, receipt⟩ := reply; refine ⟨z, Triple.ok_of ?_⟩; unfold SQLiteJournal.beginAttempt; vcgen; all_goals grind

/-- Extract the actual protected begin after file consumption. If SQLite
answers from any nonempty prefix, the owner stops at acknowledgement and
cleanup. The first source determines the response even if this owner was
submitted before the winning transaction. -/
public theorem Authority.after_binding
    (fileRead : c.Supplied id file wire attempt profile exe op s) (done : execute file s = .ok (got, result) t) :
    got = attempt ∧ ∃ w x h y,
      IO.FS.removeFile ⟨file⟩ w = .ok () x ∧ SQLiteJournal.openProtected c.sqlite c.database id x = .ok h y ∧
      let src := Profiles.journalBinding (profile.binding exe) (some op)
      ∀ first rest, c.ReplyAt id attempt src y (first :: rest) →
        result = (if first == src then .ok .existing else .error .beginConflict) ∧
        Stopped wire (h.store.begin attempt src) y t := by
  obtain ⟨key, w, x, h, y, removed, opened, permitted, stop⟩ := Authority.admission fileRead done; refine ⟨key, w, x, h, y, removed, opened, ?_⟩
  intro src first rest reply; change Permits (((h.store.begin attempt src).toBaseIO (IO.mkRef (none : Observer) y).state).val) result at permitted
  obtain ⟨z, hbegin⟩ := beginAttempt_of_reply reply; rw [← (openProtected_store opened).2] at hbegin
  have decision : ((h.store.begin attempt src).toBaseIO (IO.mkRef (none : Observer) y).state).val =
      .ok (if first == src then .replayed else .conflict) := by rw [EIO.toBaseIO_eq_ok.mpr hbegin]
  rw [decision] at permitted; refine ⟨?_, stop (by rw [decision]; split <;> simp)⟩
  split <;> rename_i test <;> simp [Permits, test] at permitted <;> exact permitted

/-- Two completed owners of the same request. Place the actual transactions
at distinct positions of one retained history for this attempt. At least
one stops before running the backend, independently of listener order.
The history may also include prelaunch or an unrelated earlier source. -/
public theorem Authority.two_owners
    {file' wire' : String} {got' : Attempt} {result' : Profiles.CaptureResult}
    (left : c.Supplied id file wire attempt profile exe op s)
    (right : c.Supplied id file' wire' attempt profile exe op u)
    (done : execute file s = .ok (got, result) t) (done' : execute file' u = .ok (got', result') v) :
    got = attempt ∧ got' = attempt ∧ ∃ x h y x' h' y',
      SQLiteJournal.openProtected c.sqlite c.database id x = .ok h y ∧
      SQLiteJournal.openProtected c.sqlite c.database id x' = .ok h' y' ∧
      let src := Profiles.journalBinding (profile.binding exe) (some op)
      ∀ (log : List ByteArray) (i j : Nat), i ≠ j →
        log[i]? = some src → log[j]? = some src →
        c.ReplyAt id attempt src y (log.take i) → c.ReplyAt id attempt src y' (log.take j) →
        let answer : Profiles.CaptureResult :=
          if log.head? == some src then .ok .existing else .error .beginConflict
        (result = answer ∧ Stopped wire (h.store.begin attempt src) y t) ∨
        (result' = answer ∧ Stopped wire' (h'.store.begin attempt src) y' v) := by
  obtain ⟨key, _, x, h, y, _, opened, a⟩ := Authority.after_binding left done
  obtain ⟨key', _, x', h', y', _, opened', b⟩ := Authority.after_binding right done'
  refine ⟨key, key', x, h, y, x', h', y', opened, opened', fun log i j distinct _ _ first second => ?_⟩
  cases log with
  | nil => simp at *
  | cons original rest =>
    cases i with
    | succ i => exact .inl (a original (rest.take i) first)
    | zero => cases j with | zero => exact (distinct rfl).elim | succ j => exact .inr (b original (rest.take j) second)

/-- With both begin transactions in one protected order, the sealed owner
must occupy the first position. A different valid operation on the same
attempt conflicts even if it arrived first at the service. -/
public theorem Authority.sealed_competitor {n outcome} {other : Profiles.Profile} {token : ByteArray}
    {file' wire' exe' : String} {got' : Attempt}
    (left : c.Supplied id file wire attempt profile exe op s)
    (right : c.Supplied id file' wire' attempt other exe' token u)
    (valid : Profiles.validOperation op) (valid' : Profiles.validOperation token) (changed : op ≠ token)
    (done : execute file s = .ok (got, .ok (.sealed n outcome)) t) (done' : execute file' u = .ok (got', result) v) :
    got = attempt ∧ got' = attempt ∧ ∃ x h y x' h' y',
      SQLiteJournal.openProtected c.sqlite c.database id x = .ok h y ∧
      SQLiteJournal.openProtected c.sqlite c.database id x' = .ok h' y' ∧
      let src := Profiles.journalBinding (profile.binding exe) (some op)
      let alternate := Profiles.journalBinding (other.binding exe') (some token)
      Acknowledged h.store attempt src n outcome ∧
      ∀ (log : List ByteArray) (i j : Nat), i ≠ j →
        log[i]? = some src → log[j]? = some alternate →
        c.ReplyAt id attempt src y (log.take i) → c.ReplyAt id attempt alternate y' (log.take j) →
        i = 0 ∧ result = .error .beginConflict ∧ Stopped wire' (h'.store.begin attempt alternate) y' v := by
  obtain ⟨key, x, h, y, z, opened, created, ack⟩ := Authority.seal_acknowledged left done
  obtain ⟨key', _, x', h', y', _, opened', later⟩ := Authority.after_binding right done'
  refine ⟨key, key', x, h, y, x', h', y', opened, opened', ack, fun log i j distinct atI _ first second => ?_⟩
  cases log with
  | nil => simp at atI
  | cons head rest =>
    cases i with
    | succ i =>
      obtain ⟨_, hbegin⟩ := beginAttempt_of_reply first
      rw [← (openProtected_store opened).2, created] at hbegin; dsimp only [List.take] at hbegin
      split at hbegin <;> cases hbegin
    | zero =>
      cases j with
      | zero => exact (distinct rfl).elim
      | succ j =>
        have same : head = Profiles.journalBinding (profile.binding exe) (some op) := Option.some.inj atI; subst head
        obtain ⟨answer, stopped⟩ := later _ (rest.take j) second
        refine ⟨rfl, ?_, stopped⟩; rw [answer, ite_eq_right]
        exact fun equal => changed (Profiles.journalBinding_attributed_eq valid valid' (eq_of_beq equal)).2

end Owner
end Detached
end Hydra.Evaluator.ManagedIets
