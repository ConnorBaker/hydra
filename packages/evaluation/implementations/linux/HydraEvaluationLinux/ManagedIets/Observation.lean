module

public import HydraEvaluationLinux.ManagedIets
import all HydraEvaluationLinux.ManagedIets
import all HydraEvaluation.ManagedIets.Descriptor
import all HydraEvaluation.PhaseTelemetry
import HydraFoundation.EST
import all Init.System.ST
import all Init.System.IO

namespace Hydra.Evaluator.ManagedIets

open Lean Journal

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
public def observe (c : ExitClaim) (reports : Nat) : IO UInt32 :=
  c.command.observe reports

/-- Both the decoded fields and the compact JSON must match. -/
public def Recorded (c : ExitClaim) (reports : Nat) (code : UInt32) (wire : String) : Prop :=
  let record : CommandExit := ⟨c.command, code.toNat, reports⟩
  (Json.parse wire).bind fromJson? = .ok record ∧ (toJson record).compress = wire

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem eq_command {x y : Command} (same : (x == y) = true) : x = y := by
  cases x; cases y
  change (_ && _) = true at same
  simp at same
  obtain ⟨rfl, rfl, rfl, eq, rfl, rfl, rfl, rfl⟩ := same
  rename_i provider _ _ _ _ rival
  cases provider <;> cases rival <;> first | rfl | cases eq

/-- Acceptance identifies an actual file read, its canonical encoding, the
full command, local report count and untruncated command exit code. -/
public theorem recorded {c : ExitClaim} {reports code} {s t : Token}
    (ok : c.observe reports s = .ok code t) :
    ∃ wire, IO.FS.readFile (c.directory / s!"{c.nonce}.exit.json") s = .ok wire t ∧
      c.Recorded reports code wire := by
  unfold observe Command.observe at ok
  obtain ⟨wire, u, file, ok⟩ := EST.bind_ok.mp ok
  cases parsed : (Json.parse wire).bind (fromJson? (α := CommandExit)) <;> rw [parsed] at ok
  · cases ok
  rename_i record
  change ((if _ then _ else _) : IO UInt32) u = _ at ok
  split at ok
  · rename_i valid
    cases ok
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at valid
    obtain ⟨⟨⟨cmd, count⟩, bound⟩, canonical⟩ := valid
    refine ⟨wire, file, ?_⟩
    unfold Recorded
    change (_ ∧ _)
    rw [show record.exitCode.toUInt32.toNat = record.exitCode from UInt32.toNat_ofNat_of_lt bound,
      ← count, ← eq_command cmd]
    exact ⟨parsed, canonical⟩
  · cases ok

private theorem command_injective {c d : ExitClaim} (same : c.command = d.command) : c = d := by
  rcases c with ⟨⟨i, j⟩, src, p, exe, opts, input, dir, nonce⟩
  rcases d with ⟨⟨k, l⟩, other, q, exe', opts', input', dir', nonce'⟩
  obtain ⟨rfl, rfl, bytes, rfl, rfl, argv, rfl, rfl⟩ := Command.mk.inj same
  obtain ⟨rfl, rfl⟩ := Provider.argv_injective argv
  have source : src = other := by
    apply ByteArray.ext
    simpa [Function.comp_def] using congrArg (Array.map UInt8.ofNat) bytes
  cases source
  rfl

/-- Even when providers can produce the same argv, a single observed
receipt fixes the provider, ordered options, source and command nonce. -/
public theorem Recorded.unique {c d : ExitClaim} {n m code alt wire}
    (left : c.Recorded n code wire) (right : d.Recorded m alt wire) :
    c = d ∧ n = m ∧ code = alt := by
  obtain ⟨cmd, result, count⟩ := CommandExit.mk.inj (Except.ok.inj (left.1.symm.trans right.1))
  exact ⟨command_injective cmd, count, UInt32.toNat_inj.mp result⟩

/-- Relate the handoff read at helper entry to the command named by this claim.
The helper accepts decoded fields without checking canonical input text. -/
public def Supplied (c : ExitClaim) (s : Token) : Prop :=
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
    output.putStr line
    output.flush
    return .yield (n + 1)

/-- After consuming the decoded command, the helper spawns the selected
executable with its ordered arguments and waits for that same child. It
writes the child's status and forwarded count to a new receipt. This trace
does not assert that the manager joined the whole process group. -/
public def Issued (c : ExitClaim) (reports : Nat) (code : UInt32) (s t : Token) : Prop :=
  ∃ wire u env child x y z out v a b file d e,
    IO.FS.readFile c.command.handoff s = .ok wire u ∧
    (Json.parse wire).bind fromJson? = .ok c.command ∧
    IO.FS.removeFile c.command.handoff u = .ok () x ∧
    IO.Process.spawn (launch c env) x = .ok child y ∧
    (liftM (Telemetry.markStarted c.directory c.nonce c.attempt c.command.source) : IO Unit) y = .ok () z ∧
    (liftM IO.getStdout : IO IO.FS.Stream) z = .ok out v ∧
    forwarded child.stdout out v = .ok reports a ∧
    child.wait a = .ok code b ∧
    IO.FS.Handle.mk c.command.receipt .writeNew b = .ok file d ∧
    file.putStr (c.payload reports code) d = .ok () e ∧
    file.flush e = .ok () t

/-- The command file used by the helper. -/
public def handoff (c : ExitClaim) : String := c.command.handoff.toString

/-- Successful helper execution yields its spawn, wait and receipt-write trace. -/
public theorem issued {c : ExitClaim} {s t : Token} (input : c.Supplied s)
    (done : execute c.handoff s = .ok () t) :
    ∃ reports code, c.Issued reports code s t := by
  obtain ⟨wire, u, raw, parsed⟩ := input
  unfold execute at done
  erw [Hydra.EST.bind_of_ok _ raw] at done
  erw [parsed] at done
  obtain ⟨cmd, v, ok, checks⟩ := Hydra.EST.bind_ok.mp done
  cases ok
  split at checks
  case isFalse => cases checks
  obtain ⟨⟨⟩, w, removed, run⟩ := Hydra.EST.bind_ok.mp checks
  obtain ⟨child, x, launched, aux⟩ := Hydra.EST.bind_ok.mp run
  obtain ⟨⟨⟩, y, marked, aux⟩ := Hydra.EST.bind_ok.mp aux
  obtain ⟨out, z, stdout, aux⟩ := Hydra.EST.bind_ok.mp aux
  obtain ⟨n, a, pump, aux⟩ := Hydra.EST.bind_ok.mp aux
  obtain ⟨code, b, waited, aux⟩ := Hydra.EST.bind_ok.mp aux
  obtain ⟨receipt, d, opened, aux⟩ := Hydra.EST.bind_ok.mp aux
  obtain ⟨⟨⟩, e, wrote, flushed⟩ := Hydra.EST.bind_ok.mp aux
  exact ⟨n, code, wire, u, _, child, w, x, y, out, z, a, b, receipt, d, e,
    raw, parsed, removed, launched, marked, stdout, pump, waited, opened, wrote, flushed⟩

/-- Relate the successful helper and supervisor observations. The protected
read must deliver this helper's receipt, and JSON decoding must preserve
that particular record. Neither fact follows from equal path names. -/
public theorem attributed {c d : ExitClaim} {s t u v : Token} {reports code}
    (input : c.Supplied s)
    (done : execute c.handoff s = .ok () t)
    (delivery : ∀ n z, c.Issued n z s t →
      IO.FS.readFile (d.directory / s!"{d.nonce}.exit.json") u = .ok (c.payload n z) v)
    (codec : ∀ n z, c.Issued n z s t → c.Recorded n z (c.payload n z))
    (seen : d.observe reports u = .ok code v) :
    c = d ∧ c.Issued reports code s t := by
  obtain ⟨n, z, run⟩ := issued input done
  obtain ⟨wire, read, accepted⟩ := recorded seen
  rw [delivery n z run] at read
  cases read
  obtain ⟨same, rfl, rfl⟩ := (codec n z run).unique accepted
  exact ⟨same, run⟩

/-- The supervisor's actual exit check, including the manager status. -/
public def completion (c : ExitClaim) (reports : Nat) (manager : UInt32) : IO (UInt32 × Option String) :=
  c.command.completion reports manager

/-- Only the manager's successful return can add the unit to a checked
command outcome. Even a positive reply needs a trusted execution boundary
to establish what physical activity the manager waited for. -/
public theorem completed {c d : ExitClaim} {s t u v : Token} {reports code manager unit}
    (input : c.Supplied s) (done : execute c.handoff s = .ok () t)
    (delivery : ∀ n z, c.Issued n z s t →
      IO.FS.readFile (d.directory / s!"{d.nonce}.exit.json") u = .ok (c.payload n z) v)
    (codec : ∀ n z, c.Issued n z s t → c.Recorded n z (c.payload n z))
    (seen : d.completion reports manager u = .ok (code, unit) v) :
    c = d ∧ c.Issued reports code s t ∧
      unit = if manager == 0 then some (commandUnit c.nonce) else none := by
  unfold completion Command.completion at seen
  obtain ⟨observed, _, checked, result⟩ := Hydra.EST.bind_ok.mp seen
  cases result
  obtain ⟨rfl, issuedCommand⟩ := attributed input done delivery codec checked
  exact ⟨rfl, issuedCommand, rfl⟩

/-- The actual capture callback returned a command result after attempting
to archive its manager observation. A return alone gives no archive receipt. -/
public def ArchiveObserved (c : ExitClaim) (reports : Nat) (manager : UInt32)
    (authority : Option JournalAuthority.Id) (code : UInt32) (unit : Option String) (s t : Token) : Prop :=
  c.command.completeAndRetain reports manager authority s = .ok (code, unit) t

/-- Archiving can advance IO state. The callback still delivers exactly
the checked command exit and the unit chosen by the manager's status. -/
public theorem archived {c : ExitClaim} {reports manager authority code unit} {s t : Token}
    (seen : c.ArchiveObserved reports manager authority code unit s t) :
    (∃ u, c.observe reports s = .ok code u) ∧
      unit = if manager == 0 then some (commandUnit c.nonce) else none := by
  unfold ArchiveObserved Command.completeAndRetain at seen
  obtain ⟨⟨observed, joined⟩, u, completed, returned⟩ := Hydra.EST.bind_ok.mp seen
  have result : observed = code ∧ joined = unit := by
    cases authority <;> cases joined <;> dsimp only at returned
    all_goals
      first
      | cases returned; exact ⟨rfl, rfl⟩
      | obtain ⟨⟨⟩, _, _, saved⟩ := Hydra.EST.bind_ok.mp returned
        cases saved
        exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := result
  unfold Command.completion at completed
  obtain ⟨checked, u, receipt, returned⟩ := Hydra.EST.bind_ok.mp completed
  cases returned
  exact ⟨⟨u, receipt⟩, rfl⟩

/-- An independently checked recording of this command identifies the
same unit as the successful completion callback. Sampling is optional and
does not authorize settlement. -/
public theorem measured {c : ExitClaim} {reports code unit u v}
    {target : PhaseTelemetry.Target} {wire envelope recording readings}
    (identity : target.execution.id = c.nonce)
    (attempt : target.execution.attempt = c.attempt)
    (seen : c.completion reports 0 u = .ok (code, unit) v)
    (sample : Telemetry.checked target wire envelope = some (recording, readings)) :
    ∃ name, unit = some name ∧ (envelope.getObjValAs? String "unit").toOption = some name ∧
      recording.profile.execution.authority = target.execution.authority ∧
      recording.profile.execution.attempt = s!"{c.attempt.invocation}/{c.attempt.number}" ∧
      recording.profile.execution.occurrence = c.nonce := by
  unfold completion Command.completion at seen
  obtain ⟨_, _, _, result⟩ := Hydra.EST.bind_ok.mp seen
  cases result
  obtain ⟨_, name, _, accepted⟩ := Telemetry.checked_binding sample
  have source := (PhaseTelemetry.Target.identity accepted).1
  rw [identity] at name
  rw [source]
  exact ⟨commandUnit c.nonce, rfl, name, rfl, by rw [← attempt]; rfl, identity⟩

end ExitClaim
end Hydra.Evaluator.ManagedIets
