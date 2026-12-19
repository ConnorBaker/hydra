module

public import HydraEvaluationLinux.ManagedIets
public import HydraEvaluationLinuxLaws.ManagedIets
public import HydraEvaluationLinuxLaws.ManagedIets.Telemetry
import all HydraEvaluationLinux.ManagedIets
import all HydraEvaluation.ManagedIets.Descriptor
import all HydraEvaluation.PhaseTelemetry
public import HydraEvaluationLaws.PhaseTelemetry
import HydraFoundationProof.WP

namespace Hydra.Evaluator.ManagedIets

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
public def observe (c : ExitClaim) (reports : Nat) : IO UInt32 :=
  c.command.observe reports

/-- Both the decoded fields and the compact JSON must match. -/
public def Recorded (c : ExitClaim) (reports : Nat) (code : UInt32) (wire : String) : Prop :=
  let record : CommandExit := ⟨c.command, code.toNat, reports⟩
  (Json.parse wire).bind fromJson? = .ok record ∧ (toJson record).compress = wire

local notation "Token" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true

/-- Acceptance identifies an actual file read, its canonical encoding, the
full command, local report count and untruncated command exit code. -/
public theorem recorded {c : ExitClaim} {reports code} {s t : Token}
    (ok : c.observe reports s = .ok code t) :
    ∃ wire, IO.FS.readFile (c.directory / s!"{c.nonce}.exit.json") s = .ok wire t ∧
      c.Recorded reports code wire := by
  generalize hcodeEq : code = codeOut
  subst code
  apply Triple.of_ok ok
  unfold observe Command.observe
  vcgen
  · obtain ⟨wire, u, rfl, hread, record, hparse, hvalid, hcode⟩ :
        ∃ (wire : String) (u : Token), u = t ∧
          IO.FS.readFile c.command.receipt s = .ok wire u ∧
          ∃ record : CommandExit, (Json.parse wire).bind fromJson? = .ok record ∧
            (record.command == c.command && record.reports == reports &&
              decide (record.exitCode < 4294967296) && (toJson record).compress == wire) = true ∧
            UInt32.ofNat record.exitCode = codeOut :=
      ⟨_, _, by assumption, by assumption, _, by assumption, by assumption, by assumption⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvalid
    obtain ⟨⟨⟨cmd, count⟩, bound⟩, canonical⟩ := hvalid
    refine ⟨wire, by simpa [Command.receipt, command] using hread, ?_⟩
    unfold Recorded
    change (_ ∧ _)
    have hnat : codeOut.toNat = record.exitCode := by
      rw [← hcode, UInt32.toNat_ofNat', Nat.mod_eq_of_lt bound]
    rw [hnat, ← count, ← cmd]
    exact ⟨hparse, canonical⟩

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

@[local spec high]
private theorem spec_forwarded_loop (input : IO.FS.Handle) (output : IO.FS.Stream)
    (post : Nat → Token → Prop) (eposts : IO.Error → Token → Prop) :
    Triple (forIn Lean.Loop.mk 0 fun _ __s => do
        let line ← input.getLine
        if line.isEmpty = true then pure (.done __s)
        else do output.putStr line; output.flush; pure (.yield (__s + 1)))
      (fun s => (∀ n s', forwarded input output s = .ok n s' → post n s') ∧
        (∀ e s', forwarded input output s = .error e s' → eposts e s'))
      post eposts :=
  Hydra.WP.Spec.call_EIO (forwarded input output) post eposts

/-- Successful helper execution yields its spawn, wait and receipt-write trace. -/
public theorem issued {c : ExitClaim} {s t : Token} (input : c.Supplied s)
    (done : execute c.handoff s = .ok () t) :
    ∃ reports code, c.Issued reports code s t := by
  obtain ⟨wire, u, raw, parsed⟩ := input
  unfold execute at done
  dsimp only at done
  have hpath : ({ toString := c.handoff } : System.FilePath) = c.command.handoff := by simp [handoff]
  rw [hpath] at done
  erw [EIO.bind_of_ok _ raw] at done
  rw [parsed] at done
  apply Triple.of_ok done
  vcgen
  · cases (by assumption : Except.ok c.command = Except.ok _)
    subst_vars
    unfold Issued payload
    have toIO : ∀ {α : Type} {x : BaseIO α} {a : α} {s' t' : Token},
        x s' = .mk a t' → (liftM x : IO α) s' = .ok a t' := fun _ =>
      Triple.ok_of (by vcgen; all_goals simp_all)
    exact ⟨_, _, wire, u, _, _, _, _, _, _, _, _, _, _, _, _,
      raw, parsed, by assumption, by assumption, toIO (by assumption), toIO (by assumption),
      by assumption, by assumption, by assumption, by assumption, by assumption⟩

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
  generalize hcodeEq : code = codeOut
  subst code
  have ⟨hobs, hunit⟩ :
      d.observe reports u = .ok codeOut v ∧
        unit = if manager == 0 then some (commandUnit d.nonce) else none := by
    apply Triple.of_ok seen
    unfold completion Command.completion
    vcgen
    · obtain ⟨code', u', hobs', hpair, rfl⟩ :
          ∃ code' u', d.command.observe reports u = .ok code' u' ∧
            (code', if manager == 0 then some d.command.unit else none) = (codeOut, unit) ∧
            u' = v :=
        ⟨_, _, by assumption, by assumption, by assumption⟩
      cases hpair
      exact hobs'
    · obtain ⟨code', hpair⟩ :
          ∃ code', (code', if manager == 0 then some d.command.unit else none) = (codeOut, unit) :=
        ⟨_, by assumption⟩
      cases hpair
      rfl
  obtain ⟨rfl, issuedCommand⟩ := attributed input done delivery codec hobs
  exact ⟨rfl, issuedCommand, hunit⟩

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
  generalize hcodeEq : code = codeOut
  subst code
  unfold ArchiveObserved Command.completeAndRetain Command.completion at seen
  have hstep :
      (∃ u, c.observe reports s = .ok codeOut u) ∧
        unit = if manager == 0 then some (commandUnit c.nonce) else none := by
    have h1 : ∃ u, c.observe reports s = .ok codeOut u := by
      apply Triple.of_ok seen
      vcgen
      all_goals
        obtain ⟨code', hobs', hpair⟩ :
            ∃ code', c.command.observe reports s = .ok code' _ ∧
              (code', if manager == 0 then some c.command.unit else none) = (codeOut, unit) :=
          ⟨_, by assumption, by assumption⟩
        cases hpair
        exact ⟨_, hobs'⟩
    have h2 : unit = if manager == 0 then some (commandUnit c.nonce) else none := by
      apply Triple.of_ok seen
      vcgen
      all_goals
        obtain ⟨code', hunit⟩ :
            ∃ code', (code', if manager == 0 then some c.command.unit else none) = (codeOut, unit) :=
          ⟨_, by assumption⟩
        cases hunit
        rfl
    exact ⟨h1, h2⟩
  exact hstep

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
  have hunit : unit = some (commandUnit c.nonce) := by
    apply Triple.of_ok seen
    unfold completion Command.completion
    vcgen
    simp_all [Command.unit, command]
  obtain ⟨_, name, _, accepted⟩ := Telemetry.checked_binding sample
  have source := (PhaseTelemetry.Target.identity accepted).1
  rw [identity] at name
  rw [source]
  exact ⟨commandUnit c.nonce, hunit, name, rfl, by rw [← attempt]; rfl, identity⟩

end

end ExitClaim
end Hydra.Evaluator.ManagedIets
