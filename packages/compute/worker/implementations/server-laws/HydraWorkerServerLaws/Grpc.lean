module

public import HydraWorkerServer.Grpc
public import HydraWorkerServer.Grpc.Completion
public import HydraWorkerServer.Grpc.Joint
public import HydraWorkerRpc.Grpc
public import HydraWorkerRpc.Grpc.Joint
public import HydraFoundationProof.WP
public import HydraNixExecution.NativeResult
public import HydraWorker.ExecutionAuthority.Core
public import HydraWorker.ExecutionAuthority.Completion
public import HydraWorker.ExecutionAuthority.CompletionHistory
public import HydraWorkerLaws.ExecutionAuthority.Observation
import all HydraWorkerServer.Grpc
import all HydraWorkerServer.Grpc.Completion
import all HydraWorkerServer.Grpc.Joint
import all HydraNixExecution.NativeResult
import all HydraStore.PublicationEvidence

section
set_option experimental.vcgen true

namespace Hydra.Agent.Grpc.Completion

open Hydra.Agent.ExecutionAuthority Hydra.Completion Hydra.WP Std.WP

open Hydra.Agent.Control (DispatchHandle)
local notation "Evidence" => Hydra.Agent.Control.Evidence

local notation "Native" => NixWorker (Evidenced.Decision ByteArray)

variable {worker : Native} {handle : DispatchHandle} {echo : Evidence}
    {nix : System.FilePath} {s t : World}

private theorem read_ok {handle : DispatchHandle} {bytes : ByteArray}
    {mode : NativeResult.DescriptorMode} {receipt : NativeResult.Receipt handle mode}
    (h : NativeResult.read handle bytes mode = some receipt) :
    ∃ text : String, ∃ encoded : NativeResult.Encoded, String.fromUTF8? bytes = some text ∧
      (Lean.Json.parse text >>= Lean.fromJson?).toOption = some encoded ∧
      encoded.version = 2 ∧
      encoded.binding = handle ∧
      (Lean.toJson encoded).compress = text ∧
      encoded.result = receipt.result ∧ encoded.closureSha256 = receipt.closureSha256 := by
  unfold NativeResult.read at h; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨text, utf, encoded, dec, acc⟩ := h
  split at acc <;> try contradiction
  split at acc <;> cases acc
  rename_i checks _; simp only [Bool.and_eq_true, beq_iff_eq] at checks
  exact ⟨text, encoded, utf, dec, checks.1.1.2, checks.1.2, checks.2, rfl, rfl⟩

/-- Historical success fixes the exact encoded reference, including the
whole original handle and the NAR identity. -/
public theorem read_encode {bytes : ByteArray} {mode : NativeResult.DescriptorMode}
    {receipt : NativeResult.Receipt handle mode}
    (read : NativeResult.read handle bytes mode = some receipt) :
    receipt.encode = bytes := by
  obtain ⟨_, ⟨_, _, _, _⟩, utf, _, hv, hb, hcmp, rfl, rfl⟩ := read_ok read
  dsimp only at hv hb
  rw [hv, hb] at hcmp
  dsimp only [NativeResult.Receipt.encode]; rw [hcmp]
  unfold String.fromUTF8? at utf; split at utf <;> cases utf; rfl

/-- Two successful decodings of one terminal reference identify the entire
dispatch and result, including the generation and original assignment. -/
public theorem read_unique {one two : DispatchHandle} {bytes : ByteArray}
    {firstMode secondMode : NativeResult.DescriptorMode}
    {x : NativeResult.Receipt one firstMode} {y : NativeResult.Receipt two secondMode}
    (first : NativeResult.read one bytes firstMode = some x)
    (second : NativeResult.read two bytes secondMode = some y) :
    one = two ∧ x.result = y.result := by
  obtain ⟨_, _, utf, dec, _, hb, _, hr1, _⟩ := read_ok first
  obtain ⟨_, _, utf', dec', _, hb', _, hr2, _⟩ := read_ok second
  cases utf.symm.trans utf'; cases dec.symm.trans dec'
  exact ⟨hb.symm.trans hb', hr1.symm.trans hr2⟩

/-- A successful capture with closure checks the bundle's sole output against
the echo, binds the receipt to that exact store observation, and commits to
its full closure SHA-256 digest in both exact and named descriptor modes. -/
private theorem capture_with_closure_in {bundle : Store.Realization.Bundle}
    {mode : NativeResult.DescriptorMode} {receipt : NativeResult.Receipt handle mode}
    {captured : Store.PublicationEvidence.Receipt}
    (checked : NativeResult.captureWithClosureIn mode nix handle echo bundle s =
      .ok (some (receipt, captured)) t) :
    NativeResult.evidenceOf bundle = some echo ∧
    receipt.result.evidence = echo ∧
    (∃ scope, Store.PublicationEvidence.captureAt nix bundle.client scope echo.outputPath s =
      .ok (receipt.result.artifact, captured) t) ∧
    receipt.closureSha256 = Store.PublicationEvidence.closureSha256 captured.table := by
  apply Triple.of_ok checked; unfold NativeResult.captureWithClosureIn; vcgen
  all_goals try contradiction
  all_goals subst_vars
  all_goals cases ‹some _ = some (receipt, _)›
  · exact ‹NativeResult.evidenceOf bundle = some echo›
  · cases echo; refine congrArg (Protocol.WorkerControl.Evidence.mk _ _) ?_
    apply Triple.of_ok ‹Store.PublicationEvidence.captureAt _ _ _ _ _ = .ok _ _›
    unfold Store.PublicationEvidence.captureAt; vcgen
    cases ‹Prod.mk _ _ = (_, _)›; exact Store.PublicationEvidence.resolve_path ‹_›
  · exact ⟨_, ‹_›⟩
  · rfl

variable {mode : NativeResult.DescriptorMode} {publish : Option (PublicationGate mode)}
  {decision : Evidenced.Decision ByteArray} {result : Authorized.ResolveResult}

/-- The same capture supplied the receipt and (when configured) the closure
passed to the gate. Neither an upload alone nor a local error suffices. -/
public theorem classified {reply : Except IO.Error Store.Realization.Bundle}
    (ok : classify mode nix publish handle echo reply s = .ok (some decision) t) :
    ∃ bundle receipt captured u, reply = .ok bundle ∧
      NativeResult.captureWithClosureIn mode nix handle echo bundle s = .ok (some (receipt, captured)) u ∧
      (match publish with
        | none => u = t
        | some gate => gate handle bundle receipt captured u = .ok () t) ∧
      decision = .succeeded receipt.encode ∧ NativeResult.evidenceOf bundle = some echo ∧
      receipt.result.evidence = echo ∧
      receipt.closureSha256 = Store.PublicationEvidence.closureSha256 captured.table := by
  apply Triple.of_ok ok; unfold classify; vcgen
  all_goals try contradiction
  all_goals
    subst_vars; cases ‹some _ = some decision›
    have cap := ‹NativeResult.captureWithClosureIn _ _ _ _ _ _ = .ok _ _›
    obtain ⟨named, echoed, _, digest⟩ := capture_with_closure_in cap
    refine ⟨_, _, _, _, rfl, cap, ?_, rfl, named, echoed, digest⟩
    first | assumption | (split <;> first | rfl | solve_by_elim)

/-- The precise observation, capture and guarded proposal in the fresh
branch. The observed success may itself be recovered by the worker.
Without a gate use the public capture for each mode. With a gate
retain the exact closure and both boundaries of the publication call. -/
@[expose] public def Fresh (worker : Native) (nix : System.FilePath) (handle : DispatchHandle)
    (echo : Evidence) {mode : NativeResult.DescriptorMode} (receipt : NativeResult.Receipt handle mode)
    (result : Authorized.ResolveResult)
    (s t : World) (publish : Option (PublicationGate mode) := none) : Prop :=
  ∃ phase bundle u v,
    worker.observe handle s = .ok (some ⟨phase, some (.ok bundle)⟩) u ∧
    (∃ rows, worker.CacheRead s rows ∧ (handle, phase) ∈ rows) ∧
    NativeResult.evidenceOf bundle = some echo ∧
    (match publish with
      | none => (show IO (Option (NativeResult.Receipt handle mode)) from match mode with
        | .exact => NativeResult.capture nix handle echo bundle
        | .named => NativeResult.captureIn .named nix handle echo bundle) u = .ok (some receipt) v
      | some gate => ∃ captured w,
        NativeResult.captureWithClosureIn mode nix handle echo bundle u = .ok (some (receipt, captured)) w ∧
        gate handle bundle receipt captured w = .ok () v) ∧
    worker.Guard handle (.succeeded receipt.encode) result v t

/-- The initial read either supplied the whole checked receipt on replay,
or control reached the fresh branch. Even this latter branch can replay
a concurrent decision. -/
@[expose] public def Source (worker : Native) (read : Key → IO (Completion.Observation (Evidenced.Decision ByteArray)))
    (nix : System.FilePath) (handle : DispatchHandle) (echo : Evidence)
    (result : Authorized.ResolveResult) (s t : World) (mode : NativeResult.DescriptorMode := .exact)
    (publish : Option (Completion.PublicationGate mode) := none) : Prop :=
  ∃ receipt : NativeResult.Receipt handle mode, receipt.result.evidence = echo ∧
    ((result = .alreadyCommitted ∧
      read handle.key s = .ok (.terminal (.succeeded receipt.encode)) t ∧
      NativeResult.read handle receipt.encode mode = some receipt) ∨
    ∃ history u, read handle.key s = .ok history u ∧
      (history = .unknown ∨ history = .pending ∨ history = .terminal .cancelled) ∧
      Fresh worker nix handle echo receipt result u t publish)

private theorem fresh_proposal
    (returned : worker.complete handle (classify mode nix publish handle echo) s =
      .ok (.proposed decision (.ok result)) t) :
    ∃ receipt : NativeResult.Receipt handle mode, receipt.result.evidence = echo ∧
      decision = .succeeded receipt.encode ∧ Fresh worker nix handle echo receipt result s t publish := by
  obtain ⟨⟨phase, _⟩, reply, u, v, obs, cached, rfl, policy, guard⟩ := Worker.complete_proposed returned
  obtain ⟨bundle, receipt, captured, w, rfl, cap, passed, rfl, named, same, _⟩ := classified policy
  refine ⟨receipt, same, rfl, phase, bundle, u, v, obs, cached, named, ?_, guard⟩
  cases publish with
  | some => exact ⟨captured, w, cap, passed⟩
  | none =>
    have h : NativeResult.captureIn mode nix handle echo bundle u = .ok (some receipt) v := by
      unfold NativeResult.captureIn
      rw [EIO.bind_of_ok _ cap, show w = v from passed]; exact EIO.pure_eq _ _
    cases mode <;> exact h

end Hydra.Agent.Grpc.Completion

namespace Hydra.Agent.Grpc
open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.ExecutionAuthority Hydra.Completion Hydra.WorkerExecution Hydra.WP Std.WP

local notation "Native" => NixWorker (Evidenced.Decision ByteArray)

/-- The native interpreter returned a snapshot for this handle.
Delivery of the reply to any particular caller is a separate premise. -/
public def Interpreted (worker : NixWorker Decision)
    (handle : DispatchHandle) (snap : Snapshot) (s t : World) : Prop :=
  ∃ complete, interpret worker complete ⟨handle, .observe⟩ s =
    .ok (.observation (some snap)) t

/-- The interpreter preserves the exact worker phase and IO boundaries.
Only a bundle with selected evidence becomes a positive local reply. -/
public theorem interpreted_observation {worker : NixWorker Decision}
    {handle : DispatchHandle} {snap : Snapshot} {s t : World}
    (h : Interpreted worker handle snap s t) :
    ∃ observed, worker.observe handle s = .ok (some observed) t ∧ observed.phase = snap.phase ∧
      match observed.reply with
      | none => snap.localReply = none
      | some (.error _) => snap.localReply = some (.error ())
      | some (.ok bundle) => ∃ ev, NativeResult.evidenceOf bundle = some ev ∧
          snap.localReply = some (.ok ev) := by
  obtain ⟨_, called⟩ := h; apply Triple.of_ok called; simp only [interpret]; vcgen; all_goals grind

/-- A positive Observe after an ordinary miss projects a single checked
bundle from the retired read on the same dispatch and submitted scope. -/
public theorem managed_after_miss {worker : NixWorker} {handle : DispatchHandle} {scope : String}
    {winner : String → Key → IO (Option (GrantRecovery.Dispatch UInt64 UInt64 String))}
    {snap : Snapshot} {s u t : World}
    (miss : ordinaryControl worker ⟨handle, .observe⟩ s = .ok (.observation none) u)
    (hit : managedControl worker winner scope ⟨handle, .observe⟩ s =
      .ok (.observation (some snap)) t) :
    ∃ value bundle ev, worker.observeRetired (winner scope) handle u = .ok (some value) t ∧
      value.reply = some (.ok bundle) ∧ NativeResult.evidenceOf bundle = some ev ∧
      snap = ⟨value.phase, some (.ok ev)⟩ := by
  apply Triple.of_ok hit; unfold managedControl; vcgen; all_goals grind

/-- A successful proposal through the ordinary callback forwards the exact
receipt, including a stale or conflicting answer. -/
public theorem ordinary_decided {worker : NixWorker} {h : DispatchHandle} {echo : Evidence}
    {r : Authorized.ResolveResult} {s t : World}
    (call : worker.complete h (fun result => pure <|
      if result.toOption.bind NativeResult.evidenceOf = some echo then some .succeeded else none) s =
        .ok (.proposed .succeeded (.ok r)) t) :
    ordinaryControl worker ⟨h, .complete echo⟩ s = .ok (.completion (.decided r)) t := by
  simp only [ordinaryControl, interpret]; refine EIO.map_of_ok Control.Reply.completion ?_
  rw [EIO.bind_of_ok _ call]
  exact EIO.map_of_ok Control.CompletionReply.decided (IO.ofExcept_ok_iff.mpr ⟨rfl, rfl⟩)

section Completion

/-- One interpreted request with the completion callback installed by
`registerEvidenced`. Route checks and delivery happen outside this call. -/
public def InterpretedCommand (worker : Native) (read : Key → IO (Completion.Observation (Evidenced.Decision ByteArray)))
    (nix : System.FilePath) (handle : DispatchHandle) (command : Command) (reply : Reply)
    (s t : World) (mode : NativeResult.DescriptorMode := .exact)
    (publish : Option (Completion.PublicationGate mode) := none) : Prop :=
  interpret worker (fun h e => completeEvidenced worker read nix h e mode publish) ⟨handle, command⟩ s = .ok reply t

/-- The interpreter returned a guard status for this exact request through
the evidenced callback installed by `registerEvidenced`. The supplied read
must observe the same history as the worker for a ledger interpretation. -/
public def InterpretedCompletion (worker : Native) (read : Key → IO (Completion.Observation (Evidenced.Decision ByteArray)))
    (nix : System.FilePath) (handle : DispatchHandle) (echo : Evidence)
    (result : Authorized.ResolveResult) (s t : World) (mode : NativeResult.DescriptorMode := .exact)
    (publish : Option (Completion.PublicationGate mode) := none) : Prop :=
  InterpretedCommand worker read nix handle (.complete echo) (.completion (.decided result)) s t mode publish

variable {worker : Native} {read : Key → IO (Completion.Observation (Evidenced.Decision ByteArray))}
    {nix : System.FilePath} {handle : DispatchHandle} {s t : World}
    {mode : NativeResult.DescriptorMode} {publish : Option (Completion.PublicationGate mode)}
    {echo : Evidence} {result : Authorized.ResolveResult} {bytes : ByteArray}

/-- The binding result comes from this worker at precisely these boundaries. -/
public theorem InterpretedCommand.bind {result}
    (call : InterpretedCommand worker read nix handle .bind (.binding result) s t mode publish) :
    worker.bind handle s = .ok result t := by
  obtain ⟨_, run, eq⟩ := EIO.map_ok_iff.mp call; cases eq; exact run

/-- The launch result comes from this worker at precisely these boundaries. -/
public theorem InterpretedCommand.start {result}
    (call : InterpretedCommand worker read nix handle .start (.start result) s t mode publish) :
    worker.start handle s = .ok result t := by
  obtain ⟨_, run, eq⟩ := EIO.map_ok_iff.mp call; cases eq; exact run

/-- A snapshot reply gives the original interpreter observation. -/
public theorem InterpretedCommand.observation {snap}
    (call : InterpretedCommand worker read nix handle .observe (.observation (some snap)) s t mode publish) :
    Interpreted worker handle snap s t :=
  ⟨_, call⟩

/-- After a terminal success read the whole reply is pure. This holds for
both gate policies, including corrupt bytes and conflicting echoes. -/
public theorem InterpretedCommand.terminal {u : World} {reply : Reply}
    (seen : read handle.key s = .ok (.terminal (.succeeded bytes)) u) :
    InterpretedCommand worker read nix handle (.complete echo) reply s t mode publish ↔
      reply = .completion (terminalReply handle echo bytes mode) ∧ t = u := by
  simp only [InterpretedCommand, interpret, completeEvidenced]
  rw [EIO.map_eq, EIO.bind_of_ok _ seen]
  simp only [EIO.pure_eq, EST.Out.ok.injEq, eq_comm]

/-- A positive historical reply is necessarily a replay of these exact
bytes, never evidence of a fresh guard call. -/
public theorem terminal_positive_iff (positive : result = .committed ∨ result = .alreadyCommitted) :
    terminalReply handle echo bytes mode = .decided result ↔
      result = .alreadyCommitted ∧ ∃ receipt, NativeResult.read handle bytes mode = some receipt ∧
        receipt.result.evidence = echo ∧ receipt.encode = bytes := by
  constructor
  · intro terminal; unfold terminalReply at terminal; split at terminal <;> try contradiction
    rename_i receipt decoded
    split at terminal <;> cases terminal
    · exact ⟨rfl, receipt, decoded, ‹_›, Completion.read_encode decoded⟩
    · rcases positive with h | h <;> cases h
  · rintro ⟨rfl, _, read, same, _⟩; simp only [terminalReply, read, same, ↓reduceIte]

/-- Historical success requires the exact canonical receipt and echoed
evidence. A fresh proposal instead comes from this worker's observation,
successful capture and guarded call. Either branch can report replay. -/
public theorem interpreted_completion
    (called : InterpretedCompletion worker read nix handle echo result s t mode publish)
    (positive : result = .committed ∨ result = .alreadyCommitted) :
    Completion.Source worker read nix handle echo result s t mode publish := by
  apply Triple.of_ok called; unfold interpret completeEvidenced completionReply; vcgen
  all_goals simp only [Control.Reply.completion.injEq, Control.CompletionReply.decided.injEq] at *
  all_goals try contradiction
  all_goals subst_vars
  · obtain ⟨rfl, receipt, decoded, same, rfl⟩ := (terminal_positive_iff positive).mp ‹_›
    exact ⟨receipt, same, .inl ⟨rfl, ‹_›, decoded⟩⟩
  · obtain ⟨receipt, same, _, fresh⟩ := Completion.fresh_proposal ‹_›
    exact ⟨receipt, same, .inr ⟨_, _, ‹_›, by grind [Hydra.Completion.Observation, Evidenced.Decision], fresh⟩⟩

end Hydra.Agent.Grpc.Completion

namespace Hydra.Agent.Grpc.Joint

open Hydra.Protocol.WorkerControl.Joint (Route)
open NixExecutionBoundary Store Hydra.WP Std.WP

/-- Invert the actual provider branch. A recognized acceptance requires
activation, exact configured demand, original protected reference and the
session's guarded completion on the same dispatch. -/
public theorem Installed.accepted {w : Installed} {r h expected actual s t}
    (ok : w.perform ⟨r, h, .commit expected⟩ s = .ok (.accepted actual) t) :
    r = w.route ∧ h.dispatch.claimant = w.route.claimant ∧ h.dispatch.descriptor ∈ w.descriptors ∧
    ∃ a b c original terminal, w.verify s = .ok () a ∧
      w.session.retained h a = .ok (some original) b ∧ expected = original.reference ∧
      w.session.worker.bind h b = .ok .bound c ∧
      w.session.complete h expected c = .ok (some terminal) t ∧ actual = terminal.reference := by
  apply Triple.of_ok ok; unfold perform commit; vcgen; all_goals grind

end Hydra.Agent.Grpc.Joint

end
