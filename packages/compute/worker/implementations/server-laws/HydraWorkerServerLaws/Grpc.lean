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

local notation "DispatchHandle" => Hydra.Agent.Control.DispatchHandle
local notation "Evidence" => Hydra.Agent.Control.Evidence

local notation "Native" => Worker UInt64 UInt64 String Store.Realization.Bundle
  (Evidenced.Decision ByteArray)

variable {worker : Native} {handle : DispatchHandle} {echo : Evidence}
    {nix : System.FilePath} {s t : World}

private theorem read_ok {handle : NativeResult.Dispatch} {bytes : ByteArray}
    {mode : NativeResult.DescriptorMode} {receipt : NativeResult.Receipt handle mode}
    (h : NativeResult.read handle bytes mode = some receipt) :
    ∃ text : String, ∃ encoded : NativeResult.Encoded, String.fromUTF8? bytes = some text ∧
      (Lean.Json.parse text >>= Lean.fromJson?).toOption = some encoded ∧
      encoded.version = NativeResult.version encoded.closureSha256? ∧
      encoded.binding = NativeResult.Binding.ofHandle handle ∧
      (Lean.toJson encoded).compress = text ∧
      encoded.result = receipt.result ∧ encoded.closureSha256? = receipt.closureSha256? := by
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
  dsimp only [NativeResult.Receipt.encode]; rw [← hv, ← hb, hcmp]
  unfold String.fromUTF8? at utf; split at utf <;> cases utf; rfl

/-- Two successful decodings of one terminal reference identify the entire
dispatch and result, including the generation and original assignment. -/
public theorem read_unique {one two : NativeResult.Dispatch} {bytes : ByteArray}
    {firstMode secondMode : NativeResult.DescriptorMode}
    {x : NativeResult.Receipt one firstMode} {y : NativeResult.Receipt two secondMode}
    (first : NativeResult.read one bytes firstMode = some x)
    (second : NativeResult.read two bytes secondMode = some y) :
    one = two ∧ x.result = y.result := by
  obtain ⟨_, _, utf, dec, _, hb, _, hr1, _⟩ := read_ok first
  obtain ⟨_, _, utf', dec', _, hb', _, hr2, _⟩ := read_ok second
  cases utf.symm.trans utf'; cases dec.symm.trans dec'
  have h := hb.symm.trans hb'; unfold NativeResult.Binding.ofHandle at h
  rcases one with ⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩; rcases two with ⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩
  cases h; exact ⟨rfl, hr1.symm.trans hr2⟩

/-- Reusing only the observed artifact, or even all the result fields, can
satisfy the descriptor check for another request. The original terminal
reference fails the mandatory decoder check at that other key. -/
public theorem result_is_not_a_receipt {handle : NativeResult.Dispatch} {bytes : ByteArray}
    {receipt : NativeResult.Receipt handle} {other : Key}
    (checked : NativeResult.read handle bytes = some receipt) (different : handle.key ≠ other) :
    let changed := { handle with key := other }
    NativeResult.accepts changed receipt.result = true ∧ NativeResult.read changed bytes = none := by
  intro changed; refine ⟨receipt.accepted, ?_⟩
  cases read : NativeResult.read changed bytes with
  | none => rfl
  | some second => exact (different (congrArg (·.key) (read_unique checked read).1)).elim

/-- A successful capture with closure checks the bundle's sole output against
the echo, binds the receipt to that exact store observation, and commits to
its full closure SHA-256 digest in both exact and named descriptor modes. -/
public theorem capture_with_closure_in {bundle : Store.Realization.Bundle}
    {mode : NativeResult.DescriptorMode} {receipt : NativeResult.Receipt handle mode}
    {captured : Store.PublicationEvidence.Receipt}
    (checked : NativeResult.captureWithClosureIn mode nix handle echo bundle s =
      .ok (some (receipt, captured)) t) :
    NativeResult.evidenceOf bundle = some echo ∧
    receipt.result.evidence = echo ∧
    (∃ scope, Store.PublicationEvidence.captureAt nix bundle.client scope echo.outputPath s =
      .ok (receipt.result.artifact, captured) t) ∧
    receipt.closureSha256? = some (Store.PublicationEvidence.closureSha256 captured.table) := by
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

private theorem capture_in_pair {bundle : Store.Realization.Bundle}
    {mode : NativeResult.DescriptorMode} {receipt : NativeResult.Receipt handle mode}
    (checked : NativeResult.captureIn mode nix handle echo bundle s = .ok (some receipt) t) :
    ∃ captured,
      NativeResult.captureWithClosureIn mode nix handle echo bundle s =
        .ok (some (receipt, captured)) t := by
  apply Triple.of_ok checked; unfold NativeResult.captureIn; vcgen; all_goals simp_all

/-- A successful capture checks the bundle's sole output against the
echo and binds the receipt to that address. Physical store coherence
and availability are separate obligations. -/
public theorem capture_in_echo {bundle : Store.Realization.Bundle} {mode : NativeResult.DescriptorMode}
    {receipt : NativeResult.Receipt handle mode}
    (checked : NativeResult.captureIn mode nix handle echo bundle s = .ok (some receipt) t) :
    NativeResult.evidenceOf bundle = some echo ∧ receipt.result.evidence = echo :=
  let ⟨_, hcap⟩ := capture_in_pair checked
  let h := capture_with_closure_in hcap; ⟨h.1, h.2.1⟩

/-- Capture in exact descriptor mode binds the same echo. -/
public theorem capture_echo {bundle : Store.Realization.Bundle}
    {receipt : NativeResult.Receipt handle}
    (checked : NativeResult.capture nix handle echo bundle s = .ok (some receipt) t) :
    NativeResult.evidenceOf bundle = some echo ∧ receipt.result.evidence = echo :=
  capture_in_echo checked

/-- A fresh receipt in either exact or named descriptor mode commits to the
metadata of the same store observation that supplied the output identity. -/
public theorem capture_in_closure {bundle : Store.Realization.Bundle}
    {mode : NativeResult.DescriptorMode} {receipt : NativeResult.Receipt handle mode}
    (checked : NativeResult.captureIn mode nix handle echo bundle s = .ok (some receipt) t) :
    ∃ scope captured, Store.PublicationEvidence.captureAt nix bundle.client scope echo.outputPath s =
        .ok (receipt.result.artifact, captured) t ∧
      receipt.closureSha256? = some (Store.PublicationEvidence.closureSha256 captured.table) :=
  let ⟨captured, hcap⟩ := capture_in_pair checked
  let ⟨_, _, ⟨scope, obs⟩, hsha⟩ := capture_with_closure_in hcap
  ⟨scope, captured, obs, hsha⟩

/-- A fresh exact receipt commits to the metadata of the same store
observation that supplied the output identity. This never upgrades a
historical version 1 receipt. -/
public theorem capture_closure {bundle : Store.Realization.Bundle}
    {receipt : NativeResult.Receipt handle}
    (checked : NativeResult.capture nix handle echo bundle s = .ok (some receipt) t) :
    ∃ scope captured, Store.PublicationEvidence.captureAt nix bundle.client scope echo.outputPath s =
        .ok (receipt.result.artifact, captured) t ∧
      receipt.closureSha256? = some (Store.PublicationEvidence.closureSha256 captured.table) :=
  capture_in_closure checked

/-- The precise observation, capture and guarded proposal in the fresh
branch. The observed success may itself be recovered by the worker.
Keep the public capture operation for each mode visible to callers
without unfolding the implementation of either operation. -/
@[expose] public def Fresh (worker : Native) (nix : System.FilePath) (handle : DispatchHandle)
    (echo : Evidence) {mode : NativeResult.DescriptorMode} (receipt : NativeResult.Receipt handle mode)
    (result : Authorized.ResolveResult)
    (s t : World) : Prop :=
  ∃ phase bundle u v,
    worker.observe handle s = .ok (some ⟨phase, some (.ok bundle)⟩) u ∧
    (∃ rows, worker.CacheRead s rows ∧ (handle, phase) ∈ rows) ∧
    NativeResult.evidenceOf bundle = some echo ∧
    (show IO (Option (NativeResult.Receipt handle mode)) from match mode with
      | .exact => NativeResult.capture nix handle echo bundle
      | .named => NativeResult.captureIn .named nix handle echo bundle) u = .ok (some receipt) v ∧
    worker.Guard handle (.succeeded receipt.encode) result v t

/-- The initial read either supplied the whole checked receipt on replay,
or control reached the fresh branch. Even this latter branch can replay
a concurrent decision. -/
@[expose] public def Source (worker : Native) (read : Key → IO (Evidenced.Observation ByteArray))
    (nix : System.FilePath) (handle : DispatchHandle) (echo : Evidence)
    (result : Authorized.ResolveResult) (s t : World) (mode : NativeResult.DescriptorMode := .exact) : Prop :=
  ∃ receipt : NativeResult.Receipt handle mode, receipt.result.evidence = echo ∧
    ((result = .alreadyCommitted ∧
      read handle.key s = .ok (.terminal (.succeeded receipt.encode)) t ∧
      NativeResult.read handle receipt.encode mode = some receipt) ∨
    ∃ history u, read handle.key s = .ok history u ∧
      (history = .unknown ∨ history = .pending ∨ history = .terminal .cancelled) ∧
      Fresh worker nix handle echo receipt result u t)

private theorem proposed_bundle
    {cls : Except IO.Error Store.Realization.Bundle → IO (Option (Evidenced.Decision ByteArray))}
    {decision : Evidenced.Decision ByteArray} {result : Authorized.ResolveResult}
    (returned : worker.complete handle cls s = .ok (.proposed decision (.ok result)) t)
    (herr : ∀ err u v d, cls (.error err) u = .ok (some d) v → False) :
    ∃ phase bundle u v,
      worker.observe handle s = .ok (some ⟨phase, some (.ok bundle)⟩) u ∧
      (∃ rows, worker.CacheRead s rows ∧ (handle, phase) ∈ rows) ∧
      cls (.ok bundle) u = .ok (some decision) v ∧
      worker.Guard handle decision result v t := by
  obtain ⟨⟨phase, _⟩, err | bundle, u, v, obs, cached, rfl, classifier, guard⟩ :=
    Worker.complete_proposed returned
  · exact (herr err u v decision classifier).elim
  · exact ⟨phase, bundle, u, v, obs, cached, classifier, guard⟩

/-- A proposal from the adapter's specific classifier has a successful
capture for the submitted evidence. An arbitrary policy need not check it. -/
public theorem fresh_proposal_in {decision : Evidenced.Decision ByteArray}
    {result : Authorized.ResolveResult} {mode : NativeResult.DescriptorMode}
    (returned : worker.complete handle (fun reply => do
      let .ok bundle := reply | return none
      let receipt ← NativeResult.captureIn mode nix handle echo bundle
      return receipt.map fun attested => .succeeded attested.encode) s =
        .ok (.proposed decision (.ok result)) t) :
    ∃ receipt : NativeResult.Receipt handle mode, receipt.result.evidence = echo ∧
      decision = .succeeded receipt.encode ∧ Fresh worker nix handle echo receipt result s t := by
  obtain ⟨phase, bundle, u, v, obs, cached, classifier, guard⟩ :=
    proposed_bundle returned (fun _ _ _ _ h => by cases (EIO.pure_ok h).1)
  obtain ⟨receipt, hcap, rfl⟩ : ∃ receipt : NativeResult.Receipt handle mode,
      NativeResult.captureIn mode nix handle echo bundle u = .ok (some receipt) v ∧
      decision = .succeeded receipt.encode := by
    apply Triple.of_ok classifier; vcgen; simp_all
    obtain ⟨a, rfl, rfl⟩ := ‹∃ a, _›; exact ⟨a, rfl, rfl⟩
  obtain ⟨named, same⟩ := capture_in_echo hcap
  refine ⟨receipt, same, rfl, phase, bundle, u, v, obs, cached, named, ?_, guard⟩
  cases mode <;> exact hcap

/-- Specialize the proposal law to the public exact-descriptor classifier. -/
public theorem fresh_proposal {decision : Evidenced.Decision ByteArray}
    {result : Authorized.ResolveResult}
    (returned : worker.complete handle (fun reply => do
      let .ok bundle := reply | return none
      let receipt ← NativeResult.capture nix handle echo bundle
      return receipt.map fun attested => .succeeded attested.encode) s =
        .ok (.proposed decision (.ok result)) t) :
    ∃ receipt : NativeResult.Receipt handle, receipt.result.evidence = echo ∧
      decision = .succeeded receipt.encode ∧ Fresh worker nix handle echo receipt result s t :=
  fresh_proposal_in (mode := .exact) (nix := nix) (echo := echo) returned

open CompletionHistory

/-- The observed read and the installed guard are interpreted at points
whose decision histories extend to one common cut. A storage adapter must
establish these operation equations, including correlation with this call.
Resolving under a supplied assignment does not authenticate arbitrary bytes
placed there by other writers. -/
@[expose] public def Aligned (worker : Native) (read : Key → IO (Evidenced.Observation ByteArray))
    (nix : System.FilePath) (handle : DispatchHandle) (echo : Evidence)
    (result : Authorized.ResolveResult) (s t : World) (cut : Ledger) : Prop :=
  (∀ bytes, read handle.key s = .ok (.terminal (.succeeded bytes)) t →
    ∃ atRead : Ledger, atRead.read handle.key = .terminal (.succeeded bytes) ∧
      Relation.ReflTransGen Step atRead cut) ∧
  ∃ authority, worker.UsesExecution authority ∧
    ∀ history u phase bundle v (receipt : NativeResult.Receipt handle) w,
      read handle.key s = .ok history u →
      (history = .unknown ∨ history = .pending ∨ history = .terminal .cancelled) →
      worker.observe handle u = .ok (some ⟨phase, some (.ok bundle)⟩) v →
      NativeResult.capture nix handle echo bundle v = .ok (some receipt) w →
      authority.resolve handle.key handle.dispatch.claimant handle.dispatch.assignment
        (.succeeded receipt.encode) w = .ok result t →
      ∃ before : Ledger,
        let resolved := before.resolve handle.key handle.dispatch.claimant handle.dispatch.assignment
          (.succeeded receipt.encode)
        resolved.1 = result ∧ Relation.ReflTransGen Step resolved.2 cut

/-- A positive evidenced reply agrees byte for byte with the original
successful commit in that history, including on a lost-reply retry. A
historical read identifies the receipt's subject. Identifying its author
also requires a rule binding every writer to its own grant. -/
public theorem Source.agrees_with_commit
    {read : Key → IO (Evidenced.Observation ByteArray)} {result : Authorized.ResolveResult}
    {first cut : Ledger} {claimant : UInt64} {assignment : Authorized.Assignment} {bytes : ByteArray}
    (source : Source worker read nix handle echo result s t)
    (positive : result = .committed ∨ result = .alreadyCommitted)
    (aligned : Aligned worker read nix handle echo result s t cut)
    (committed : (first.resolve handle.key claimant assignment (.succeeded bytes)).1 = .committed)
    (later : Relation.ReflTransGen Step
      (first.resolve handle.key claimant assignment (.succeeded bytes)).2 cut) :
    ∃ receipt : NativeResult.Receipt handle, receipt.result.evidence = echo ∧ receipt.encode = bytes := by
  obtain ⟨receipt, echoEq, branch⟩ := source
  have original := retained later (positive_read (.inl committed))
  have same : cut.read handle.key = .terminal (.succeeded receipt.encode) := by
    rcases branch with ⟨_, historical, _⟩ | ⟨_, _, seen, branch, _, _, _, _, obs, _, _, captured, guard⟩
    · obtain ⟨_, recorded, suffix⟩ := aligned.1 _ historical; exact retained suffix recorded
    · obtain ⟨_, uses, project⟩ := aligned.2
      obtain ⟨_, returned, suffix⟩ := project _ _ _ _ _ _ _ seen branch obs captured (guard.call uses)
      exact retained suffix (positive_read (returned.symm ▸ positive))
  rw [original] at same
  exact ⟨receipt, echoEq, (Evidenced.Decision.succeeded.inj (Evidenced.Observation.terminal.inj same)).symm⟩

/-- Fresh completion with durable publication custody: observation, exact
closure capture, successful publication of that exact closure, and only then
the guarded resolve call, in strict sequential order. -/
@[expose] public def PublishedFresh (worker : Native) (nix : System.FilePath)
    {mode : NativeResult.DescriptorMode} (publish : PublicationGate mode)
    (handle : DispatchHandle) (echo : Evidence) (receipt : NativeResult.Receipt handle mode)
    (result : Authorized.ResolveResult) (s t : World) : Prop :=
  ∃ phase bundle captured u v w,
    worker.observe handle s = .ok (some ⟨phase, some (.ok bundle)⟩) u ∧
    (∃ rows, worker.CacheRead s rows ∧ (handle, phase) ∈ rows) ∧
    NativeResult.evidenceOf bundle = some echo ∧
    NativeResult.captureWithClosureIn mode nix handle echo bundle u =
      .ok (some (receipt, captured)) v ∧
    receipt.closureSha256? = some (Store.PublicationEvidence.closureSha256 captured.table) ∧
    publish handle bundle receipt captured v = .ok () w ∧
    worker.Guard handle (.succeeded receipt.encode) result w t

/-- Either an exact historical replay from the reservation authority, or a
fresh proposal that completed durable publication before entering the guard. -/
@[expose] public def PublishedSource (worker : Native)
    (read : Key → IO (Evidenced.Observation ByteArray)) (nix : System.FilePath)
    {mode : NativeResult.DescriptorMode} (publish : PublicationGate mode)
    (handle : DispatchHandle) (echo : Evidence) (result : Authorized.ResolveResult)
    (s t : World) : Prop :=
  ∃ receipt : NativeResult.Receipt handle mode, receipt.result.evidence = echo ∧
    ((result = .alreadyCommitted ∧
      read handle.key s = .ok (.terminal (.succeeded receipt.encode)) t ∧
      NativeResult.read handle receipt.encode mode = some receipt) ∨
    ∃ history u, read handle.key s = .ok history u ∧
      (history = .unknown ∨ history = .pending ∨ history = .terminal .cancelled) ∧
      PublishedFresh worker nix publish handle echo receipt result u t)

/-- Any fresh proposal from the published-completion classifier completed the
configured publication gate on the exact captured closure before invoking the
reservation guard. -/
public theorem fresh_published_proposal_in {decision : Evidenced.Decision ByteArray}
    {result : Authorized.ResolveResult} {mode : NativeResult.DescriptorMode}
    {publish : PublicationGate mode}
    (returned : worker.complete handle (publishedClassifier mode nix publish handle echo) s =
        .ok (.proposed decision (.ok result)) t) :
    ∃ receipt : NativeResult.Receipt handle mode, receipt.result.evidence = echo ∧
      decision = .succeeded receipt.encode ∧
      PublishedFresh worker nix publish handle echo receipt result s t := by
  obtain ⟨phase, bundle, u, v, obs, cached, classifier, guard⟩ :=
    proposed_bundle returned (fun _ _ _ _ h => by unfold publishedClassifier at h; cases (EIO.pure_ok h).1)
  obtain ⟨receipt, captured, w, checked, published, rfl⟩ : ∃ (receipt : NativeResult.Receipt handle mode)
      (captured : Store.PublicationEvidence.Receipt) (w : World),
      NativeResult.captureWithClosureIn mode nix handle echo bundle u = .ok (some (receipt, captured)) w ∧
      publish handle bundle receipt captured w = .ok () v ∧ decision = .succeeded receipt.encode := by
    apply Triple.of_ok classifier; unfold publishedClassifier; vcgen; all_goals simp_all
  have hc := capture_with_closure_in checked
  exact ⟨receipt, hc.2.1, rfl, phase, bundle, captured, u, w, v, obs, cached, hc.1,
    checked, hc.2.2.2, published, guard⟩

end Hydra.Agent.Grpc.Completion

namespace Hydra.Agent.Grpc

open Hydra.Agent.ExecutionAuthority Hydra.Completion Hydra.WorkerExecution Hydra.WP Std.WP

local notation "Native" => Worker UInt64 UInt64 String Store.Realization.Bundle
  (Evidenced.Decision ByteArray)

/-- The native interpreter returned a snapshot for this handle.
Delivery of the reply to any particular caller is a separate premise. -/
public def Interpreted (worker : Worker UInt64 UInt64 String Store.Realization.Bundle Decision)
    (handle : DispatchHandle) (snap : Snapshot) (s t : World) : Prop :=
  ∃ complete, interpret worker complete ⟨handle, .observe⟩ s =
    .ok (.observation (some snap)) t

/-- The interpreter preserves the exact worker phase and IO boundaries.
Only a bundle with selected evidence becomes a positive local reply. -/
public theorem interpreted_observation {worker : Worker UInt64 UInt64 String Store.Realization.Bundle Decision}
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
public def InterpretedCommand (worker : Native) (read : Key → IO (Evidenced.Observation ByteArray))
    (nix : System.FilePath) (handle : DispatchHandle) (command : Command) (reply : Reply)
    (s t : World) (mode : NativeResult.DescriptorMode := .exact) : Prop :=
  interpret worker (fun h e => completeEvidenced worker read nix h e mode) ⟨handle, command⟩ s = .ok reply t

/-- The interpreter returned a guard status for this exact request through
the evidenced callback installed by `registerEvidenced`. The supplied read
must observe the same history as the worker for a ledger interpretation. -/
public def InterpretedCompletion (worker : Native) (read : Key → IO (Evidenced.Observation ByteArray))
    (nix : System.FilePath) (handle : DispatchHandle) (echo : Evidence)
    (result : Authorized.ResolveResult) (s t : World) (mode : NativeResult.DescriptorMode := .exact) : Prop :=
  interpret worker (fun h e => completeEvidenced worker read nix h e mode) ⟨handle, .complete echo⟩ s =
    .ok (.completion (.decided result)) t

variable {worker : Native} {read : Key → IO (Evidenced.Observation ByteArray)}
    {nix : System.FilePath} {handle : DispatchHandle} {s t : World}

/-- The binding result comes from this worker at precisely these boundaries. -/
public theorem InterpretedCommand.bind {result}
    (call : InterpretedCommand worker read nix handle .bind (.binding result) s t) :
    worker.bind handle s = .ok result t := by
  apply Triple.of_ok call; simp only [interpret]; vcgen; grind

/-- The launch result comes from this worker at precisely these boundaries. -/
public theorem InterpretedCommand.start {result}
    (call : InterpretedCommand worker read nix handle .start (.start result) s t) :
    worker.start handle s = .ok result t := by
  apply Triple.of_ok call; simp only [interpret]; vcgen; grind

/-- A snapshot reply gives the original interpreter observation. -/
public theorem InterpretedCommand.observation {snap}
    (call : InterpretedCommand worker read nix handle .observe (.observation (some snap)) s t) :
    Interpreted worker handle snap s t :=
  ⟨completeEvidenced worker read nix, call⟩

private theorem obs_branch {o : Evidenced.Observation ByteArray}
    (h1 : ∀ b, o = .terminal (.succeeded b) → False) (h2 : o = .terminal .failed → False) :
    o = .unknown ∨ o = .pending ∨ o = .terminal .cancelled := by
  cases o with
  | unknown => exact .inl rfl
  | pending => exact .inr (.inl rfl)
  | terminal d => cases d <;> first | exact .inr (.inr rfl) | exact (h2 rfl).elim | exact (h1 _ rfl).elim

private theorem replay_branch {read : Key → IO (Evidenced.Observation ByteArray)}
    {handle : DispatchHandle} {echo : Evidence} {mode : NativeResult.DescriptorMode}
    {bytes : ByteArray} {receipt : NativeResult.Receipt handle mode}
    {res : Authorized.ResolveResult} {s t : World} {Branch : NativeResult.Receipt handle mode → Prop}
    (hread : read handle.key s = .ok (.terminal (.succeeded bytes)) t)
    (heq : NativeResult.read handle bytes mode = some receipt)
    (hres : res = if receipt.result.evidence = echo then .alreadyCommitted else .conflict)
    (pos : res = .committed ∨ res = .alreadyCommitted) :
    ∃ r : NativeResult.Receipt handle mode, r.result.evidence = echo ∧
      ((res = .alreadyCommitted ∧ read handle.key s = .ok (.terminal (.succeeded r.encode)) t ∧
        NativeResult.read handle r.encode mode = some r) ∨ Branch r) := by
  subst hres; by_cases h : receipt.result.evidence = echo <;> simp_all
  have henc := Completion.read_encode heq
  exact ⟨receipt, h, .inl ⟨henc.symm, by rwa [henc]⟩⟩

/-- Historical success requires the exact canonical receipt and echoed
evidence. A fresh proposal instead comes from this worker's observation,
successful capture and guarded call. Either branch can report replay. -/
public theorem interpreted_completion {worker : Native}
    {read : Key → IO (Evidenced.Observation ByteArray)}
    {nix : System.FilePath} {handle : DispatchHandle} {echo : Evidence}
    {result : Authorized.ResolveResult} {s t : World} {mode : NativeResult.DescriptorMode}
    (called : InterpretedCompletion worker read nix handle echo result s t mode)
    (positive : result = .committed ∨ result = .alreadyCommitted) :
    Completion.Source worker read nix handle echo result s t mode := by
  apply Triple.of_ok called; unfold interpret completeEvidenced completionReply; vcgen
  all_goals simp only [Control.Reply.completion.injEq, Control.CompletionReply.decided.injEq] at *
  all_goals try contradiction
  all_goals subst_vars
  · exact replay_branch ‹_› ‹_› rfl positive
  · obtain ⟨_, same, _, fresh⟩ := Completion.fresh_proposal_in ‹_›
    exact ⟨_, same, .inr ⟨_, _, ‹_›, obs_branch ‹_› ‹_›, fresh⟩⟩

/-- The interpreter returned a guard status through the published-completion
callback installed by . -/
public def InterpretedPublishedCompletion (worker : Native)
    (read : Key → IO (Evidenced.Observation ByteArray)) (nix : System.FilePath)
    {mode : NativeResult.DescriptorMode} (publish : Completion.PublicationGate mode)
    (handle : DispatchHandle) (echo : Evidence) (result : Authorized.ResolveResult)
    (s t : World) : Prop :=
  interpret worker (fun h e => completePublished worker read nix publish h e)
    ⟨handle, .complete echo⟩ s = .ok (.completion (.decided result)) t

/-- Every positive completion from `completePublished` is either an
exact historical replay or a fresh commit that completed the configured durable
publication gate on the captured closure before entering the reservation guard. -/
public theorem interpreted_published_completion {worker : Native}
    {read : Key → IO (Evidenced.Observation ByteArray)}
    {nix : System.FilePath} {mode : NativeResult.DescriptorMode}
    {publish : Completion.PublicationGate mode}
    {handle : DispatchHandle} {echo : Evidence}
    {result : Authorized.ResolveResult} {s t : World}
    (called : InterpretedPublishedCompletion worker read nix publish handle echo result s t)
    (positive : result = .committed ∨ result = .alreadyCommitted) :
    Completion.PublishedSource worker read nix publish handle echo result s t := by
  apply Triple.of_ok called; unfold interpret completePublished completionReply; vcgen
  all_goals simp only [Control.Reply.completion.injEq, Control.CompletionReply.decided.injEq] at *
  all_goals try contradiction
  all_goals subst_vars
  · exact replay_branch ‹_› ‹_› rfl positive
  · obtain ⟨_, same, _, fresh⟩ := Completion.fresh_published_proposal_in ‹_›
    exact ⟨_, same, .inr ⟨_, _, ‹_›, obs_branch ‹_› ‹_›, fresh⟩⟩

end Hydra.Agent.Grpc.Completion

namespace Hydra.Agent.Grpc

open Hydra.Agent.ExecutionAuthority Hydra.Completion Hydra.WorkerExecution Hydra.WP Std.WP

local notation "Native" => Worker UInt64 UInt64 String Store.Realization.Bundle
  (Evidenced.Decision ByteArray)

end Hydra.Agent.Grpc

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
