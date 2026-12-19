module

public import HydraWorkerServer.Grpc.Completion
public import HydraWorker.ExecutionAuthority.Completion
public import HydraWorker.ExecutionAuthority.CompletionHistory
public import HydraNixExecution.NativeResult
public import HydraFoundationProof.WP
import all HydraNixExecution.NativeResult
import all HydraStore.PublicationEvidence
import all HydraWorkerServer.Grpc.Completion
public import HydraWorkerLaws.ExecutionAuthority.Completion

namespace Hydra.Agent.Grpc.Completion

open Hydra.Agent.ExecutionAuthority Hydra.Completion Hydra.WP Std.WP

open Hydra.Agent.Control (DispatchHandle Evidence)

local notation "Token" => ST.Internal.Void IO.RealWorld

local notation "Native" => Worker UInt64 UInt64 String Store.Realization.Bundle
  (Evidenced.Decision ByteArray)

variable {worker : Native} {handle : DispatchHandle} {echo : Evidence}
    {nix : System.FilePath} {s t : Token}

/-- Historical success fixes the exact encoded reference, including the
whole original handle and the NAR identity. -/
public theorem read_encode {bytes : ByteArray} {mode : NativeResult.DescriptorMode}
    {receipt : NativeResult.Receipt handle mode}
    (read : NativeResult.read handle bytes mode = some receipt) :
    receipt.encode = bytes := by
  unfold NativeResult.read at read
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at read
  obtain ⟨text, utf, encoded, _, accepted⟩ := read
  split at accepted
  · split at accepted
    · rename_i checks _
      simp only [Bool.and_eq_true, beq_iff_eq] at checks
      rcases encoded with ⟨version, binding, result, digest⟩
      dsimp only at checks
      rcases checks with ⟨⟨⟨_, rfl⟩, rfl⟩, repr⟩
      cases accepted
      dsimp only [NativeResult.Receipt.encode]
      rw [repr]
      unfold String.fromUTF8? at utf
      split at utf <;> cases utf
      rfl
    · cases accepted
  · cases accepted

/-- Two successful decodings of one terminal reference identify the entire
dispatch and result, including the generation and original assignment. -/
public theorem read_unique {one two : NativeResult.Dispatch} {bytes : ByteArray}
    {firstMode secondMode : NativeResult.DescriptorMode}
    {x : NativeResult.Receipt one firstMode} {y : NativeResult.Receipt two secondMode}
    (first : NativeResult.read one bytes firstMode = some x)
    (second : NativeResult.read two bytes secondMode = some y) :
    one = two ∧ x.result = y.result := by
  unfold NativeResult.read at first second
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at first second
  obtain ⟨text, utf, encoded, decoded, accepted⟩ := first
  obtain ⟨text', utf', encoded', decoded', accepted'⟩ := second
  cases Option.some.inj (utf.symm.trans utf')
  cases Option.some.inj (decoded.symm.trans decoded')
  split at accepted <;> try contradiction
  rename_i checks
  split at accepted' <;> try contradiction
  rename_i checks'
  simp only [Bool.and_eq_true, beq_iff_eq] at checks checks'
  have binding := checks.1.2.symm.trans checks'.1.2
  constructor
  · unfold NativeResult.Binding.ofHandle at binding
    rcases one with ⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩
    rcases two with ⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩
    cases binding
    rfl
  · split at accepted <;> try contradiction
    split at accepted' <;> try contradiction
    cases accepted
    cases accepted'
    rfl

/-- Reusing only the observed artifact, or even all the result fields, can
satisfy the descriptor check for another request. The original terminal
reference fails the mandatory decoder check at that other key. -/
public theorem result_is_not_a_receipt {handle : NativeResult.Dispatch} {bytes : ByteArray}
    {receipt : NativeResult.Receipt handle} {other : Key}
    (checked : NativeResult.read handle bytes = some receipt) (different : handle.key ≠ other) :
    let changed := { handle with key := other }
    NativeResult.accepts changed receipt.result = true ∧ NativeResult.read changed bytes = none := by
  intro changed
  refine ⟨receipt.accepted, ?_⟩
  cases read : NativeResult.read changed bytes with
  | none => rfl
  | some second => exact (different (congrArg (·.key) (read_unique checked read).1)).elim

private theorem eio_bind_ok {α β : Type} {x : IO α} {f : α → IO β}
    {b : β} {s t : Token} (ok : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok ok
  refine Triple.bind x f (fun a u => x s = .ok a u) ?_ ?_
  · refine Triple.intro fun u hu => ?_
    rw [EIO.wp_apply_eq]
    cases hxs : x u with
    | ok a u' => subst hu; exact hxs
    | error => trivial
  · intro a
    refine Triple.intro fun u ha => ?_
    rw [EIO.wp_apply_eq]
    cases hfa : f a u with
    | ok r v => intro hr hv; subst hr hv; exact ⟨a, u, ha, hfa⟩
    | error => trivial

private theorem eio_pure_ok {α : Type} {a b : α} {s t : Token}
    (ok : (pure a : IO α) s = .ok b t) : a = b ∧ s = t :=
  Triple.of_ok ok (Triple.pure a fun _ hs hr ht => ⟨hr, hs.symm.trans ht⟩)

section
set_option experimental.vcgen true

private theorem captured_path {client : Store.Nix.Client} {scope : Store.PublicationEvidence.Scope}
    {path : String} {root : Store.PublicationEvidence.Artifact}
    {capture : Store.PublicationEvidence.Receipt}
    (h : Store.PublicationEvidence.captureAt nix client scope path s = .ok (root, capture) t) :
    root.path = path := by
  apply Triple.of_ok h
  unfold Store.PublicationEvidence.captureAt
  vcgen
  · simp_all
    subst_vars
    exact Store.PublicationEvidence.resolve_path (by assumption)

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
  unfold NativeResult.captureWithClosureIn at checked
  by_cases heq : NativeResult.evidenceOf bundle = some echo
  · simp only [heq, ↓reduceIte] at checked
    obtain ⟨⟨root, cap⟩, u, hobs, hret⟩ := eio_bind_ok checked
    dsimp only at hret
    split at hret
    · obtain ⟨hpair, rfl⟩ := eio_pure_ok hret
      have hsome := Option.some.inj hpair
      have hr := Prod.mk.inj hsome
      have hc : cap = captured := hr.2
      have hres := hr.1
      subst hc
      have hpath : receipt.result.evidence = echo := by
        have h3 : root.path = echo.outputPath := captured_path hobs
        rw [← hres]
        cases echo
        exact congrArg (Protocol.WorkerControl.Evidence.mk _ _) h3
      have hdig : receipt.closureSha256? = some (Store.PublicationEvidence.closureSha256 cap.table) := by
        rw [← hres]
      have hart : receipt.result.artifact = root := by
        rw [← hres]
        rfl
      rw [← hart] at hobs
      exact ⟨heq, hpath, ⟨_, hobs⟩, hdig⟩
    · have hnone := (eio_pure_ok hret).1
      cases hnone
  · simp only [heq, ↓reduceIte] at checked
    have hnone := (eio_pure_ok checked).1
    cases hnone

private theorem capture_in_pair {bundle : Store.Realization.Bundle}
    {mode : NativeResult.DescriptorMode} {receipt : NativeResult.Receipt handle mode}
    (checked : NativeResult.captureIn mode nix handle echo bundle s = .ok (some receipt) t) :
    ∃ captured,
      NativeResult.captureWithClosureIn mode nix handle echo bundle s =
        .ok (some (receipt, captured)) t := by
  apply Triple.of_ok checked
  unfold NativeResult.captureIn
  vcgen
  all_goals simp_all

/-- A successful capture checks the bundle's sole output against the
echo and binds the receipt to that address. Physical store coherence
and availability are separate obligations. -/
public theorem capture_in_echo {bundle : Store.Realization.Bundle} {mode : NativeResult.DescriptorMode}
    {receipt : NativeResult.Receipt handle mode}
    (checked : NativeResult.captureIn mode nix handle echo bundle s = .ok (some receipt) t) :
    NativeResult.evidenceOf bundle = some echo ∧ receipt.result.evidence = echo := by
  obtain ⟨_, hcap⟩ := capture_in_pair checked
  have h := capture_with_closure_in hcap
  exact ⟨h.1, h.2.1⟩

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
      receipt.closureSha256? = some (Store.PublicationEvidence.closureSha256 captured.table) := by
  obtain ⟨captured, hcap⟩ := capture_in_pair checked
  have h := capture_with_closure_in hcap
  obtain ⟨scope, obs⟩ := h.2.2.1
  exact ⟨scope, captured, obs, h.2.2.2⟩

end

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
    (s t : Token) : Prop :=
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
    (result : Authorized.ResolveResult) (s t : Token) (mode : NativeResult.DescriptorMode := .exact) : Prop :=
  ∃ receipt : NativeResult.Receipt handle mode, receipt.result.evidence = echo ∧
    ((result = .alreadyCommitted ∧
      read handle.key s = .ok (.terminal (.succeeded receipt.encode)) t ∧
      NativeResult.read handle receipt.encode mode = some receipt) ∨
    ∃ history u, read handle.key s = .ok history u ∧
      (history = .unknown ∨ history = .pending ∨ history = .terminal .cancelled) ∧
      Fresh worker nix handle echo receipt result u t)

section
set_option experimental.vcgen true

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
  obtain ⟨⟨phase, localReply⟩, reply, u, v, obs, cached, matched, classifier, guard⟩ :=
    Worker.complete_proposed returned
  change localReply = some reply at matched
  subst localReply
  cases reply with
  | error =>
    have : False := Triple.of_ok classifier (Triple.pure none fun _ _ h _ => by cases h)
    exact this.elim
  | ok bundle =>
    obtain ⟨_ | receipt, u', hcap, hret⟩ := eio_bind_ok classifier
    · have hnone := (eio_pure_ok hret).1
      cases hnone
    · obtain ⟨hdec, rfl⟩ := eio_pure_ok hret
      cases hdec
      obtain ⟨named, same⟩ := capture_in_echo hcap
      refine ⟨receipt, same, rfl, phase, bundle, u, u', obs, cached, named, ?_, guard⟩
      cases mode <;> exact hcap

end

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
    (result : Authorized.ResolveResult) (s t : Token) (cut : Ledger) : Prop :=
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
  refine ⟨receipt, echoEq, ?_⟩
  have original := retained later (positive_read (.inl committed))
  have same : cut.read handle.key = .terminal (.succeeded receipt.encode) := by
    rcases branch with ⟨_, historical, _⟩ | ⟨_, _, seen, branch, fresh⟩
    · obtain ⟨_, recorded, suffix⟩ := aligned.1 _ historical
      exact retained suffix recorded
    · obtain ⟨_, _, _, _, obs, _, _, captured, guard⟩ := fresh
      obtain ⟨authority, uses, project⟩ := aligned.2
      obtain ⟨_, returned, suffix⟩ := project _ _ _ _ _ _ _ seen branch obs captured
        (guard.call uses)
      exact retained suffix (positive_read (returned.symm ▸ positive))
  rw [original] at same
  exact (Evidenced.Decision.succeeded.inj (Evidenced.Observation.terminal.inj same)).symm

/-- Fresh completion with durable publication custody: observation, exact
closure capture, successful publication of that exact closure, and only then
the guarded resolve call, in strict sequential order. -/
@[expose] public def PublishedFresh (worker : Native) (nix : System.FilePath)
    {mode : NativeResult.DescriptorMode} (publish : PublicationGate mode)
    (handle : DispatchHandle) (echo : Evidence) (receipt : NativeResult.Receipt handle mode)
    (result : Authorized.ResolveResult) (s t : Token) : Prop :=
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
    (s t : Token) : Prop :=
  ∃ receipt : NativeResult.Receipt handle mode, receipt.result.evidence = echo ∧
    ((result = .alreadyCommitted ∧
      read handle.key s = .ok (.terminal (.succeeded receipt.encode)) t ∧
      NativeResult.read handle receipt.encode mode = some receipt) ∨
    ∃ history u, read handle.key s = .ok history u ∧
      (history = .unknown ∨ history = .pending ∨ history = .terminal .cancelled) ∧
      PublishedFresh worker nix publish handle echo receipt result u t)

section
set_option experimental.vcgen true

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
  obtain ⟨⟨phase, localReply⟩, reply, u, v, obs, cached, matched, classifier, guard⟩ :=
    Worker.complete_proposed returned
  change localReply = some reply at matched
  subst localReply
  cases reply with
  | error =>
    have : False := Triple.of_ok classifier (Triple.pure none fun _ _ h _ => by cases h)
    exact this.elim
  | ok bundle =>
    have h : ∃ (receipt : NativeResult.Receipt handle mode)
        (captured : Store.PublicationEvidence.Receipt) (w : Token),
        NativeResult.captureWithClosureIn mode nix handle echo bundle u = .ok (some (receipt, captured)) w ∧
        publish handle bundle receipt captured w = .ok () v ∧
        decision = .succeeded receipt.encode := by
      apply Triple.of_ok classifier
      unfold publishedClassifier
      vcgen
      all_goals simp_all
    obtain ⟨receipt, captured, w, checked, published, rfl⟩ := h
    have hc := capture_with_closure_in checked
    exact ⟨receipt, hc.2.1, rfl, phase, bundle, captured, u, w, v, obs, cached, hc.1,
      checked, hc.2.2.2, published, guard⟩

end

end Hydra.Agent.Grpc.Completion
