module

public import HydraQueue.NamedRealizationConsumer
public import HydraQueue.BuildIngress
public import HydraNixExecution.NativeResult
public import HydraNixExecutionLaws.NativeResult
public import HydraNixLaws.Realization
public import HydraWorkerLaws.WorkerDispatch.Observation
public import HydraWorker.LaunchDescriptor.NamedCapacity
public import HydraWorker.LaunchDescriptor.Core
public import HydraAuthorityLaws.Execution.RequestResolution
import all HydraAuthorityLaws.Execution.RequestResolution
import all HydraQueue.NamedRealizationConsumer
import all HydraWorker.WorkerDispatch
import HydraFoundationProof.WP
public import HydraQueueLaws.BuildIngress

/-! The named worker's output comparison on a recovered result and the
separate question of whether an execution met a requested start bound. -/

namespace Hydra.Controller.NamedRealizationConsumer.Replay

open Hydra.Agent Hydra.RequestResolution Hydra.Controller.WorkerDispatch
open Hydra.WP Std.WP

section
set_option experimental.vcgen true

private theorem pure_apply {ε α : Type} (x : α) (s : World) :
    (pure x : EIO ε α) s = .ok x s := by
  apply Triple.ok_of
  vcgen

private theorem base_pure {α : Type} (x : α) (s : World) :
    (pure x : BaseIO α) s = ⟨x, s⟩ := by
  apply Triple.BaseIO_of
  vcgen

private theorem lift_base_apply {ε α : Type} (x : BaseIO α) (s : World) :
    (liftM x : EIO ε α) s = .ok (x s).val (x s).state := by
  cases hx : x s with
  | mk a u =>
    apply Triple.ok_of
    vcgen <;> grind

end

private theorem step {α β : Type} {x : ExceptT Error IO α} {a : α} {s t : World}
    (f : α → ExceptT Error IO β) (ok : x.run s = .ok (.ok a) t) :
    (x >>= f).run s = (f a).run t := by
  change (x.run >>= ExceptT.bindCont f) s = _
  rw [EIO.bind_of_ok _ ok]
  rfl

/-- The exact pure comparison passed to the worker dispatch client. -/
public def matchesOutput (work : LaunchDescriptor.Expected) (e : Control.Evidence) : Bool :=
  agrees work e

/-- A scripted active result. Only the matching completion command can
receive an abstention. A start would receive an unexpected reply. -/
public def scripted : Client where
  send _ cmd := pure <| .ok <| match cmd with
    | .bind => .binding .bound
    | .observe => .observation (some ⟨.active, some (.ok ⟨"drv", "out", "output"⟩)⟩)
    | .complete ⟨"drv", "out", "output"⟩ => .completion .abstained
    | _ => .observation none

/-- The active reply permits proposing the recovered output without a
fresh start. The scripted worker abstains from committing it. -/
public theorem active_proposes (grant : Grant) (s : ST.Internal.Void IO.RealWorld) :
    let work : LaunchDescriptor.Expected :=
      ⟨"profile", "drv", "out", some "output", some "/nix/store", some "daemon", some "daemon"⟩
    let reply : Control.Snapshot := ⟨.active, some (.ok ⟨"drv", "out", "output"⟩)⟩
    scripted.advance grant (pure <| matchesOutput work ·) s =
      .ok (.ok (.observed (some reply) none (some .abstained))) s := by
  extract_lets work reply
  have call (cmd : Control.Command) :
      (scripted.call grant cmd).run s =
        .ok (.ok <| match cmd with
          | .bind => .binding .bound
          | .observe => .observation (some ⟨.active, some (.ok ⟨"drv", "out", "output"⟩)⟩)
          | .complete ⟨"drv", "out", "output"⟩ => .completion .abstained
          | _ => .observation none) s := by
    unfold Client.call ExceptT.mk scripted
    dsimp only [ExceptT.run]
    rw [EIO.bind_of_ok _ (by rw [lift_base_apply, base_pure])]
    dsimp only
    exact pure_apply _ s
  have bound' : (scripted.bind grant).run s = .ok (.ok .bound) s := by
    unfold Client.bind
    rw [step _ (call .bind)]
    exact pure_apply _ s
  have seen' : (scripted.observe grant).run s =
      .ok (.ok (some ⟨.active, some (.ok ⟨"drv", "out", "output"⟩)⟩)) s := by
    unfold Client.observe
    rw [step _ (call .observe)]
    exact pure_apply _ s
  have hm : matchesOutput
      ⟨"profile", "drv", "out", some "output", some "/nix/store", some "daemon", some "daemon"⟩
      ⟨"drv", "out", "output"⟩ = true := by
    simp [matchesOutput, agrees]
  unfold Client.advance
  erw [step _ bound']
  simp only [↓reduceIte]
  erw [step _ seen']
  unfold Client.propose
  simp only [Option.bind]
  have acceptOk : (liftM (EIO.toBaseIO (pure (matchesOutput work ⟨"drv", "out", "output"⟩) : IO Bool)) :
      ExceptT Error IO (Except IO.Error Bool)).run s = .ok (.ok (.ok true)) s := by
    change (Bind.bind (liftM (EIO.toBaseIO (pure (matchesOutput work ⟨"drv", "out", "output"⟩) : IO Bool)) :
        IO (Except IO.Error Bool)) (fun a => pure (Except.ok a))) s = .ok (.ok (.ok true)) s
    rw [EIO.bind_of_ok _ (by rw [lift_base_apply, EIO.toBaseIO_eq_ok.mpr (pure_apply _ s)])]
    dsimp only
    rw [hm]
    exact pure_apply _ s
  erw [step _ acceptOk]
  dsimp only
  erw [step _ (call (.complete ⟨"drv", "out", "output"⟩))]
  exact pure_apply _ s

/-- Even with fresh input and a matching output, no classifier of just
the expected work and output can recover a separate start cutoff. -/
public theorem start_not_determined (work : LaunchDescriptor.Expected) (e : Control.Evidence)
    (matchOutput : matchesOutput work e = true) :
    let request : Request Unit LaunchDescriptor.Expected Nat := ⟨⟨0, 1⟩, (), work, some 2, some 2⟩
    let attempt : Attempt UInt64 Unit Nat := ⟨request.key, 7, 1, (), 2, some 2⟩
    let policy : Policy Unit LaunchDescriptor.Expected UInt64 Unit Nat Control.Evidence Unit :=
      ⟨fun r _ evidence => matchesOutput r.intent evidence = true, fun _ _ _ => False⟩
    request.admits policy attempt (.success e) ∧
    ∀ earlier ∈ [some 1, none], ∀ classify : LaunchDescriptor.Expected → Control.Evidence → Prop,
      ¬ ((classify work e ↔ request.admits policy attempt (.success e)) ∧
        (classify work e ↔ request.admits policy {attempt with startedAt := earlier} (.success e))) := by
  intro request attempt policy
  refine ⟨?_, ?_⟩
  · simp [request, policy, attempt, Request.admits, Request.fresh, matchOutput]
  intro earlier old classify
  simp at old
  rcases old with rfl | rfl <;> simp [request, policy, attempt, Request.admits, Request.fresh, matchOutput]

/-- Tie the named expectation to the selected work and logical store.
Approval of the enclosing request, policy and placement is separate. -/
public def Selected (build : BuildIngress.Build) (work : LaunchDescriptor.Expected) : Prop :=
  build.derivationPath = work.derivationPath ∧ build.outputName = work.outputName ∧
  build.expectedPath = work.outputPath ∧ some build.storeDir = work.storeDir

/-- A missing expectation leaves the realized path open. A known path
must agree even when derivation and output name already match. -/
public def Fits (build : BuildIngress.Build) (e : Control.Evidence) : Prop :=
  e.derivationPath = build.derivationPath ∧ e.outputName = build.outputName ∧
    ∀ path, build.expectedPath = some path → path = e.outputPath

public theorem matches_iff {build work} (selected : Selected build work) (e : Control.Evidence) :
    matchesOutput work e ↔ Fits build e := by
  obtain ⟨drv, output, path, _⟩ := selected
  unfold Fits
  rw [drv, output, path]
  cases h : work.outputPath <;> simp [matchesOutput, agrees, h, and_assoc]

/-- A policy of reuse for a previously approved local selection. Require
provenance for this caller, accepted build and complete grant. A diagnostic
cannot supply definitive failure under this policy. -/
public def reuse (approved : BuildIngress.Identity → BuildIngress.Build → Control.DispatchHandle → Prop) :
    Policy BuildIngress.Identity BuildIngress.Build UInt64 Control.DispatchHandle Nat Control.Evidence Unit :=
  ⟨fun request attempt result =>
    approved request.principal request.intent attempt.provenance ∧ Fits request.intent result,
    fun _ _ _ => False⟩

/-- Only a local success offers application evidence. -/
public def report (snapshot : Control.Snapshot) : WorkerObservation Control.Evidence Unit :=
  match snapshot.localReply with
  | some (.ok e) => .success e
  | _ => .unconfirmed

local notation "World" => ST.Internal.Void IO.RealWorld
local notation "Accepted" => Request BuildIngress.Identity BuildIngress.Build Nat
local notation "Issued" => Attempt UInt64 Control.DispatchHandle Nat

/-- Pair the retained request and the attributed attempt with the exact
descriptor the named consumer interpreted. Time bounds need a separate
classifier. The worker cannot establish registration from this descriptor. -/
public structure Linked (r : Accepted) (a : Issued) (h : Control.DispatchHandle)
    (work : LaunchDescriptor.Expected) : Prop where
  /-- This grant concerns the original request generation. -/
  key : h.key = r.key
  /-- The attempt uses this same handle throughout. -/
  attribution : a.key = h.key ∧ a.claimant = h.dispatch.claimant ∧
    a.assignment = h.dispatch.assignment ∧ a.provenance = h
  /-- The original descriptor decodes to this expectation. -/
  decoded : ∃ inner, LaunchDescriptor.NamedCapacity.interpret h.dispatch.descriptor = .ok (inner, work)
  /-- The caller's selection agrees, including presence of an expected path. -/
  selection : Selected r.intent work
  /-- This local reuse policy has neither an input nor a start cutoff. -/
  reusable : r.inputNotBefore = none ∧ r.startNotBefore = none

variable {r : Accepted} {a : Issued} {h : Control.DispatchHandle} {work : LaunchDescriptor.Expected}
  {approved : BuildIngress.Identity → BuildIngress.Build → Control.DispatchHandle → Prop}

/-- A matched output supplies exactly the reusable positive proposal
when the retained provenance is approved. The label remains in r.intent. -/
public theorem Linked.proposes (link : Linked r a h work) (snapshot : Control.Snapshot) (decision) :
    r.propose (reuse approved) a (report snapshot) = some decision ↔
      ∃ e, snapshot.localReply = some (.ok e) ∧ approved r.principal r.intent h ∧
        matchesOutput work e = true ∧ decision = .succeeded e := by
  rw [Request.propose_eq_some_iff]
  rcases seen : snapshot.localReply with _ | ⟨(_|_)⟩ <;>
    simp [report, seen, Request.admits, reuse, Request.fresh, link.reusable.1, link.reusable.2,
      link.attribution.1, link.key, link.attribution.2.2.2, WorkerObservation.proposal,
      matches_iff link.selection, and_assoc, eq_comm]

/-- The completion leg uses exactly the evidence admitted by the
request. Abstention makes no further call after the final observation. -/
public def Responds (r : Accepted) (a : Issued)
    (approved : BuildIngress.Identity → BuildIngress.Build → Control.DispatchHandle → Prop)
    (client : Client) (snapshot : Control.Snapshot) (reply : Option Control.CompletionReply)
    (s t : World) : Prop :=
  match reply with
  | none => r.propose (reuse approved) a (report snapshot) = none ∧ s = t
  | some result => ∃ e, r.propose (reuse approved) a (report snapshot) = some (.succeeded e) ∧
      Sent client a.provenance (.complete e) (.completion result) s t

private theorem respond_iff {client : Client} {snapshot : Control.Snapshot}
    {reply : Option Control.CompletionReply} {s t : World}
    (link : Linked r a h work) (allowed : approved r.principal r.intent h) :
    Proposal client h (pure <| matchesOutput work ·) snapshot reply s t ↔
      Responds r a approved client snapshot reply s t := by
  have abstain : r.propose (reuse approved) a (report snapshot) = none ↔
      ¬ ∃ e, snapshot.localReply = some (.ok e) ∧ matchesOutput work e = true := by
    simp [Option.eq_none_iff_forall_not_mem, Option.mem_def, link.proposes, allowed]
    grind
  have ret (b c : Bool) (u v : World) : (pure b : IO Bool) u = .ok c v ↔ b = c ∧ u = v := by
    rw [pure_apply]
    exact ⟨fun h => by cases h; exact ⟨rfl, rfl⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  cases reply <;> rcases seen : snapshot.localReply with _ | ⟨(_|_)⟩ <;>
    simp [Responds, Proposal, seen, abstain, link.proposes, allowed, link.attribution.2.2.2,
      ret]

/-- A successful advance with a final snapshot, both on a recovered
binding and after Start. A completion reply is not a commitment. -/
public theorem advance_iff {client : Client} {grant : Grant} {snapshot : Control.Snapshot}
    {started : Option Hydra.WorkerExecution.StartResult}
    {reply : Option Control.CompletionReply} {s t : World}
    (link : Linked r a grant.handle work) (allowed : approved r.principal r.intent grant.handle) :
    client.advance grant (pure <| matchesOutput work ·) s =
      .ok (.ok (.observed (some snapshot) started reply)) t ↔
    snapshot.replyFitsPhase = true ∧
      ∃ b u v, Sent client grant.handle .bind (.binding .bound) s b ∧
        CheckedBeforeObservation client grant.handle snapshot started b u ∧
        Sent client grant.handle .observe (.observation (some snapshot)) u v ∧
        Responds r a approved client snapshot reply v t := by
  simp only [advance_observed_iff, respond_iff link allowed]

/-- A returned completion request fixes the local success evidence, but
does not authenticate a policy label. The same evidence qualifies under
the caller's policy exactly when this retained association is approved. -/
public theorem completion_iff_approved {client : Client} {grant : Grant}
    {snapshot : Control.Snapshot} {started : Option Hydra.WorkerExecution.StartResult}
    {reply : Control.CompletionReply} {s t : World}
    (link : Linked r a grant.handle work)
    (returned : client.advance grant (pure <| matchesOutput work ·) s =
      .ok (.ok (.observed (some snapshot) started (some reply))) t) :
    ∃ e v, snapshot.localReply = some (.ok e) ∧ Fits r.intent e ∧
      Sent client grant.handle (.complete e) (.completion reply) v t ∧
      (r.propose (reuse approved) a (report snapshot) = some (.succeeded e) ↔
        approved r.principal r.intent grant.handle) := by
  obtain ⟨_, _, _, _, _, _, emitted⟩ := advance_observed returned
  unfold Proposal at emitted
  split at emitted
  · rename_i e observed
    obtain ⟨v, accepted, sent⟩ := emitted
    dsimp only at accepted
    rw [pure_apply] at accepted
    obtain ⟨yes, eq⟩ := EST.Out.ok.inj accepted
    cases eq
    refine ⟨e, _, observed, (matches_iff link.selection e).mp yes, sent, ?_⟩
    simp [link.proposes, observed, yes]
  · cases emitted.1

/-- A local diagnostic or a missing local response offers no decision.
The neutral authority state is unchanged regardless of previous evidence. -/
public theorem inconclusive {snapshot : Control.Snapshot}
    (unknown : snapshot.localReply = none ∨ snapshot.localReply = some (.error ()))
    (state : Hydra.Completion.Evidenced.State UInt64 UInt64 String Control.Evidence) :
    r.resolve (reuse approved) a (report snapshot) state = (none, state) := by
  have absent : report snapshot = .unconfirmed := by
    rcases unknown with h | h <;> simp [report, h]
  rw [absent, Request.resolve_unconfirmed]

/-- When no path was supplied, distinct realized paths for the same
derivation and output name pass the same comparison. -/
public theorem path_unconstrained {build : BuildIngress.Build} (selected : Selected build work)
    (floating : build.expectedPath = none) (path : String) :
    matchesOutput work ⟨build.derivationPath, build.outputName, path⟩ = true := by
  rw [matches_iff selected]
  simp [Fits, floating]

/-- Approval by one particular label distinguishes two retained policies
even when both grants select identical work. No decision procedure seeing
only the worker's expectation and evidence can implement both answers. -/
public theorem label_not_determined {other : Accepted} {second : Issued}
    {next : Control.DispatchHandle} {e : Control.Evidence}
    (first : Linked r a h work) (later : Linked other second next work)
    (different : other.intent.policy ≠ r.intent.policy)
    (matched : matchesOutput work e = true) :
    let policy := reuse (fun _ build _ => build.policy = r.intent.policy)
    let observation := report ⟨.active, some (.ok e)⟩
    r.propose policy a observation = some (.succeeded e) ∧
      other.propose policy second observation = none ∧
      ∀ classify : LaunchDescriptor.Expected → Control.Evidence → Prop,
        ¬ ((classify work e ↔ r.propose policy a observation = some (.succeeded e)) ∧
          (classify work e ↔ other.propose policy second observation = some (.succeeded e))) := by
  intro policy observation
  have yes : r.propose policy a observation = some (.succeeded e) := by
    simp [policy, observation, first.proposes, matched]
  have no : other.propose policy second observation = none := by
    simp [policy, observation, Option.eq_none_iff_forall_not_mem, Option.mem_def, later.proposes, different]
  exact ⟨yes, no, by simp [yes, no]⟩

open Hydra.Store.Realization in
/-- Relate a completion on the approved route to its original checked
native build report. An absent expected path does not dispense with a
reported output. Attribution of that report to the worker is external. -/
public theorem native_proposal {client : Client} {grant : Grant}
    {snapshot : Control.Snapshot} {started : Option Hydra.WorkerExecution.StartResult}
    {reply : Control.CompletionReply} {s t : World}
    {store dir document drv json name path} {bundle selected : Bundle}
    (link : Linked r a grant.handle work)
    (allowed : approved r.principal r.intent grant.handle)
    (returned : client.advance grant (pure <| matchesOutput work ·) s =
      .ok (.ok (.observed (some snapshot) started (some reply))) t)
    (built : observeBuild store dir document drv json = .ok bundle)
    (chosen : bundle.selectOutput? name = some (path, selected))
    (attributed : ∀ e, snapshot.localReply = some (.ok e) → NativeResult.evidenceOf selected = some e) :
    drv = r.intent.derivationPath ∧ name = r.intent.outputName ∧
    (∀ expected, r.intent.expectedPath = some expected → expected = path) ∧
    (name, path) ∈ bundle.reportedOutputs ∧ selected.client = store ∧ selected.storeDir = dir ∧
    (∃ base : String, (dir / base).toString = drv ∧ document.find? base = some selected.declaration) ∧
    ∃ e v, r.propose (reuse approved) a (report snapshot) = some (.succeeded e) ∧
      Sent client grant.handle (.complete e) (.completion reply) v t ∧
      e.derivationPath = drv ∧ e.outputName = name ∧ e.outputPath = path := by
  obtain ⟨e, v, seen, fits, sent, agrees⟩ := completion_iff_approved (approved := approved) link returned
  obtain ⟨derivation, outputs⟩ := NativeResult.evidenceOf_exact (attributed e seen)
  obtain ⟨found, singleton, same, handle, scope⟩ := Bundle.selectOutput_sound chosen
  rw [singleton] at outputs
  obtain ⟨output, value⟩ : name = e.outputName ∧ path = e.outputPath := by simpa using outputs
  obtain ⟨origin, target, root⟩ := observeBuild_scope built
  have exactDrv := derivation.symm.trans (same.trans origin)
  obtain ⟨base, resolved, entry⟩ := observeBuild_declaration built
  refine ⟨exactDrv.symm.trans fits.1, output.trans fits.2.1, fun expected h =>
    (fits.2.2 expected h).trans value.symm, ?_, handle.trans target, scope.trans root,
    ⟨base, resolved, ?_⟩, e, v, agrees.mpr allowed, sent, exactDrv, output.symm, value.symm⟩
  · rw [observeBuild_outputs built]
    exact Bundle.output_mem found
  · rw [Bundle.selectOutput_declaration chosen]
    exact entry

end Hydra.Controller.NamedRealizationConsumer.Replay
