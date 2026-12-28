module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Settlement
public import HydraQueuePostgres.Issuer
public import HydraQueuePostgres.Setup
public import HydraDeliveryPostgres.NamedDelivery.Managed.PlacementSet
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraQueueNix.NamedPlacement.Offer
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraWorkerServerLaws.Grpc
public import HydraWebGatewayLaws.Jobsets.ReadObservation
public import HydraStoreNixLaws.DurablePublication
public import HydraSystemLaws.Store.PublicationRefinement.Joint
import all HydraQueuePostgres.Issuer
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Settlement
import all HydraWeb.Bootstrap
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.Setup
import all HydraWorkerServer.Grpc.Completion
import all HydraWorkerServerLaws.Grpc
import all HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import all HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
import all HydraQueuePostgres.GroupEvaluationBudget
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
import all HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
import all HydraStore.DurablePublication
import all HydraStore.Retention
import all HydraStore.PublicationEvidence
import all HydraStoreNixLaws.PublicationEvidence
import all HydraSystemLaws.Store.PublicationRefinement
import all HydraWeb.Jobsets.DurableEvaluator
import all HydraWeb.Jobsets.Durable

/-! A grouped trigger names historical work, not a live cache entry. The child
may succeed independently of evaluator settlement. Recovery owes the same
work and a new, joint observation of its signed closure at the receiver. -/

namespace Hydra.Controller.ManagedPublication

open Lean Hydra.Agent Hydra.Completion Hydra.Store Hydra.WP Std.WP
open Hydra.Web.Jobsets Hydra.Web.Jobsets.DurableService
open NamedEvaluationMaterialization.Postgres Issuer
open NamedRealizationConsumer.Postgres.ManagedObservation
open RealizationHandoff (SelectedIntent)

local notation "Raw" => JobsetRunRegistry.Run ByteArray ByteArray
local notation "Named" => (fun h => NativeResult.Receipt h NativeResult.DescriptorMode.named)
local notation "decodeNamed" => (fun h b => NativeResult.read h b NativeResult.DescriptorMode.named)
local notation "render" => NamedPlacement.encodeOffer
local notation "ro" => Hydra.Sql.Postgres.readOnlyTx "write during grouped publication observation"

variable {s t u v : World}

section Trigger
variable {link checked : ManagedWarm.GroupLink} {scope : String} {token : ByteArray}
  {placement : EvaluationEnrollment.Placement} {id : Evaluator.JournalAuthority.Id}
  {result : Successor.Observation.Producer × Option (SelectedIntent × Key)}

/-- A checked producer requires a read of the original occurrence. -/
public theorem read_trigger {eff}
    (ok : Successor.Observation.inspectAnyGroup link eff scope token placement id (some render) s = .ok (some result) t) :
    ∃ checked a b raw, verifiedGroup link s = .ok checked a ∧
      Reconcile.triggerAt link.evaluator scope token placement a = .ok ⟨scope, token, raw⟩ b := by
  unfold Successor.Observation.inspectAnyGroup at ok
  obtain ⟨l, _, verified, ok⟩ := OptionT.bind_some ok
  obtain ⟨trigger, _, found, _⟩ := OptionT.bind_some ok
  have seen := OptionT.lift_some found
  rw [(ScheduledObservation.pinned (OptionT.lift_some verified)).1] at seen
  obtain ⟨rfl, rfl⟩ := ScheduledObservation.requested seen
  exact ⟨l, _, _, _, OptionT.lift_some verified, seen⟩

/-- Missing is established by an absent row, not a transport error. -/
public theorem missing_trigger {eff reg}
    (verified : verifiedGroup link s = .ok checked u)
    (served : checked.evaluator.config.scopes.contains scope = true)
    (opened : Scheduled.registry checked.evaluator u = .ok reg v)
    (missing : reg.lookup scope.toUTF8 token v = .ok none t) :
    Successor.Observation.inspectAnyGroup link eff scope token placement id (some render) s =
      .error (IO.userError "missing scheduled trigger") t := by
  have h : Reconcile.triggerAt checked.evaluator scope token placement u =
      .error (IO.userError "missing scheduled trigger") t := by
    unfold Reconcile.triggerAt Scheduled.lookupPlacement
    simp only [served, ↓reduceIte]
    apply EIO.bind_of_error
    rw [EIO.bind_of_ok _ opened, EIO.bind_of_ok _ missing]; exact EIO.throw_eq _ _
  have l := OptionT.lift_some_iff.mpr verified
  have k : (OptionT.lift (Reconcile.triggerAt checked.evaluator scope token placement)).run u =
      .error (IO.userError "missing scheduled trigger") t := EIO.bind_of_error _ h
  unfold Successor.Observation.inspectAnyGroup
  apply EIO.bind_error_iff.mpr
  exact .inr ⟨_, _, l, EIO.bind_of_error _ k⟩

end Trigger

section
set_option experimental.vcgen true

/-- Dropping the pooled policy cannot turn a pooled lookup into an ordinary one. -/
public theorem omitted_budget {tx wire scope project jobset history origin alloc}
    (pool : GroupEvaluationBudget.Postgres.hasGroupPool tx s = .ok true t) :
    GroupEvaluationBudget.Postgres.verifySetupLane tx wire scope none project jobset history origin alloc s =
      .error (IO.userError "managed fleet has a shared evaluation group budget; evaluationGroupBudget is required") t := by
  unfold GroupEvaluationBudget.Postgres.verifySetupLane GroupEvaluationBudget.Postgres.withMatchingPoolPolicy
  rw [EIO.bind_of_ok _ pool]; exact EIO.throw_eq _ _

/-- The read-only placement port returned these successful terminal bytes. -/
public def RecordedBytes (read : String → IO String) (c : DurableQueue.PostgresAdmission.Identity.Config)
    (key : Key) (bytes : ByteArray) (s t : World) : Prop :=
  receipt (resultReader read c) key s = .ok (.terminal (.succeeded bytes)) t

/-- The successful grouped result follows the observed winner (even a
replacement). The exact canonical terminal bytes were read after the
placement observation, not inferred from a charge, exit or status. -/
public theorem winning_receipt {read history scope rule item key fleet}
    {c : DurableQueue.PostgresAdmission.Identity.Config}
    {o : Observation rule c.limits item key} {r : PlacementResult Named o}
    (ok : readPlacementResult decodeNamed read c history scope rule item key fleet s = .ok ⟨o, some r⟩ t) :
    let g := r.grant.row
    g.call.key = key ∧ (o.inputs r.index).intent = item ∧
    g.call = callAt (o.inputs r.index).call g.assignment ∧
    ∃ a, observe read c history scope rule item key fleet s = .ok o a ∧
      RecordedBytes read c key r.evidence.encode a t ∧
      NativeResult.read (g.call.handle g.assignment) r.evidence.encode .named = some r.evidence := by
  obtain ⟨call, address, same, _⟩ := o.unique r.chosen
  refine ⟨address, same, call, ?_⟩
  apply Triple.of_ok ok; unfold readPlacementResult; vcgen <;> subst_vars
  all_goals cases ‹Sigma.mk _ _ = _›.symm
  have eq := Hydra.Agent.Grpc.Completion.read_encode ‹NativeResult.read _ _ _ = some _›
  refine ⟨_, ‹observe _ _ _ _ _ _ _ _ _ = _›, ?_⟩
  dsimp only; rw [eq]; exact ⟨by assumption, by assumption⟩

variable {env : HistoryEnv} {json : Json} {scope token : String}
  {id : Evaluator.JournalAuthority.Id} {e d : ScheduledObservation.History} {link : ManagedWarm.GroupLink}

/-- The actual prefix before checking a trigger. In particular the pooled
lane has to be checked on the configured destination, not the evaluator. -/
public def Opened (env : HistoryEnv) (json : Json) (id : Evaluator.JournalAuthority.Id)
    (e d : ScheduledObservation.History) (link : ManagedWarm.GroupLink) (s t : World) : Prop :=
  let c := env.queue
  (0 < c.rule.placements.size && c.destination.registry == c.destination.ledger) = true ∧
  Hydra.Config.decodeObj json (checkGroupQueue · c) = .ok () ∧
  (openReadOnlyGroupLinkM render "write during grouped publication observation").run env s =
    .ok (id, e, d, link) t

/-- The issuer propagates a failed trigger lookup; a registered trigger
without a delivered realization has a different diagnostic. Neither reaches
the result lookup or the cache. -/
public theorem cold_refusal {err : IO.Error}
    (opened : Opened env json id e d link s u)
    (cold :
      let inspect := Successor.Observation.inspectAnyGroup link (render d.config.limits)
        scope token.toUTF8 env.queue.evaluationPlacement id (some render)
      inspect u = .error err t ∨
      (err = IO.userError "missing grouped realization" ∧
        (inspect u = .ok none t ∨ ∃ p, inspect u = .ok (some (p, none)) t))) :
    readPublishedFor render decodeNamed true env env.queue json scope token s = .error err t := by
  obtain ⟨ready, checked, opened⟩ := opened
  unfold readPublishedFor
  simp only [ready, ↓reduceIte, checked, IO.ofExcept_ok_eq,
    EIO.bind_of_ok _ (EIO.pure_eq ..), EIO.bind_of_ok _ opened]
  rcases cold with failed | ⟨rfl, absent | ⟨p, pending⟩⟩
  · exact EIO.bind_of_error _ failed
  · rw [EIO.bind_of_ok _ absent]; exact EIO.throw_eq _ _
  · rw [EIO.bind_of_ok _ pending]; exact EIO.throw_eq _ _

/-- The issuer's authenticated selection, before the child outcome read.
The raw registration, producer, delivered key and resolved rule must agree
whether the placement is still pending or has already succeeded. -/
public def SelectionRead (env : HistoryEnv) (json : Json) (scope token : String)
    (raw : Raw) (producer : Successor.Observation.Producer) (item : SelectedIntent) (key : Key)
    (rule : NamedEvaluationMaterialization.Rule) (d : ScheduledObservation.History) (s z : World) : Prop :=
  let c := env.queue
  ∃ id e link a b limits policy,
    Opened env json id e d link s a ∧
    Successor.Observation.inspectAnyGroup link (render d.config.limits) scope token.toUTF8
      c.evaluationPlacement id (some render) a = .ok (some (producer, some (item, key))) b ∧
    (∃ checked u v, verifiedGroup link a = .ok checked u ∧
      Reconcile.triggerAt link.evaluator scope token.toUTF8 c.evaluationPlacement u =
      .ok ⟨scope, token.toUTF8, raw⟩ v) ∧
    GroupExpansion.resolveRuleForItem e.ledger d.ledger (Sql.encodeBlob (ScheduledObservation.groupPolicyBytes link))
      c.rule d.config.limits item b = .ok (rule, limits, policy) z

/-- The exact result of one grouped issuer read. The roster resolution is
part of the read, so old selections need not use today's enrollment. -/
public def GroupedRead (env : HistoryEnv) (json : Json) (scope token : String)
    (raw : JobsetRunRegistry.Run ByteArray ByteArray)
    (producer : Successor.Observation.Producer) (item : SelectedIntent) (key : Key)
    (answer : Σ h, NativeResult.Receipt h .named) (s t : World) : Prop :=
  let c := env.queue
  ∃ rule d z, SelectionRead env json scope token raw producer item key rule d s z ∧
    ∃ o : Observation rule d.config.limits item key, ∃ r : PlacementResult Named o,
      readPlacementResult decodeNamed (ro d.ledger · true) d.config c.wireHistory c.scope rule item key
        (some (c.rule.placements.map (·.claimant))) z = .ok ⟨o, some r⟩ t ∧
      answer = ⟨_, r.evidence⟩

/-- The issuer key and assignment belong to the same read as the receipt. -/
public theorem grouped_winner {req gen assignment answer}
    (ok : readPublishedFor render decodeNamed true env env.queue json scope token s =
      .ok (req, gen, assignment, answer) t) :
    answer.fst.key = ⟨req, gen⟩ ∧ answer.fst.dispatch.assignment = assignment ∧
    ∃ raw p item, GroupedRead env json scope token raw p item answer.fst.key answer s t := by
  apply Triple.of_ok ok; unfold readPublishedFor; vcgen <;> subst_vars
  all_goals cases ‹(_, _, _, _) = (req, gen, assignment, answer)›
  · rfl
  · rfl
  rename_i b p item key limits policy z resolved w o r inspected read
  change ∃ _ _ _, GroupedRead _ _ _ _ _ _ _ r.grant.row.call.key _ _ _
  rw [(o.unique r.chosen).2.1]
  obtain ⟨checked, u, v, raw, verified, found⟩ := read_trigger inspected
  exact ⟨raw, p, item, effRule, d, z, ⟨authority, e, link, _, b, limits, policy,
    ⟨by assumption, by assumption, by assumption⟩, inspected, ⟨checked, u, v, verified, found⟩, resolved⟩, o, r, read, rfl⟩

end

open PublicationEvidence DurablePublication

section
set_option experimental.vcgen true

/-- Invert a capture *with* trust options. The final recursive read and the
verification of the bytes must be interpreted at the same receiving view. -/
public theorem pinned_capture {nix client dest roots expected opts received}
    (ok : captureWithVerifyOptions nix client dest roots (some expected) opts s = .ok received t) :
    received.scope = dest ∧ received.selector = client.store ∧ received.roots = roots ∧
    received.table = expected ∧
    ∃ a b stdout before after,
      Query nix client dest roots before s a ∧ sameObservation before expected = true ∧
      Command nix client (#["store", "verify"] ++ opts ++ #["--stdin"])
        (some (String.intercalate "\n" (expected.toList.map Prod.fst) ++ "\n")) stdout a b ∧
      Query nix client dest roots after b t ∧ sameObservation expected after = true := by
  apply Triple.of_ok ok; unfold captureWithVerifyOptions verifyCapturedWith; vcgen <;> subst_vars
  all_goals try rfl
  rename_i a first match_ closed stdout b verify _ last same
  exact ⟨a, b, stdout, before, after, first_read first, match_, command_returned verify,
    query_returned last, same⟩

/-- The cache observation for this exact root in one store namespace. -/
public def RemoteRows (nix : System.FilePath) (cache : Nix.Client) (dest : PublicationEvidence.Scope)
    (root : Artifact) (raw : String) (table : Table) (s t : World) : Prop :=
  readRemoteClosure nix cache.store dest.storeDir #[root.path] s = .ok (raw, table) t

/-- A corrupt or late cache revision with intact roots but a different
closure digest is rejected before copying, independent of verification. -/
public theorem changed_cache {nix cache client dest root digest pub raw table}
    (seen : RemoteRows nix cache dest root raw table s t)
    (intact : checkClosure table #[root] = true) (wrong : digest ≠ closureSha256 table) :
    DurablePublication.recover nix cache client dest root (some digest) (some pub) false s =
      .error (IO.userError "remote binary cache closure digest differs from the recorded worker receipt") t := by
  unfold RemoteRows at seen; unfold DurablePublication.recover
  rw [EIO.bind_of_ok _ seen]
  simp only [intact, Option.all_some, beq_iff_eq, wrong, ↓reduceIte, EIO.bind_throw_eq]

/-- Remote metadata, pinned signature check and copy with the same trust policy. -/
public def VerifiedCopy (nix : System.FilePath) (cache client : Nix.Client) (dest : PublicationEvidence.Scope)
    (root : Artifact) (pub : String) (table : Table) (opts : Array String) (s t : World) : Prop :=
  ∃ raw a b c out,
    RemoteRows nix cache dest root raw table s a ∧
    verifyRemoteSignatures nix cache.store raw table (some pub) a = .ok () b ∧
    verifyTrustOptions (some pub) b = .ok opts c ∧
    runNix nix (freshCacheArgs ++ opts ++ #["copy"] ++ copyModeArgs false ++
      #["--from", cache.store, "--to", client.store, "--", root.path]) none none c = .ok out t

/-- A pinned download checks the entire remote closure against the recorded
root and digest, runs remote signature verification, and recaptures those
same rows locally with the configured trust options. It is not a GC pin. -/
public theorem recover_checked {nix cache client dest root digest pub received}
    (ok : DurablePublication.recover nix cache client dest root (some digest) (some pub) false s =
      .ok received t) :
    received.scope = dest ∧ received.selector = client.store ∧ received.roots = #[root] ∧
    closureSha256 received.table = digest ∧
    ∃ opts z, VerifiedCopy nix cache client dest root pub received.table opts s z ∧
      captureWithVerifyOptions nix client dest #[root] (some received.table) opts z = .ok received t := by
  apply Triple.of_ok ok; unfold DurablePublication.recover; vcgen <;> subst_vars
  all_goals obtain ⟨scope, selector, roots, table, _⟩ := pinned_capture ‹captureWithVerifyOptions _ _ _ _ (some _) _ _ = _›
  · exact scope
  · exact selector
  · exact roots
  · exact (eq_of_beq (show (digest == closureSha256 received.table) = true from by assumption)).symm
  · rw [table]; exact ⟨copyTrust, _, ⟨_, _, _, _, _, by assumption, ‹_›, ‹_›, ‹_›⟩, ‹_›⟩

end

section Retained
open Retention
set_option experimental.vcgen true

variable {reg : Registry} {pin : Retained} {tag : String} {opts : Array String}

/-- Recover the final checked capture with explicit trust options, both
when a root had to be installed and on an already-live binding. -/
public def Captured (reg : Registry) (tag : String) (pin : Retained) (opts : Array String) : Prop :=
  ∃ x y, captureWithVerifyOptions reg.nix reg.client ⟨reg.destination, tag, reg.storeDir⟩
    pin.observation.roots (some pin.original) opts x = .ok pin.observation y

private theorem captured_scope {table : Table} {roots} {r : Receipt}
    (h : captureWithVerifyOptions reg.nix reg.client ⟨reg.destination, tag, reg.storeDir⟩
      roots (some table) opts s = .ok r t) :
    r.scope.observation = tag ∧ ∃ a, captureWithVerifyOptions reg.nix reg.client
      ⟨reg.destination, tag, reg.storeDir⟩ r.roots (some table) opts a = .ok r t := by
  obtain ⟨scope, _, exactRoots, _⟩ := pinned_capture h
  exact ⟨congrArg PublicationEvidence.Scope.observation scope, s, exactRoots ▸ h⟩

/-- Even replay needs a current verified capture, not just historical bytes. -/
public theorem rechecked {ref} (nonempty : opts.toList ≠ [])
    (ok : reg.observeReferenceWithVerifyOptions ref tag opts s = .ok (.retained pin) t) :
    Handle.decodeReference ref = .ok pin.handle ∧ Captured reg tag pin opts := by
  apply Triple.of_ok ok
  unfold Registry.observeReferenceWithVerifyOptions observeWith Retention.receipt
  vcgen <;> simp_all
  all_goals cases ‹{ handle := _, original := _, observation := _, exactMetadata := _ } = pin›
  · rfl
  · obtain ⟨_, a, h⟩ := captured_scope (reg := reg) ‹captureWithVerifyOptions _ _ _ _ (some _) _ _ = _›; exact ⟨a, _, h⟩

private theorem pinned_finish {binding : Binding} {prior : Receipt}
    (nonempty : opts.toList ≠ [])
    (h : finishWith reg binding.handle binding prior opts s = .ok pin t)
    (earlier : ∃ x y roots, captureWithVerifyOptions reg.nix reg.client
      ⟨reg.destination, tag, reg.storeDir⟩ roots (some binding.table) opts x = .ok prior y) :
    Captured reg tag pin opts := by
  obtain ⟨x, y, _, prev⟩ := earlier
  obtain ⟨label, a, run⟩ := captured_scope (reg := reg) prev
  unfold finishWith at h; obtain ⟨_, _, _, h⟩ := EIO.bind_ok h; obtain ⟨_, _, _, h⟩ := EIO.bind_ok h
  apply Triple.of_ok h; unfold Retention.receipt; vcgen <;> simp_all
  · subst_vars; clear run prev
    obtain ⟨_, b, actual⟩ := captured_scope (reg := reg) ‹captureWithVerifyOptions _ _ _ _ (some _) _ _ = _›
    exact ⟨b, _, actual⟩
  · subst_vars; exact ⟨a, y, run⟩

private theorem prepared {key : String} {b : Binding} {table : Table} (nonempty : opts.toList ≠ [])
    {keep : Binding → Receipt → IO Retained}
    (ok : prepareLockedWith reg key b table tag keep opts s = .ok pin t) :
    (∃ a z, released reg key a = .ok false z) ∧
    ∃ binding before u, keep binding before u = .ok pin t ∧
      ∃ x y roots, captureWithVerifyOptions reg.nix reg.client ⟨reg.destination, tag, reg.storeDir⟩
        roots (some binding.table) opts x = .ok before y := by
  apply Triple.of_ok ok; unfold prepareLockedWith
  vcgen <;> subst_vars <;> try contradiction
  all_goals first
    | have eq := Bool.eq_false_iff.mpr ‹¬ _ = true›
      rw [eq] at ‹released _ _ _ = _›; exact ⟨_, _, by assumption⟩
    | exact ⟨_, _, _, ‹keep _ _ _ = _›, _, _, _, by assumption⟩

private theorem withLock_ok {act : IO Retained} (ok : reg.withLock act s = .ok pin t) :
    ∃ u v, act u = .ok pin v := by
  apply Triple.of_ok ok; vcgen; subst_vars; exact ⟨_, _, by assumption⟩

/-- Even a late installer must observe the absence of the release marker
under the directory lock. Filesystem durability and lock exclusion are external. -/
public def Unreleased (reg : Registry) (key : String) : Prop :=
  ∃ a z, released reg key a = .ok false z

/-- A successful install or repair checked the tombstone and the local closure. -/
public theorem installed {key : String} {r : Receipt} (nonempty : opts.toList ≠ [])
    (ok : reg.ensureWithVerifyOptions key r opts none s = .ok pin t) :
    Unreleased reg key ∧ Captured reg r.scope.observation pin opts := by
  unfold Registry.ensureWithVerifyOptions prepareBindingWith at ok
  obtain ⟨_, _, _, ok⟩ := EIO.bind_ok ok
  split at ok; · contradiction
  dsimp only at ok
  split at ok
  · obtain ⟨_, _, body⟩ := withLock_ok ok
    obtain ⟨active, b, before, _, finish, first⟩ := prepared nonempty body
    exact ⟨active, pinned_finish nonempty finish first⟩
  · rw [EIO.bind_throw_eq] at ok; contradiction

end Retained

/-- A retained read and a complete interpretation at its final query give
one usable selection. Removing even a single required artifact or withdrawing
trust in it invalidates that answer, regardless of its historical receipt. -/
public theorem Captured.usable {reg tag pin opts} (captured : Captured reg tag pin opts)
    (view : JobPublication.DestinationObservation Artifact String)
    (faithful : ∀ u v t stdout live,
      Command reg.nix reg.client (#["store", "verify"] ++ opts ++ #["--stdin"])
        (some (String.intercalate "\n" (pin.original.toList.map Prod.fst) ++ "\n")) stdout u v →
      Query reg.nix reg.client ⟨reg.destination, tag, reg.storeDir⟩ pin.observation.roots live v t →
      Coherent live view.references view.resolve view.accepted) :
    let roots := {a | a ∈ pin.observation.roots}
    AddressedClosure.usable view.references view.resolve view.accepted roots ∧
    ∀ lost, AddressedClosure.usable view.references view.resolve (view.accepted \ lost) roots ↔
      Disjoint (Availability.referenceClosure (PublicationRefinement.recordedView pin.original).resolved.refersTo roots) lost := by
  obtain ⟨_, _, run⟩ := captured
  obtain ⟨_, _, _, eq, _, _, _, _, _, _, _, verified, query, same⟩ := pinned_capture run
  have coherent := PublicationRefinement.Joint.Coherent.of_sameObservation same (faithful _ _ _ _ _ verified query)
  rw [← eq] at coherent
  have usable := pin.usable coherent
  refine ⟨usable, fun lost => ?_⟩
  rw [JobPublication.usable_sdiff_iff, and_iff_right usable, ← (PublicationRefinement.retained_closure pin coherent).1]

/-- Abandonment is an evaluator outcome. The scheduled reader displays
that failure even with a successful child, online or via the fallback. -/
public theorem failed_evaluation {run : DurableReceipt} {observed pending observer message}
    {shown : Displayed run}
    (ok : finishAbandoned run ⟨.failed, message⟩ observed pending observer s = .ok shown t) :
    shown.val.evaluation.status = .failed ∧
    (shown.val.status = if shown.val.builds.any (fun b => b.status == .pending || b.status == .running)
      then .pending else .failed) := by
  unfold finishAbandoned finalizePendingBuilds at ok
  obtain ⟨_, _, _, ok⟩ := EIO.bind_ok ok
  obtain ⟨_, _, _, ok⟩ := EIO.bind_ok ok
  apply Triple.of_ok ok
  set_option experimental.vcgen true in vcgen <;> subst_vars <;> simp [displayRun, verdict]

/-- Successful classification with the configured durable worker hook is
strictly stronger than a successful build or upload alone. It still does not
say whether this proposal won the authority race. -/
public theorem published_proposal {nix target h echo reply bytes}
    (ok : Hydra.Agent.Grpc.Completion.publishedClassifier .named nix
      (fun _ bundle _ captured => discard <| DurablePublication.publish nix bundle.client captured target)
      h echo reply s = .ok (some (.succeeded bytes)) t) :
    ∃ bundle a, ∃ (r : NativeResult.Receipt h .named), ∃ origin, ∃ (remote : PublishedReceipt origin),
      reply = .ok bundle ∧ NativeResult.captureWithClosureIn .named nix h echo bundle s =
        .ok (some (r, origin)) a ∧ r.encode = bytes ∧ r.result.evidence = echo ∧
      r.closureSha256 = closureSha256 origin.table ∧
      DurablePublication.publish nix bundle.client origin target a = .ok remote t ∧
      target.policy.readSelector = .ok remote.destinationSelector := by
  apply Triple.of_ok ok; unfold Hydra.Agent.Grpc.Completion.publishedClassifier
  set_option experimental.vcgen true in vcgen <;> subst_vars <;> try contradiction
  rename_i bundle a r source remote z published eq captured
  obtain ⟨_, echoed, _, digest⟩ := Hydra.Agent.Grpc.Completion.capture_with_closure_in captured
  cases eq; exact ⟨bundle, a, r, source, remote, rfl, captured, rfl, echoed, digest, published, (publish_checked published).1⟩

/-- The historical winner may outlive its original worker, independently
of any later cache action. An unrelated grant, a second completion or a
retry cannot change the answer or rearm the launch. -/
public def Winner (cut : GrantRecovery.State UInt64 UInt64 String (Evidenced.Decision ByteArray))
    (h : Control.DispatchHandle) (r : NativeResult.Receipt h .named) : Prop :=
  cut.authority h.key = .terminal h.dispatch.assignment (.succeeded r.encode) ∧
  cut.latest h.key = some h.dispatch.operation ∧
  ∃ expected, cut.records (h.key, h.dispatch.operation) = some
    ⟨⟨h.dispatch.claimant, expected, h.dispatch.descriptor⟩, .granted h.dispatch.assignment⟩

/-- Any finite history extension preserves the winning receipt without rearming dispatch. -/
public theorem Winner.replay {cut later h r} (won : Winner cut h r)
    (steps : Relation.ReflTransGen GrantRecovery.State.Step cut later) :
    Winner later h r ∧ later.pendingDispatch h.key = none := by
  obtain ⟨terminal, latest, expected, stored⟩ := won
  obtain ⟨fixed, operation⟩ := GrantRecovery.State.terminal_and_latest terminal steps
  exact ⟨⟨fixed, operation.trans latest, expected, GrantRecovery.State.records_survive_steps steps stored⟩,
    by simp [GrantRecovery.State.pendingDispatch, fixed]⟩

/-- A stopped polling loop can return normally to the process. No grant,
completion, or receiver evidence is among the returned observations. -/
public theorem interrupted_poll {interval pass report msg}
    (stopped : Hydra.Cli.pollWithSignals interval (pass *> pure false) report msg s = .ok false t) :
    Hydra.Cli.pollUnitWithSignals interval pass report msg s = .ok () t := by
  unfold Hydra.Cli.pollUnitWithSignals
  exact EIO.discard_ok_iff.mpr ⟨_, stopped⟩

local notation "Result" => (Σ h, NativeResult.Receipt h NativeResult.DescriptorMode.named)
local notation "Ledger" => GrantRecovery.State UInt64 UInt64 String (Evidenced.Decision ByteArray)
local notation "View" => JobPublication.DestinationObservation Artifact String

/-- Open: a real pooled setup/attachment receipt, copied without altering
its nested queue, must survive the actual issuer schema and policy checks.
The caller supplies a valid receiver overlay and the original setup pins. -/
public def PooledProfile {Issue : Type} (setup : Setup.Config Issue) (fleet : Setup.FleetHandle)
    (e d : DurableQueue.PostgresAdmission.Identity.Config) (election barrier : Bool)
    (budget : GroupEvaluationBudget.Policy) (profile : Json) (p : PublishedRecovery)
    (token pub cache : String) : Prop :=
  let saved := Setup.setupResult (fun _ : Unit => Json.null) setup true fleet e d true election none barrier
  setup.evaluationGroupBudget = some budget ∧ p.managedWarmQueue.evaluationGroupBudget = some budget ∧
  (∃ queue copy, saved.getObjVal? "managedWarmQueue" = .ok queue ∧
    profile.getObjVal? "managedWarmQueue" = .ok copy ∧ (copy == queue)) ∧
  recoverPublishedSchema.decode profile refusalStyle.unsupportedKey = .ok (true, p) ∧
  p.project = setup.project ∧ p.jobset = setup.jobset ∧ p.trustedPublicKey = some pub ∧
  validPublicationPolicy token p.project p.jobset p.receiver p.directory p.managedWarmQueue = true ∧
  Hydra.Config.decodeObj profile (checkGroupQueue · p.managedWarmQueue) = .ok () ∧
  (CachePolicy.fromJsonFields profile >>= CachePolicy.readSelector) = .ok cache

/-- Open: the grouped read must be observationally read-only, even on IO
failure. `effects` is the independently audited sequence of this caller's
writes to any protected database or new work (including Starts); `dump`
is the complete vector of database contents in the isolated comparison. -/
public def ReadOnly (psql : System.FilePath) (p : PublishedRecovery) (profile : Json) (token : String)
    (effects : World → World → List ByteArray) (dump : World → Array ByteArray) (s : World) : Prop :=
  let c := p.managedWarmQueue
  let env : HistoryEnv := ⟨psql, c, p.project, p.jobset⟩
  let scope := (toJson (p.project, p.jobset)).compress
  match readPublishedFor render decodeNamed true env c profile scope token s with
  | .ok _ t | .error _ t => effects s t = [] ∧ dump s = dump t

/-- Open: exercise both cold cuts on the unchanged policy *and* the
missing/changed-policy and wrong-authority controls. The first lookup
precedes registration; the second follows acceptance but precedes admission.
An unreachable database is not an absent row. -/
public def ColdRefusals {Issue : Type} (setup : Setup.Config Issue) (fleet : Setup.FleetHandle)
    (e d : DurableQueue.PostgresAdmission.Identity.Config) (election barrier : Bool)
    (budget : GroupEvaluationBudget.Policy) (psql : System.FilePath) (p : PublishedRecovery) (profile : Json)
    (token pub cache : String) (before registered completed : World) (service : DurableService)
    (run : DurableReceipt) (force : Bool) (changed omitted foreignProfile : Json)
    (effects : World → World → List ByteArray) (dump : World → Array ByteArray) : Prop :=
  let c := p.managedWarmQueue
  let scope := (toJson (p.project, p.jobset)).compress
  let lookup := fun q j => readPublishedFor render decodeNamed true ⟨psql, q, p.project, p.jobset⟩ q j scope token
  PooledProfile setup fleet e d election barrier budget profile p token pub cache ∧
  (∃ a, service.lookup (p.project, p.jobset) token before = .ok none a) ∧
  (∃ b, service.register (p.project, p.jobset) token force b = .ok (.accepted run false) registered) ∧
  (∃ z, service.lookup (p.project, p.jobset) token registered = .ok (some run) z) ∧
  (∃ t, lookup c profile before = .error (IO.userError "missing scheduled trigger") t) ∧
  (∃ t, lookup c profile registered = .error (IO.userError "missing grouped realization") t) ∧
  ReadOnly psql p profile token effects dump before ∧ ReadOnly psql p profile token effects dump registered ∧
  (∃ answer t, lookup c profile completed = .ok answer t) ∧
  ReadOnly psql p profile token effects dump completed ∧
  ∃ queue fields evaluator other foreign,
    profile.getObjVal? "managedWarmQueue" = .ok queue ∧ queue.getObj? = .ok fields ∧
    queue.getObjVal? "evaluator" = .ok evaluator ∧
    (changed == profile.setObjVal! "managedWarmQueue"
      (queue.setObjVal! "evaluationGroupBudget" (toJson (other : GroupEvaluationBudget.Policy)))) ∧
    (omitted == profile.setObjVal! "managedWarmQueue" (.obj (fields.erase "evaluationGroupBudget"))) ∧
    (foreignProfile == profile.setObjVal! "managedWarmQueue"
      (queue.setObjVal! "evaluator" (evaluator.setObjVal! "ledgerHistory" (.str foreign)))) ∧
    foreign ≠ c.evaluator.ledgerHistory ∧ foreign.length = 32 ∧ (Sql.decodeBlob foreign).isSome ∧
    other = {budget with pool := other.pool} ∧ budget.equiv other = false ∧
    (∃ verified, GroupEvaluationBudget.Postgres.validatePolicy other completed = .ok verified completed) ∧
    (∀ j ∈ [changed, omitted, foreignProfile], ∃ q err t,
      recoverPublishedSchema.decode j refusalStyle.unsupportedKey = .ok (true, q) ∧
      validPublicationPolicy token q.project q.jobset q.receiver q.directory q.managedWarmQueue ∧
      Hydra.Config.decodeObj j (checkGroupQueue · q.managedWarmQueue) = .ok () ∧
      lookup q.managedWarmQueue j completed = .error (IO.userError err) t ∧
      effects completed t = [] ∧ dump completed = dump t ∧
      (j = changed ∨ j = omitted →
        ∃ id eval dest u, (openHistoriesM render).run ⟨psql, q.managedWarmQueue, q.project, q.jobset⟩ completed =
          .ok (id, eval, dest) u ∧
        GroupEvaluationBudget.Postgres.verifySetupLane (ro dest.ledger) c.wireHistory c.scope
          q.managedWarmQueue.evaluationGroupBudget p.project p.jobset eval.config.pin.identity
          eval.config.origin.evaluation eval.config.allocation u = .error (IO.userError err) t) ∧
      (j = omitted → q = {p with managedWarmQueue.evaluationGroupBudget := none} ∧
        err = "managed fleet has a shared evaluation group budget; evaluationGroupBudget is required") ∧
      (j = changed → q = {p with managedWarmQueue.evaluationGroupBudget := some other} ∧
        err = "group evaluation budget pool binding or policy mismatch") ∧
      (j = foreignProfile →
        let probe := fun history => ResourceReservedPostgres.HeldPage.query (c.evaluator.ledger.connection psql).transaction
          ⟨history, c.evaluator.pool, c.evaluator.resourceLimits.qsort (fun a b => a.name < b.name), 0, 0, .ordinary⟩ none 1
        q = {p with managedWarmQueue.evaluator.ledgerHistory := foreign} ∧ err = "missing held page" ∧
        (∃ page v, probe c.evaluator.ledgerHistory completed = .ok page v ∧ page.history = c.evaluator.ledgerHistory) ∧
        q.managedWarmQueue.evaluator.open psql #[scope] .ordinary false completed = .error (IO.userError err) t ∧
        probe foreign completed = .error (IO.userError err) t))

/-- One actual invocation of the grouped SQL reader. In addition to the
trigger's raw bytes, retain the complete, attributed report and require the
same result guard used by the grouped gateway, not just its output path. -/
public def HistoricalResult (psql : System.FilePath) (profile : Json) (p : PublishedRecovery)
    (run : DurableReceipt) (raw : Raw) (producer : Successor.Observation.Producer)
    (item : SelectedIntent) (answer : Result) (s t : World) : Prop :=
  let c := p.managedWarmQueue
  let env : HistoryEnv := ⟨psql, c, p.project, p.jobset⟩
  let scope := (toJson (p.project, p.jobset)).compress
  let h := answer.fst
  let r := answer.snd.result
  readPublishedFor render decodeNamed true env c profile scope run.triggerId s =
    .ok (h.key.request, h.key.generation, h.dispatch.assignment, answer) t ∧
  GroupedRead env profile scope run.triggerId raw producer item h.key answer s t ∧
  Decodes (p.project, p.jobset) run.triggerId raw run ∧ raw.request = run.request ∧
  item.origin.attempt = run.attempt ∧
  (producer.assignment = 0 → producer.attempt = run.attempt ∧ producer.source = run.binding.producer.reportSource) ∧
  (∃ outputs, HydraWebGateway.ManagedWarm.citation run producer item = .ok (r.derivationPath, outputs) ∧
    NamedResult.agrees ⟨h.key, h.dispatch.assignment, ⟨item.origin.name, item.origin.selection⟩,
      r.derivationPath, outputs⟩ h r.evidence = true)

/-- Open: re-open the original accepted occurrence after a lost response,
not merely another trigger with the same numeric invocation. The gateway
must serve the successful child on this run, including after an audited
abandonment. A live publication is not required for a historical GET. -/
public def ChildHistory (gateway : Hydra.Jobset.Service) (run : DurableReceipt) (epoch : String)
    (item : SelectedIntent) (answer : Result) (evaluation : Hydra.Jobset.Status) (s : World) : Prop :=
  let id := run.attempt.invocation.toNat
  let r := answer.snd.result
  handle run = ⟨some epoch, id⟩ ∧
  run.binding.selections = #[⟨item.origin.name, item.origin.selection⟩] ∧
  ∃ detail t, gateway.run run.scope.1 run.scope.2 epoch id s = .ok (some detail) t ∧
    detail.corresponds run.scope.1 run.scope.2 epoch id ∧ detail.parent = restartParent run ∧
    detail.run.source = run.binding.source ∧ detail.selections = run.binding.selections ∧
    detail.run.evaluation.status = evaluation ∧
    (evaluation ≠ .succeeded → detail.run.status ≠ .succeeded) ∧
    (evaluation = .failed → detail.run.status =
      (verdict detail.selections detail.run.evaluation detail.run.builds .accounted).1 ∧ detail.run.status = .failed) ∧
    ∃ build, detail.run.builds = #[build] ∧ build.selection = ⟨item.origin.name, item.origin.selection⟩ ∧
      build.status = .succeeded ∧ build.derivationPath = r.derivationPath ∧ build.outputPath = some r.path

/-- A receiving observation is usable *now*, with the worker's exact
closure. `view` interprets the verified local capture and the active GC
roots at this cut, not the union of different queries or an earlier lease. -/
public def Received (p : PublishedRecovery) (key : String) (answer : Result) (origin : Receipt)
    (reg : Retention.Registry) (pin : Retention.Retained) (view : View) (roots : Set Artifact) : Prop :=
  let r := answer.snd
  let observed := pin.observation
  pin.handle.key = key ∧ pin.handle.destination = p.receiver ∧ pin.handle.directory = p.directory ∧
  observed.scope.destination = p.receiver ∧ observed.selector = reg.client.store ∧
  observed.scope.storeDir = reg.storeDir ∧ observed.roots = #[r.result.artifact] ∧
  closureSha256 observed.table = r.closureSha256 ∧ sameObservation origin.table observed.table = true ∧
  Coherent observed.table view.references view.resolve view.accepted ∧
  r.result.artifact ∈ roots

/-- The receiver sees the same reachable artifacts as the worker. No
claim about future trust or registration follows without protection. -/
public theorem Received.transfer {p key answer origin reg pin view roots}
    (live : Received p key answer origin reg pin view roots) :
    let selected := {answer.snd.result.artifact}
    AddressedClosure.usable view.references view.resolve view.accepted selected ∧
    Availability.referenceClosure view.resolved.refersTo selected =
      Availability.referenceClosure (PublicationRefinement.recordedView origin.table).resolved.refersTo selected := by
  obtain ⟨_, _, _, _, _, _, chosen, _, same, coherent, _⟩ := live
  have usable := pin.usable coherent
  have closure := (PublicationRefinement.retained_closure pin coherent).1
  have eq := PublicationRefinement.Joint.recordedView_eq ((sameObservation_iff pin.original origin.table).mpr
    fun path => by rw [pin.metadata_eq]; exact ((sameObservation_iff ..).mp same path).symm)
  rw [eq, chosen] at closure
  rw [chosen] at usable
  simpa using And.intro usable closure

open PublicationRefinement

/-- Open: every deployment cut from successful installation through replay,
not a sample. The operator supplies strict temporal order and the actual
views, including every provider completion, GC and change of trust policy. -/
public def Continuous (pin : Retention.Retained) (first retry last : World) (later : World → World → Prop)
    (view : World → View) (roots : World → Set Artifact) : Prop :=
  let r := pin.observation
  ∃ cuts : Nat → World, ∃ n k, 0 < k ∧ k < n ∧ cuts 0 = first ∧ cuts k = retry ∧ cuts n = last ∧
    (∀ i j, i ≤ n → j ≤ n → (later (cuts i) (cuts j) ↔ i < j)) ∧
    (∀ z, later first z → later z last → ∃ i < n, cuts i = z) ∧
    (∀ i < n, Joint.Protected {a | a ∈ r.roots} (roots (cuts i)) (view (cuts i)) (view (cuts (i+1)))) ∧
    (Joint.promise r n).kept (fun _ i => (view (cuts i)).resolved)

/-- Reuse the interval law: even uninterrupted root protection still needs
continuous acceptance of every reachable artifact. -/
public theorem Received.kept_iff {p key answer origin reg pin} (cuts : Nat → World) (n : Nat)
    (view : World → View) (roots : World → Set Artifact)
    (first : Received p key answer origin reg pin (view (cuts 0)) (roots (cuts 0)))
    (protect : ∀ i < n, Joint.Protected {a | a ∈ pin.observation.roots}
      (roots (cuts i)) (view (cuts i)) (view (cuts (i+1)))) :
    (Joint.promise pin.observation n).kept (fun _ i => (view (cuts i)).resolved) ↔
      ∀ i < n, ∀ a ∈ Joint.required pin.observation, a ∈ (view (cuts i)).accepted →
        a ∈ (view (cuts (i+1))).accepted := by
  obtain ⟨_, _, _, _, _, _, _, _, _, coherent, _⟩ := first
  exact (Joint.kept_iff (receipt := pin.observation) (fun _ i => view (cuts i)) n
    (fun i => roots (cuts i)) coherent protect).2

/-- Open: retirement is checked separately. Even a positive cache read
is not authority to release a worker. Require the original retired claim,
the same winning bytes, a released worker slot, and a distinct terminal
evaluator decision and release (including cancellation after abandonment). -/
public def Settled (link : ManagedWarm.GroupLink) (run : DurableReceipt)
    (producer : Successor.Observation.Producer) (item : SelectedIntent) (answer : Result)
    (rule : NamedEvaluationMaterialization.Rule) (budget : GroupEvaluationBudget.Policy)
    (outcome : Outcome) (s : World) : Prop :=
  let d := link.destination
  let e := link.evaluator
  let parent : Key := ⟨run.attempt.invocation, run.attempt.number⟩
  ∃ call view g retired u v,
    call.key = parent ∧ g.row.call.key = parent ∧ item.origin.attempt = run.attempt ∧
    ResourceReservedPostgres.Decision.read e.readTx e.config.pin e.config.pool e.config.limits call .ordinary s =
      .ok view u ∧ view.winner = some g ∧ g.row.call.operation = producer.operation ∧
    g.row.assignment = producer.assignment ∧ view.entry = .terminal producer.assignment outcome ∧ g.held = false ∧
    NamedDelivery.Postgres.Managed.readRetiredPlacement d.writer d.config link.route.history link.route.scope
      rule item answer.fst.key (some (link.rule.placements.map (·.claimant))) u = .ok (some retired) v ∧
    answer = ⟨_, retired.result.evidence⟩ ∧ retired.result.grant.held = false ∧
    ∃ snapshot : GroupEvaluationBudget.Snapshot, ∃ json w,
      GroupEvaluationBudget.Postgres.inspect d.writer #[] v = .ok json w ∧ fromJson? json = .ok snapshot ∧
      snapshot.pool = budget.pool ∧ snapshot.resourceLimits = budget.canonicalLimits ∧
      snapshot.maxPerLane = budget.maxPerLane ∧
      (∃ lane ∈ snapshot.enrolledLanes, lane.ledgerHistory = e.config.pin.identity ∧
        (lane.project, lane.jobset) = run.scope) ∧
      ∀ grant ∈ snapshot.heldGrants, grant.id.ledgerHistory = e.config.pin.identity →
        (grant.id.request, grant.id.generation) ≠ (parent.request, parent.generation)

/-- Open: cut after a preparation but before active GC protection, and
recover from the pinned cache using the original handle. `Received` is
required even if the worker and original issuer no longer exist. -/
public def ResumePending (reg : Retention.Registry) (p : PublishedRecovery) (answer : Result)
    (origin : Receipt) (prior : Retention.Handle) (cache : Nix.Client) (pub : String)
    (s : World) (view : World → View) (roots : World → Set Artifact) : Prop :=
  let r := answer.snd
  let h := answer.fst
  prior.key = s!"published-{p.managedWarmQueue.wireHistory}-{h.key.request}-{h.key.generation}-{h.dispatch.assignment}" ∧
  p.trustedPublicKey = some pub ∧
  ∃ opts a b c received d pin t,
    verifyTrustOptions (some pub) s = .ok opts a ∧
    reg.lookupReference prior.key a = .ok (some prior.reference) b ∧
    reg.observeReferenceWithVerifyOptions prior.reference "published-recover" opts b = .ok .pending c ∧
    DurablePublication.recover reg.nix cache reg.client ⟨p.receiver, prior.key, reg.storeDir⟩
      r.result.artifact (some r.closureSha256) (some pub) false c = .ok received d ∧
    reg.ensureWithVerifyOptions prior.key received opts none d = .ok pin t ∧ pin.handle = prior ∧
    Received p prior.key answer origin reg pin (view t) (roots t)

/-- Open: the registry must refuse a delayed install even if provider
bytes arrived after the successful release. No implication of deletion:
other active holds may keep the identical object. `active` tracks *this*
operation's physical protection, `late` the cut after outstanding writes. -/
public def Released (reg : Retention.Registry) (release : Retention.ReleaseAuthority)
    (pin : Retention.Retained) (opts : Array String) (start late : World)
    (active : World → Set Retention.Handle) (later : World → World → Prop) : Prop :=
  let h := pin.handle
  release.Provisioned reg reg.client reg.storeDir reg.destination ∧
  (∃ t, release.release h start = .ok true t ∧ later t late ∧
    ∀ z, z = t ∨ later t z → ∀ other ∈ active z,
      (other.directory, other.destination, other.key) ≠ (h.directory, h.destination, h.key)) ∧
  ∃ a b c,
    reg.lookupReference h.key late = .ok (some h.reference) a ∧
    reg.observeReferenceWithVerifyOptions h.reference "published-recover" opts a = .ok .released b ∧
    reg.ensureWithVerifyOptions h.key pin.observation opts none b =
      .error (IO.userError "retention key has been released") c ∧ h ∉ active c

/-- Open: require a successful metadata response, a specific failed guard,
its exact diagnostic and no new binding or work. The final case is for
Nix versions reporting the untrusted-path exit bit and path diagnostic;
not an arbitrary process or signature-verification IO error. -/
public def RefusedDownload (reg : Retention.Registry) (cache : Nix.Client) (key pub : String)
    (answer : Result) (s : World) (effects : World → World → List ByteArray) : Prop :=
  let r := answer.snd
  let root := r.result.artifact
  let dest : PublicationEvidence.Scope := ⟨reg.destination, key, reg.storeDir⟩
  ∃ a b c err raw table z, reg.lookupReference key s = .ok none a ∧
    RemoteRows reg.nix cache dest root raw table a z ∧ validPublicKey pub ∧
    DurablePublication.recover reg.nix cache reg.client dest root (some r.closureSha256) (some pub) false a =
      .error err b ∧ reg.lookupReference key b = .ok none c ∧ effects s c = [] ∧
    ((checkClosure table #[root] = false ∧ z = b ∧
      err = IO.userError "remote binary cache closure does not match the recorded root artifact") ∨
     (checkClosure table #[root] = true ∧ r.closureSha256 ≠ closureSha256 table ∧ z = b ∧
      err = IO.userError "remote binary cache closure digest differs from the recorded worker receipt") ∨
     (checkClosure table #[root] = true ∧ r.closureSha256 = closureSha256 table ∧
      verifyRemoteSignatures reg.nix cache.store raw table (some pub) z = .error err b ∧
      ((∃ name material path : String, pub.splitOn ":" = [name, material] ∧
        let reason := s!"remote binary cache path {path} lacks signature from {name}"
        checkSignerPresent raw pub = .error reason ∧ err = IO.userError reason ∧ z = b) ∨
       (checkSignerPresent raw pub = .ok () ∧ ∃ opts path, ∃ stderr : String,
         verifyTrustOptions (some pub) z = .ok opts z ∧ path ∈ table.toList.map Prod.fst ∧
         stderr.contains (path : String) ∧ (stderr.contains "untrusted" || stderr.contains "not trusted") ∧
         err = IO.userError s!"nix command failed (exit 2)\n{stderr}" ∧
         runNix reg.nix (#["--store", cache.store] ++ freshCacheArgs ++
           #["store", "verify", "--no-contents"] ++ (opts ++ #["--sigs-needed", "1"]) ++ #["--stdin"])
           (some (String.intercalate "\n" (table.toList.map Prod.fst) ++ "\n")) none z = .error err b))))

open Successor.Settlement

/-- Open: evidence-gated disposal with the original journal unavailable.
The deployment authenticates `evidence` for this exact abandoned producer;
its serialization (not just the evidence mode) must survive each retry. -/
public def Disposal (link : ManagedWarm.GroupLink) (p : PublishedRecovery) (budget : GroupEvaluationBudget.Policy)
    (service : Sql.Postgres.Service) (id : Evaluator.JournalAuthority.Id) (run : DurableReceipt)
    (producer : Successor.Observation.Producer) (item : SelectedIntent) (child : Key)
    (decode : Evaluator.ExecutionDecoder) (quiet : RemoteEvaluationWork.Seal → IO Bool)
    (evidence conflict : TerminationEvidence) (start finish : World) : Prop :=
  let key : Key := ⟨run.attempt.invocation, run.attempt.number⟩
  let mode := "external-termination"
  let saved := (producer.operation, mode, evidence.render.toUTF8, false, "cancelled")
  let dispose := fun proof => disposeAbandonedPredecessor link (toJson run.scope).compress
    p.managedWarmQueue.evaluationPlacement (none : Option (RemoteEvaluationWork.Protected Unit id))
    decode quiet run.triggerId.toUTF8 (.termination proof) (some budget) (some service)
  let recorded := fun w v => ∃ u, readExistingAbandoned link key w = .ok (some saved) u ∧
    ManagedWarm.inventory link run.attempt u = .ok #[(item, child)] v
  id.val = producer.authority ∧ conflict.render.toUTF8 ≠ evidence.render.toUTF8 ∧
  TerminationEvidence.parse evidence.render = .ok evidence ∧ TerminationEvidence.parse conflict.render = .ok conflict ∧
  ∃ init absent a b c d e f,
    installAbandoned link start = .ok () init ∧ readExistingAbandoned link key init = .ok none absent ∧
    ManagedWarm.inventory link run.attempt absent = .ok #[(item, child)] a ∧
    dispose evidence a = .ok ⟨key, producer.operation, mode, true⟩ b ∧ recorded b c ∧
    dispose evidence c = .ok ⟨key, producer.operation, mode, false⟩ d ∧ recorded d e ∧
    dispose conflict e = .error (IO.userError "conflicting retirement or disposal evidence") f ∧ recorded f finish

/-- The actual evidence check used by the disposal replay branch. -/
public def EvidenceConflict (one other : TerminationEvidence) (s : World) : Prop :=
  checkEvidenceMatches "external-termination" one.render.toUTF8 (.termination other)
    "conflicting retirement or disposal evidence" s =
    .error (IO.userError "conflicting retirement or disposal evidence") s

/-- The first recorded external termination cannot be replayed with a
different proof for the same key, even with unchanged evidence mode. -/
public theorem conflicting_disposal {one other : TerminationEvidence}
    (changed : other.render.toUTF8 ≠ one.render.toUTF8) (s : World) :
    EvidenceConflict one other s := by
  unfold EvidenceConflict
  simp only [checkEvidenceMatches, Bool.and_eq_true, beq_iff_eq, Ne.symm changed, and_false, ↓reduceIte]
  exact EIO.throw_eq _ _

/-- Open: the historical GET, the original grouped queue and the actual
scheduled read all report the same run. The first journal page must fail
at transport or return checked data from that very authority, respectively;
malformed replies, missing rows and local configuration errors do not count. -/
public def AbandonedRead (gateway : Hydra.Jobset.Service) (durable : DurableService)
    (link : ManagedWarm.GroupLink) (p : PublishedRecovery) (route : RemoteEvaluator) (limit : Nat)
    (id : Evaluator.JournalAuthority.Id) (run : DurableReceipt) (epoch : String)
    (producer : Successor.Observation.Producer) (item : SelectedIntent) (answer : Result)
    (online : Bool) (s t : World) : Prop :=
  let n := run.attempt.invocation.toNat
  let grant : NamedQueue.EvaluationGrant := ⟨producer.authority, producer.operation, 0⟩
  let page := Evaluator.Grpc.readPageAtAuthority route.endpoint id run.attempt 0 1 limit
  route.authority = id.val ∧ ChildHistory gateway run epoch item answer .failed s ∧
  ∃ a b c queue obs accounts recovery rows result outputs, ∃ shown : Displayed run,
    durable.inventoryPage run.scope (n-1).toUInt64 1 s = .ok #[run] a ∧
    HydraWebGateway.ManagedWarm.groupedQueue link durable.registry.lookup p.managedWarmQueue.evaluationPlacement
      id none none run a = .ok (queue, obs) b ∧
    RemoteEvaluator.inspectAttempt #[route] queue.evaluation queue.evaluationAttempt run limit queue.evaluationSource b =
      .ok (some (grant, rows, result)) c ∧
    HydraWebGateway.ManagedWarm.citation run producer item = .ok (answer.snd.result.derivationPath, outputs) ∧
    rows = #[({item with evidence := WorkEvidence.encode answer.snd.result.derivationPath outputs}, answer.fst.key)] ∧
    (∃ x y u session,
      queue.evaluation run b = .ok (some (grant, rows)) x ∧ queue.evaluationAttempt run x = .ok none y ∧
      (∃ v, queue.evaluationSource run y = .ok none v ∧
        (DurableEvaluator.Resolver.combine #[IetsDurableEvaluator.observer route.authority route.endpoint grant.authority
          (fun job _ => WorkEvidence.encode job.drvPath job.outputs) limit]).openAt run none v = .ok session u) ∧
      if online then ∃ checked data state,
        page u = .ok (.ok checked) c ∧ checked.value = .page data ∧ data.attempt = run.attempt ∧
        data.source = run.binding.producer.reportSource ∧ data.start = 0 ∧
        session.observe u = .ok (.ok state) c ∧ result = .ok (session, .ok state) ∧ state ≠ .registered
      else ∃ err, page u = .ok (.error (.transport err)) c ∧ session.observe u = .error err c ∧
        result = .error err) ∧
    readScheduledRunAttempt #[route] limit queue obs accounts recovery none run b = .ok shown t ∧
    shown.val.evaluation.message = some "Abandoned evaluation disposed (external-termination)" ∧
    gateway.run run.scope.1 run.scope.2 epoch n s =
      .ok (some ⟨run.scope.1, run.scope.2, epoch, run.binding.selections, shown.val, restartParent run⟩) t

/-- Common post-disposal obligation for both orders. `settlement` follows
child completion, not necessarily the evaluator's earlier release. -/
public def DisposedHistory (psql : System.FilePath) (profile : Json) (p : PublishedRecovery)
    (link : ManagedWarm.GroupLink) (rule : NamedEvaluationMaterialization.Rule)
    (budget : GroupEvaluationBudget.Policy) (run : DurableReceipt) (epoch : String) (raw : Raw)
    (producer : Successor.Observation.Producer)
    (item : SelectedIntent) (answer : Result) (gateway : Hydra.Jobset.Service) (durable : DurableService)
    (id : Evaluator.JournalAuthority.Id) (route : RemoteEvaluator) (limit : Nat)
    (settlement unavailable returned : World) (later : World → World → Prop) : Prop :=
  producer.assignment = 0 ∧ producer.attempt = run.attempt ∧
  run.scope = (p.project, p.jobset) ∧ run.binding.producer.authority = some id.val ∧
  p.managedWarmQueue.rule.authority = id.val ∧ link.rule = p.managedWarmQueue.rule ∧
  p.managedWarmQueue.evaluationGroupBudget = some budget ∧
  p.managedWarmQueue.wireHistory = link.route.history ∧ p.managedWarmQueue.scope = link.route.scope ∧
  p.managedWarmQueue.evaluator.ledgerHistory = link.evaluator.config.pin.identity ∧
  p.managedWarmQueue.destination.ledgerHistory = link.destination.config.pin.identity ∧
  producer.source = run.binding.producer.reportSource ∧
  recoverPublishedSchema.decode profile refusalStyle.unsupportedKey = .ok (true, p) ∧
  ∃ history t u,
    Settled link run producer item answer rule budget .cancelled settlement ∧
    HistoricalResult psql profile p run raw producer item answer settlement history ∧ later history unavailable ∧
    AbandonedRead gateway durable link p route limit id run epoch producer item answer false unavailable t ∧
    later t returned ∧ AbandonedRead gateway durable link p route limit id run epoch producer item answer true returned u

/-- Open control: the child has already succeeded when disposal starts. -/
public def AbandonedChild (psql : System.FilePath) (profile : Json) (p : PublishedRecovery)
    (link : ManagedWarm.GroupLink) (rule : NamedEvaluationMaterialization.Rule)
    (budget : GroupEvaluationBudget.Policy) (run : DurableReceipt) (epoch : String) (raw : Raw)
    (producer : Successor.Observation.Producer)
    (item : SelectedIntent) (answer : Result) (gateway : Hydra.Jobset.Service) (durable : DurableService)
    (service : Sql.Postgres.Service) (id : Evaluator.JournalAuthority.Id) (route : RemoteEvaluator) (limit : Nat)
    (decode : Evaluator.ExecutionDecoder) (quiet : RemoteEvaluationWork.Seal → IO Bool)
    (evidence conflict : TerminationEvidence) (before unavailable returned : World)
    (later : World → World → Prop) : Prop :=
  ∃ start settlement,
    HistoricalResult psql profile p run raw producer item answer before start ∧
    Disposal link p budget service id run producer item answer.fst.key decode quiet evidence conflict start settlement ∧
    DisposedHistory psql profile p link rule budget run epoch raw producer item answer gateway durable
      id route limit settlement unavailable returned later

/-- Neither a failed nor a merely pending child can provide a successful
receipt. This includes failures after a terminal evaluator success. -/
public theorem unsuccessful_child {read history scope rule item key fleet}
    {c : DurableQueue.PostgresAdmission.Identity.Config}
    {o : Observation rule c.limits item key}
    (seen : observe read c history scope rule item key fleet s = .ok o t)
    (negative : ∀ a, o.entry ≠ .terminal a .succeeded) :
    readPlacementResult decodeNamed read c history scope rule item key fleet s = .ok ⟨o, none⟩ t := by
  unfold readPlacementResult; rw [EIO.bind_of_ok _ seen]
  cases ha : o.winner.attach with
  | none => exact EIO.pure_eq _ _
  | some pick =>
    obtain ⟨⟨i, g⟩, chosen⟩ := pick
    dsimp only; rw [dite_eq_right (negative _)]; exact EIO.pure_eq _ _

/-- A fresh registration can be read before its first grant. In contrast
to a missing registry row, this is a successful, empty inspection. -/
public theorem not_yet_granted {link checked scope token placement id eff trigger call expected view a b}
    (verified : verifiedGroup link s = .ok checked a)
    (registered : Reconcile.triggerAt checked.evaluator scope token placement a = .ok trigger b)
    (planned : Scheduled.proposalAt checked trigger id placement.claimant b = .ok (call, expected) u)
    (decision : let e := checked.evaluator
      ResourceReservedPostgres.Decision.read e.readTx e.config.pin e.config.pool e.config.limits call .ordinary u =
        .ok view t)
    (fresh : view.winner = none) :
    Successor.Observation.inspectAnyGroup link eff scope token placement id (some render) s = .ok none t := by
  unfold Successor.Observation.inspectAnyGroup
  apply EIO.bind_ok_iff.mpr
  refine ⟨_, _, OptionT.lift_some_iff.mpr verified, ?_⟩
  apply EIO.bind_ok_iff.mpr
  refine ⟨_, _, OptionT.lift_some_iff.mpr registered, ?_⟩
  apply EIO.bind_ok_iff.mpr
  refine ⟨_, _, OptionT.lift_some_iff.mpr planned, ?_⟩
  apply EIO.bind_ok_iff.mpr
  refine ⟨_, _, OptionT.lift_some_iff.mpr decision, ?_⟩
  apply EIO.bind_ok_iff.mpr
  exact ⟨none, t, by rw [fresh]; exact EIO.pure_eq _ _, EIO.pure_eq _ _⟩

/-- A plausible physical successor report cannot be substituted for the
original evaluator. Successful grouped history requires a distinct,
retained original authority, even before reading the receiving store. -/
public theorem HistoricalResult.successor {psql profile p run raw producer item answer}
    (read : HistoricalResult psql profile p run raw producer item answer s t)
    (replacement : producer.assignment ≠ 0) :
    run.binding.producer.authority.isSome ∧ run.binding.producer.authority ≠ some producer.authority := by
  obtain ⟨_, _, _, _, _, _, _, cited, _⟩ := read
  unfold HydraWebGateway.ManagedWarm.citation at cited
  simp only [beq_iff_eq, replacement, ↓reduceIte] at cited
  split at cited
  · obtain ⟨valid, diff⟩ := Bool.and_eq_true_iff.mp ‹(_ && _) = true›
    exact ⟨valid, fun eq => by rw [eq] at diff; simp at diff⟩
  · contradiction

/-- A single intermediate loss of trust invalidates replay coverage, even
if both endpoint captures are coherent and the dependencies are restored. -/
public theorem Continuous.accepted {pin first retry last later view roots}
    (interval : Continuous pin first retry last later view roots)
    {z : World} (between : later first z) (before : later z last) :
    Joint.required pin.observation ⊆ (view z).accepted := by
  obtain ⟨cuts, n, k, _, _, _, _, _, _, cover, _, kept⟩ := interval
  obtain ⟨i, hi, rfl⟩ := cover z between before
  unfold Joint.promise at kept
  rw [RetentionRelease.kept_iff_exact] at kept
  exact (kept i (Nat.le_of_lt hi)).2

end Hydra.Controller.ManagedPublication
