module

public import HydraDeliveryNix.NamedRetention
public import HydraNixExecution.NixExecutionBoundary.OutputRoot
public import HydraNixExecution.NativeResult
public import HydraWorkerLaws.WorkerDispatch.Observation
public import HydraDeliveryNix.ManagedPublication
public import HydraStoreLaws.Execution.RetentionRelease
public import HydraSystemLaws.Store.PublicationRefinement
public import HydraSystemLaws.Store.PublicationRefinement.Joint
public import HydraFoundationProof.WP
import all HydraDeliveryNix.NamedRetention
import all HydraCompletionApi.ManagedRetention
import all HydraDeliveryNix.ManagedPublication
import all HydraDelivery.RetainedPublication
import all HydraSystemLaws.Store.PublicationRefinement
import Std.Data.String.ToNat

namespace Hydra.Controller.NamedRetention

open Hydra.Completion Hydra.Agent Hydra.Controller.NamedRealizationConsumer
open Hydra.Store Hydra.Agent.ExecutionAuthority NixExecutionBoundary
open Hydra.WP

variable {id : Identity} {ledger : Ledger id}
  {boundary : ManagedExecution UInt64 UInt64 String Realization.Bundle}
  {registry : Retention.Registry} {call : Hydra.GrantProposal.Call UInt64 UInt64 String}
  {reference : Option ByteArray} {directory : System.FilePath}
  {retained : Retention.Retained} {s t : World}

private theorem guarded {check : IO Unit} {key : String} {act : IO Unit} {before after : World}
    (ok : registry.withRetained key retained (do check; act) before = .ok () after) :
    retained.handle.key = key ∧ Retention.GuardedBy registry key retained
      (fun a b => ∃ c, check a = .ok () c ∧ act c = .ok () b) before after :=
  have ⟨hk, hg⟩ := Retention.Registry.withRetained_guarded ok
  ⟨hk, hg.map fun _ _ h => by apply Triple.of_ok h; set_option experimental.vcgen true in vcgen; subst_vars; exact ⟨_, ‹_›, ‹_›⟩⟩

/-- The two successful routes after capture and the ledger recheck. Record the
world after testing the provisional root even when that check finds it absent. -/
public abbrev Handover (registry : Retention.Registry) (key : String)
    (reference : Option ByteArray) (verify : IO Unit) (directory : System.FilePath)
    (identity : Recovery.ExecutionIdentity) (output : Protocol.WorkerControl.Evidence)
    (tag : String) (root : PublicationEvidence.Artifact) (evidence : PublicationEvidence.Receipt)
    (retained : Retention.Retained) (x y z : World) : Prop :=
  ((OutputRoot.present directory identity output.outputName output.outputPath registry.client x =
      .ok false y ∧
    ∃ bytes a b, registry.lookupReference key y = .ok (some bytes) a ∧
      (∀ r, reference = some r → r = bytes) ∧
      registry.matchesReference key bytes #[root] a = .ok true b ∧
      registry.observeReference bytes tag b = .ok (.retained retained) z) ∨
   (OutputRoot.present directory identity output.outputName output.outputPath registry.client x =
      .ok true y ∧
    ∃ prepared,
      ((reference = none ∧ registry.ensure key evidence none y = .ok retained prepared) ∨
       ∃ bytes a, reference = some bytes ∧
         registry.matchesReference key bytes #[root] y = .ok true a ∧
         registry.resumeReference bytes tag (some #[root]) a = .ok (.retained retained) prepared) ∧
      retained.handle.key = key ∧ Retention.GuardedBy registry key retained
        (fun a b => ∃ c, verify a = .ok () c ∧
          OutputRoot.release directory identity output.outputName output.outputPath registry.client c =
            .ok () b) prepared z))

private theorem via_handover {verify : IO Unit}
    {fetch : IO (Recovery.ExecutionIdentity × Authorized.Assignment × Protocol.WorkerControl.Evidence)}
    {expected : Option PublicationEvidence.Artifact}
    (ok : retainVia id registry call reference (some directory) verify fetch expected s = .ok retained t) :
    ∃ identity assignment output u random v root evidence w x y z,
      let tag := Lean.Json.compress (Lean.toJson ((random : ByteArray).data.map UInt8.toNat))
      fetch s = .ok (identity, assignment, output) u ∧
      IO.getRandomBytes 16 u = .ok random v ∧
      PublicationEvidence.captureAt registry.nix registry.client
        ⟨registry.destination, tag, registry.storeDir⟩ output.outputPath v = .ok (root, evidence) w ∧
      verify w = .ok () x ∧ verify z = .ok () t ∧
      (∀ artifact, expected = some artifact → artifact = root) ∧
      Handover registry (retentionKey id call.key) reference verify directory identity
        output tag root evidence retained x y z := by
  apply Triple.of_ok ok; unfold retainVia; set_option experimental.vcgen true in vcgen <;> subst_vars
  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, fun _ h => by subst h; exact eq_of_beq ‹_›, .inr ⟨‹_›, _, .inl ⟨rfl, ‹_›⟩, guarded ‹_›⟩⟩
  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, fun _ h => by subst h; exact eq_of_beq ‹_›, .inr ⟨‹_›, _, .inr ⟨_, _, rfl, ‹_›, ‹_›⟩, guarded ‹_›⟩⟩
  · simp only [Bool.not_eq_true] at *; subst_vars; obtain ⟨agreed, rfl⟩ := Bool.and_eq_true_iff.mp (by assumption : (_ && _) = true)
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, fun _ h => by subst h; exact eq_of_beq ‹_›, .inl ⟨‹_›, _, _, _, ‹_›, fun r hr => by subst hr; simpa using agreed, ‹_›, ‹_›⟩⟩

/-- A protected handover checks the joined selection before either route.
A missing provisional root requires a live read of the existing binding.
Otherwise the guarded action verifies the ledger and requests release of
that selection's provisional root. Concurrent release may already have
removed it. Filesystem identity, exclusion and Nix behavior remain external. -/
public theorem retain_handover
    (ok : retain ledger boundary registry call reference (some directory) s = .ok retained t) :
    let key := retentionKey id call.key
    ∃ identity assignment output u random v root evidence w x y z,
      let tag := Lean.Json.compress (Lean.toJson ((random : ByteArray).data.map UInt8.toNat))
      selection ledger boundary registry call s = .ok (identity, assignment, output) u ∧
      IO.getRandomBytes 16 u = .ok random v ∧
      PublicationEvidence.captureAt registry.nix registry.client
        ⟨registry.destination, tag, registry.storeDir⟩ output.outputPath v = .ok (root, evidence) w ∧
      ledger.verify w = .ok () x ∧ ledger.verify z = .ok () t ∧
      Handover registry key reference ledger.verify directory identity output tag root evidence retained x y z := by
  unfold retain at ok; obtain ⟨id', assn, out, u, rnd, v, root, ev, w, x, y, z, sel, gen, cap, first, last, _, handover⟩ := via_handover ok
  exact ⟨id', assn, out, u, rnd, v, root, ev, w, x, y, z, sel, gen, cap, first, last, handover⟩

variable {target : Target} {quiet : Recovery.Quiescence}
  {recover : Recovery.ExecutionIdentity → Control.DispatchHandle → IO (Option Realization.Bundle)}
  {verify : IO Unit} {expected : PublicationEvidence.Artifact}
  {output : Protocol.WorkerControl.Evidence}

/-- The guarded recovery between the first reference lookup and capture.
The supplied reader must authenticate the execution identity and ledger.
These checks bind its singleton output to the descriptor and registry. -/
public def OriginalSelection (target : Target) (quiet : Recovery.Quiescence)
    (recover : Recovery.ExecutionIdentity → Control.DispatchHandle → IO (Option Realization.Bundle))
    (registry : Retention.Registry) (output : Protocol.WorkerControl.Evidence) (s t : World) : Prop :=
  target.reservation.domain = "hydra_resource_reserved" ∧ target.reservation.history.length = 64 ∧
  ∃ descriptor work bundle,
    LaunchDescriptor.NamedCapacity.interpret target.proposal.request.descriptor = .ok (descriptor, work) ∧
    recover quiet.identity target.handle s = .ok (some bundle) t ∧
    NativeResult.evidenceOf bundle = some output ∧
    (work.derivationPath == output.derivationPath && work.outputName == output.outputName &&
      work.outputPath.all (· == output.outputPath) && work.originStore.isSome &&
      work.targetStore == some bundle.client.store && work.storeDir == some bundle.storeDir.toString &&
      registry.client.store == bundle.client.store && registry.storeDir == bundle.storeDir) = true

private def originalFetch (target : Target) (quiet : Recovery.Quiescence)
    (recover : Recovery.ExecutionIdentity → Control.DispatchHandle → IO (Option Realization.Bundle))
    (registry : Retention.Registry) :=
  selectionVia target.reservation registry target.proposal do
    let some bundle ← recover quiet.identity target.handle
      | throw (IO.userError "missing original managed output")
    pure (quiet.identity, target.assignment, bundle)

private theorem originalFetch_iff {identity assignment} :
    originalFetch target quiet recover registry s = .ok (identity, assignment, output) t ↔
      identity = quiet.identity ∧ assignment = target.assignment ∧
        OriginalSelection target quiet recover registry output s t := by
  unfold originalFetch selectionVia; refine ⟨fun ok => ?_, ?_⟩
  · apply Triple.of_ok ok
    set_option experimental.vcgen true in vcgen <;> obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj ‹(_, _, _) = (_, _, _)›
    · rfl
    · rfl
    · cases ‹_ = t›; cases ‹_ = some (_ : Realization.Bundle)›
      obtain ⟨domain, length⟩ := Bool.and_eq_true_iff.mp (by assumption : (target.reservation.domain == "hydra_resource_reserved" && target.reservation.history.length == 64) = true)
      exact ⟨eq_of_beq domain, eq_of_beq length, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›⟩
  · rintro ⟨rfl, rfl, domain, length, _, _, _, parsed, got, evidence, matched⟩
    simp only [domain, length, beq_self_eq_true, Bool.true_and, ↓reduceIte, parsed]
    refine (EIO.bind_of_ok _ (by rw [IO.ofExcept_ok_eq, EIO.pure_eq])).trans <|
      (EIO.bind_of_ok (a := (quiet.identity, target.assignment, _)) (t := t) _
        (by rw [EIO.bind_of_ok _ got]; exact EIO.pure_eq _ t)).trans ?_
    simp only [evidence, matched, ↓reduceIte]; exact EIO.pure_eq _ t

/-- Concrete calls up to and including the source capture. The registry
lookup precedes recovery and does not by itself establish a live root. -/
public def OriginalCapture (target : Target) (quiet : Recovery.Quiescence)
    (recover : Recovery.ExecutionIdentity → Control.DispatchHandle → IO (Option Realization.Bundle))
    (registry : Retention.Registry) (reference : Option ByteArray)
    (output : Protocol.WorkerControl.Evidence) (tag : String) (root : PublicationEvidence.Artifact)
    (evidence : PublicationEvidence.Receipt) (s w : World) : Prop :=
  ∃ a u random v,
    registry.lookupReference (retentionKey target.reservation target.proposal.key) s = .ok reference a ∧
    OriginalSelection target quiet recover registry output a u ∧
    IO.getRandomBytes 16 u = .ok random v ∧
    tag = Lean.Json.compress (Lean.toJson ((random : ByteArray).data.map UInt8.toNat)) ∧
    PublicationEvidence.captureAt registry.nix registry.client
      ⟨registry.destination, tag, registry.storeDir⟩ output.outputPath v = .ok (root, evidence) w

private theorem after_lookup {a : World}
    (found : registry.lookupReference (retentionKey target.reservation target.proposal.key) s =
      .ok reference a) :
    retainOriginal target quiet recover verify registry directory expected s =
      retainVia target.reservation registry target.proposal reference (some directory) verify
        (originalFetch target quiet recover registry) (some expected) a := by
  unfold retainOriginal; rw [EIO.bind_of_ok _ found]; rfl

/-- The original occurrence and terminal artifact survive both handover
routes. An interrupted first installation may be resumed if the provisional
root is present. After its disappearance the registry must answer a live
observation matching any reference recovered by the initial lookup. -/
public theorem retainOriginal_handover
    (ok : retainOriginal target quiet recover verify registry directory expected s = .ok retained t) :
    ∃ reference output tag evidence w x y z,
      OriginalCapture target quiet recover registry reference output tag expected evidence s w ∧
      verify w = .ok () x ∧
      Handover registry (retentionKey target.reservation target.proposal.key) reference verify
        directory quiet.identity output tag expected evidence retained x y z ∧
      verify z = .ok () t := by
  obtain ⟨reference, a, found, _⟩ := EIO.bind_ok ok; rw [after_lookup found] at ok
  obtain ⟨identity, _, output, u, random, v, root, evidence, w, x, y, z, sel, gen, cap, first, last, eq, handover⟩ := via_handover ok
  obtain ⟨hid, _, picked⟩ := originalFetch_iff.mp sel; have hroot := eq expected rfl
  exact ⟨reference, output, _, evidence, w, x, y, z, ⟨a, u, random, v, found, picked, gen, rfl, by rw [hroot]; exact cap⟩,
    first, by rw [← hid, hroot]; exact handover, last⟩

variable {tag : String} {root : PublicationEvidence.Artifact} {evidence : PublicationEvidence.Receipt}
  {a u v w x y : World} {random : ByteArray}

end Hydra.Controller.NamedRetention

namespace Hydra.Completion.ManagedRetention

open Hydra.WP

variable {Op Claimant Descriptor Ref : Type}
    {authority : Authority Op Claimant Descriptor Ref}
    {backend : Releaser Op Ref} {ref : Ref} {owner : Owner Op} {s t : World}

/-- Returning ready from reclaim acknowledges both retirement and
the release of precisely its owner and reference, in that order. -/
private theorem reclaim_ready_iff :
    reclaim authority backend ref s = .ok (.ready owner) t ↔
      ∃ u, authority.retire ref s = .ok (.ready owner) u ∧
        backend.release owner ref u = .ok () t := by
  unfold reclaim; refine ⟨fun ok => ?_, fun ⟨u, reply, rel⟩ =>
    (EIO.bind_of_ok _ reply).trans ((EIO.bind_of_ok _ rel).trans (EIO.pure_eq _ t))⟩
  apply Triple.of_ok ok; set_option experimental.vcgen true in vcgen <;> subst_vars
  · cases Retirement.ready.inj ‹_ = Retirement.ready owner›; exact ⟨_, ‹_›, ‹_›⟩
  · simp_all

/-- Ordered retirement calls on one binding, threading the world from the
first retirement to the point immediately before physical release. -/
public def ReadyCalls (owner : Owner Op) (ref : Ref) :
    List (Authority Op Claimant Descriptor Ref) → World → World → Prop
  | [], s, t => s = t
  | a :: rest, s, t => ∃ u, a.retire ref s = .ok (.ready owner) u ∧ ReadyCalls owner ref rest u t

variable {others : List (Authority Op Claimant Descriptor Ref)}

private theorem ReadyCalls.member (calls : ReadyCalls owner ref others s t) (mem : authority ∈ others) :
    ∃ before after u v, others = before ++ authority :: after ∧
      ReadyCalls owner ref before s u ∧ authority.retire ref u = .ok (.ready owner) v ∧ ReadyCalls owner ref after v t := by
  induction others generalizing s with
  | nil => cases mem
  | cons a rest ih =>
    obtain ⟨u, reply, more⟩ := calls; rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨[], rest, s, u, rfl, rfl, reply, more⟩
    obtain ⟨xs, ys, v, w, eq, pre, call, post⟩ := ih more tail
    exact ⟨a :: xs, ys, v, w, by rw [eq]; rfl, ⟨u, reply, pre⟩, call, post⟩

/-- At one immutable reference, hold names reflect drain at every pair of
admission and end cuts precisely when they distinguish the roster's uses.
The roster includes uncertain uses that may end before acquisition. -/
private theorem drain_iff_injOn {Use : Type*} (name : Use → HoldId) (roster : Set Use) :
    (∀ admitted ⊆ roster, ∀ ended ⊆ roster,
      name '' admitted \ name '' ended = ∅ ↔ admitted ⊆ ended) ↔ Set.InjOn name roster := by
  simp only [Set.sdiff_eq_empty]
  refine ⟨fun exactCuts x hx y hy same => ?_, fun inj _ joined _ ended => inj.image_subset_image_iff joined ended⟩
  simpa [same] using exactCuts {x} (Set.singleton_subset_iff.mpr hx) {y} (Set.singleton_subset_iff.mpr hy)

/-- For a known binding, assume retirement fenced every fresh commitment
and use before reporting readiness, and accounted for every active hold
at that cut. Logical drain and the actual release reply are separate tests.
An end marker requires evidence of stopped use, even after withdrawal. -/
public theorem reclaim_drained_iff {Use : Type*} {name : Use → HoldId}
    {roster admitted ended : Set Use} (unique : Set.InjOn name roster)
    (joins : admitted ⊆ roster) (ends : ended ⊆ roster)
    {active : Set HoldId} (rows : active = name '' admitted \ name '' ended)
    {status : Retirement Op} {u : World} (reply : authority.retire ref s = .ok status u)
    {fenced : Prop} (cut : status = .ready owner ↔ fenced ∧ active = ∅) :
    reclaim authority backend ref s = .ok (.ready owner) t ↔
      fenced ∧ admitted ⊆ ended ∧ backend.release owner ref u = .ok () t := by
  rw [reclaim_ready_iff]; rw [rows, (drain_iff_injOn name roster).mpr unique admitted joins ended ends] at cut
  refine ⟨fun ⟨_, ready, rel⟩ => ?_, fun ⟨closed, drained, rel⟩ => ⟨u, by rw [reply, cut.mpr ⟨closed, drained⟩], rel⟩⟩
  cases reply.symm.trans ready; exact ⟨(cut.mp rfl).1, (cut.mp rfl).2, rel⟩

end Hydra.Completion.ManagedRetention

namespace Hydra.Controller.ManagedPublication

open Hydra.Completion.ManagedRetention
open Hydra.WP Std.WP

variable {Claimant Descriptor : Type} {release : Store.Retention.ReleaseAuthority}
    {namespaceId : UInt64} {reference : ByteArray} {owner : Owner UInt64} {s t : World}

/-- Validation accepts exactly the canonical handles for this dispatch. -/
private theorem checkOwner_iff {handle : Store.Retention.Handle} :
    (∃ checked, checkOwner namespaceId owner reference = .ok checked ∧ checked.val = handle) ↔
      Store.Retention.Handle.decodeReference reference = .ok handle ∧ handle.reference = reference ∧
      handle.key = RetainedPublication.nixKey namespaceId owner.key owner.operation := by
  refine ⟨fun ⟨checked, _, h⟩ => h ▸ checked.property, fun ⟨decoded, valid⟩ => ?_⟩
  unfold checkOwner; split
  · grind
  · rename_i actual h; cases Except.ok.inj (h.symm.trans decoded); exact ⟨_, dite_eq_left valid, rfl⟩

private theorem nix_release_iff :
    (nixReleaser release namespaceId).release owner reference s = .ok () t ↔
      ∃ handle, Store.Retention.Handle.decodeReference reference = .ok handle ∧
        handle.reference = reference ∧
        handle.key = RetainedPublication.nixKey namespaceId owner.key owner.operation ∧
        release.release handle s = .ok true t := by
  unfold nixReleaser; refine ⟨fun ok => ?_, fun ⟨handle, decoded, canonical, key, done⟩ => ?_⟩
  · apply Triple.of_ok ok; set_option experimental.vcgen true in vcgen; simp_all
    obtain ⟨decoded, canonical, key⟩ := ‹Owned namespaceId owner reference›.property
    exact ⟨_, decoded, canonical, key, ‹release.release _ s = .ok true t›⟩
  · obtain ⟨checked, ok, rfl⟩ := checkOwner_iff.mpr ⟨decoded, canonical, key⟩
    simp only [EIO.bind_ok_iff]
    exact ⟨checked, s, by rw [ok, IO.ofExcept_ok_eq, EIO.pure_eq], true, t, done, EIO.pure_ok_iff.mpr ⟨rfl, rfl⟩⟩

/-- The managed Nix call acknowledges reclamation exactly when retirement
identified this dispatch and the release authority acknowledged this
decoded handle under its expected key. This is not a collection receipt. -/
private theorem nix_reclaim_iff {authority : Authority UInt64 Claimant Descriptor ByteArray} :
    reclaim authority (nixReleaser release namespaceId) reference s = .ok (.ready owner) t ↔
      ∃ u handle, authority.retire reference s = .ok (.ready owner) u ∧
        Store.Retention.Handle.decodeReference reference = .ok handle ∧ handle.reference = reference ∧
        handle.key = RetainedPublication.nixKey namespaceId owner.key owner.operation ∧ release.release handle u = .ok true t := by
  rw [reclaim_ready_iff]
  exact ⟨fun ⟨u, ret, ok⟩ => let ⟨h, c⟩ := nix_release_iff.mp ok; ⟨u, h, ret, c⟩,
    fun ⟨u, h, ret, c⟩ => ⟨u, ret, nix_release_iff.mpr ⟨h, c⟩⟩⟩

open Store.Retention

/-- Fix the request, generation and operation. A successful reclamation
under a different namespace used a distinct canonical reference and
recorded release under a different registry key. The filesystem must
preserve distinct names. This does not coordinate independent histories
which reuse the same namespace. -/
private theorem nix_reclaim_distinct_namespace
    {authority : Authority UInt64 Claimant Descriptor ByteArray} {other : UInt64} {pin : ByteArray}
    (different : namespaceId ≠ other) (checked : Owned other owner pin)
    (ok : reclaim authority (nixReleaser release namespaceId) reference s = .ok (.ready owner) t) :
    reference ≠ pin ∧ ∃ u handle, authority.retire reference s = .ok (.ready owner) u ∧
      Handle.decodeReference reference = .ok handle ∧ handle.key ≠ checked.val.key ∧ RecordedRelease release handle u t := by
  obtain ⟨u, handle, retired, decoded, _, key, rel⟩ := nix_reclaim_iff.mp ok; obtain ⟨bound, _, name⟩ := checked.property
  have apart : handle.key ≠ checked.val.key := fun same => by
    rw [key, name] at same; unfold RetainedPublication.nixKey at same
    simp only [String.append_left_inj, String.append_right_inj] at same; exact different (UInt64.toNat_inj.mp (Nat.repr_injective same))
  exact ⟨fun same => apart (congrArg Handle.key (Except.ok.inj (decoded.symm.trans (same ▸ bound)))), u, handle, retired, decoded, apart, ReleaseAuthority.release_recorded rel⟩

private theorem marker {registry : Registry} {handle : Handle}
    (ok : registry.checkHandle handle s = .ok () t) :
    registry.tombstone handle.key = System.FilePath.mk handle.directory / (handle.key ++ ".released") := by
  apply Triple.of_ok ok; unfold Registry.checkHandle; set_option experimental.vcgen true in vcgen; simp_all [Registry.tombstone]

private theorem marker_read {registry : Registry} {key : String} {present : Bool}
    (ok : released registry key s = .ok present t) :
    if present then ∃ data, (registry.tombstone key).symlinkMetadata s = .ok data t
    else ∃ name code detail, (registry.tombstone key).symlinkMetadata s = .error (.noFileOrDirectory name code detail) t := by
  cases present <;> (apply Triple.of_ok ok; unfold released; set_option experimental.vcgen true in vcgen <;> simp_all)

private theorem resumed {registry : Registry} {tag : String} {current : Retained} {hdl : Handle}
    (decoded : Handle.decodeReference reference = .ok hdl)
    (ok : registry.resumeReference reference tag none s = .ok (.retained current) t) :
    ∃ a b name code detail,
      (System.FilePath.mk hdl.directory / (hdl.key ++ ".released")).symlinkMetadata a =
        .error (.noFileOrDirectory name code detail) b := by
  apply Triple.of_ok ok; unfold Registry.resumeReference Registry.withLock readForHandle
  simp only [IO.FS.withFile_eq]; set_option experimental.vcgen true in vcgen; all_goals cases ‹_ = Observation.retained current›
  cases ‹PUnit›; cases ‹PUnit›; cases (‹Handle.decodeReference reference = .ok _›.symm.trans decoded)
  rw [← marker ‹Registry.checkHandle _ _ _ = _›]
  obtain ⟨b, hrel, hb⟩ : ∃ b, released registry hdl.key _ = .ok b _ ∧ b ≠ true := ⟨_, ‹released _ _ _ = _›, by assumption⟩
  rw [Bool.eq_false_iff.mpr hb] at hrel; exact ⟨_, _, marker_read hrel⟩

/-- The managed observation uses the exact canonical reference and dispatch
key. Its retained result comes from a fresh verification in the configured
registry. Admission, current generation and later protection need independent
authority and store evidence. -/
public theorem nix_observe {registry : Registry} {observation : IO String}
    {key : Completion.Key} {dispatch : Completion.GrantRecovery.Dispatch UInt64 Claimant Descriptor} {pin : Retained}
    (ok : (nixPreparation registry namespaceId observation).observe key dispatch reference s = .ok (some pin) t) :
    Handle.decodeReference reference = .ok pin.handle ∧ pin.handle.reference = reference ∧
    pin.handle.key = RetainedPublication.nixKey namespaceId key dispatch.operation ∧
    pin.handle.destination = registry.destination ∧ pin.handle.directory = registry.directory.toString ∧
    ∃ tag u a b, observation s = .ok tag u ∧ registry.observe pin.handle tag u = .ok (.retained pin) t ∧
      pin.observation.scope = ⟨registry.destination, tag, registry.storeDir⟩ ∧ pin.observation.selector = registry.client.store ∧
      Store.PublicationEvidence.capture registry.nix registry.client
        ⟨registry.destination, tag, registry.storeDir⟩ pin.observation.roots (some pin.original) a = .ok pin.observation b ∧
      Store.PublicationRefinement.Joint.VerifiedRead registry tag pin b := by
  have ⟨handle, tag, u, _, hobs, hreg⟩ : ∃ handle tag u, checkOwner namespaceId ⟨key, dispatch.operation⟩ reference = .ok handle ∧
      observation s = .ok tag u ∧ registry.observe handle.1 tag u = .ok (.retained pin) t := by
    apply Triple.of_ok ok; unfold nixPreparation; set_option experimental.vcgen true in vcgen
    all_goals try cases ‹none = some pin›
    cases ‹_ = some pin›; cases ‹_ = Observation.retained _›; cases ‹_ = t›; exact ⟨_, _, _, ‹_›, ‹_›, ‹_›⟩
  obtain ⟨decoded, canonical, named⟩ := handle.property
  have read : registry.observeReference reference tag u = .ok (.retained pin) t := by
    unfold Registry.observeReference
    exact EIO.bind_ok_iff.mpr ⟨_, _, ((congrFun (congrArg (IO.ofExcept (ε := String)) decoded) u).trans
      (congrFun (IO.ofExcept_ok_eq (ε := String) handle.1) u)).trans (EIO.pure_eq handle.1 u), hreg⟩
  obtain ⟨actual, a, b, captured⟩ := Store.NamedReceipt.Handoff.active_capture read
  rw [Except.ok.inj (decoded.symm.trans actual)] at canonical named hreg; obtain ⟨scope, selector, _⟩ := Store.PublicationEvidence.capture_result captured
  have matched : pin.handle.destination = registry.destination ∧ pin.handle.directory = registry.directory.toString := by
    unfold Registry.observe at hreg; obtain ⟨_, _, checked, _⟩ := EIO.bind_ok hreg
    apply Triple.of_ok checked; unfold Registry.checkHandle requireKey; set_option experimental.vcgen true in vcgen <;> simp_all [Bool.and_eq_true, beq_iff_eq]
  exact ⟨actual, canonical, named, matched.1, matched.2, tag, u, a, b, hobs, hreg, scope, selector, captured, Store.PublicationRefinement.Joint.retained_read captured⟩

private theorem unchanged {binding : Binding} {roots : Array Store.PublicationEvidence.Artifact}
    (ok : binding.roots s = .ok roots t) : s = t := by
  unfold Binding.roots at ok; rw [Array.mapM_eq_foldlM, ← Array.foldlM_toList] at ok
  generalize binding.rootPaths.toList = paths at ok; generalize (#[] : Array Store.PublicationEvidence.Artifact) = init at ok
  induction paths generalizing init with
  | nil => exact (EIO.pure_ok ok).2
  | cons _ _ ih =>
    rw [List.foldlM_cons] at ok; obtain ⟨_, w, step, more⟩ := EIO.bind_ok ok
    have : s = w := by apply Triple.of_ok step; set_option experimental.vcgen true in vcgen; subst_vars; rfl
    subst this; exact ih _ more

private theorem single {registry : Registry} {binding : Binding} {root : Store.PublicationEvidence.Artifact}
    {a : World} (roots : binding.roots a = .ok #[root] s) (ok : rootsRegistered registry binding s = .ok true t) :
    registered registry (registry.link binding.key 0) root s = .ok true t := by
  cases unchanged roots; unfold rootsRegistered at ok
  obtain ⟨rs, _, got, rest⟩ := EIO.bind_ok ok; cases roots.symm.trans got
  simp only [show (#[root]).zipIdx = #[(root, 0)] from rfl, ← Array.forIn_toList, List.forIn_cons, List.forIn_nil, bind_assoc] at rest
  apply Triple.of_ok rest; set_option experimental.vcgen true in vcgen; simp_all

/-- The exact link was a symlink and the provisioned store command
reported this link to this path. The deployment interprets that report. -/
public def RootReport (registry : Registry) (key : String) (path : String) (s t : World) : Prop :=
  let link := registry.directory / s!"{key}.root-{(0 : Nat)}"
  ∃ metadata u result,
    link.symlinkMetadata s = .ok metadata u ∧ metadata.type = .symlink ∧
    IO.Process.output {
      cmd := registry.client.executable.toString
      args := #["--store", registry.client.store] ++ #["--query", "--roots", "--", path]} none u =
        .ok result t ∧ result.exitCode = 0 ∧ s!"{link} -> {path}" ∈ result.stdout.splitOn "\n"

private theorem report {registry : Registry} {key : String} {root : Store.PublicationEvidence.Artifact}
    (ok : registered registry (registry.link key 0) root s = .ok true t) : RootReport registry key root.path s t := by
  apply Triple.of_ok ok; unfold registered invoke; set_option experimental.vcgen true in (vcgen; simp_all)
  exact ⟨_, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩

/-- Release one namespace, then guard a singleton in another namespace
of that same registry. Even when both publish the very same artifact,
the action follows a fresh report for the surviving binding's own link.
The caller must ensure physical exclusion and faithful GC registration. -/
public theorem nix_reclaim_guard
    {authority : Authority UInt64 Claimant Descriptor ByteArray} {registry : Registry} {other : UInt64} {pin : ByteArray}
    {retained : Retained} {root : Store.PublicationEvidence.Artifact} {act : IO Unit} {finish : World}
    {nix directory storeDir : System.FilePath} {client : Store.Nix.Client} {destination : String} {before after : World}
    (opened : openLocal nix client directory destination storeDir before = .ok (registry, release) after)
    (different : namespaceId ≠ other) (checked : Owned other owner pin)
    (same : retained.handle = checked.val) (one : retained.observation.roots = #[root])
    (ready : reclaim authority (nixReleaser release namespaceId) reference s = .ok (.ready owner) t)
    (guard : registry.withRetained retained.handle.key retained act t = .ok () finish) :
    release.Provisioned registry client storeDir destination ∧ reference ≠ pin ∧
    (∃ u handle, authority.retire reference s = .ok (.ready owner) u ∧
      Handle.decodeReference reference = .ok handle ∧ handle.key ≠ retained.handle.key ∧
      RecordedRelease release handle u t) ∧
    GuardedBy registry retained.handle.key retained
      (fun z a => (∃ y, RootReport registry retained.handle.key root.path y z) ∧ act z = .ok () a) t finish := by
  obtain ⟨apart, rel⟩ := nix_reclaim_distinct_namespace different checked ready; refine ⟨openLocal_release opened, apart, by rw [same]; exact rel, ?_⟩
  obtain ⟨_, lock, start, u, v, w, x, y, z, a, binding, valid, opened, entered, read, bound, active, roots, table, registered, action, left⟩ := Registry.withRetained_guarded guard
  have hr := report (single (by rw [← one]; exact roots) registered); have hk : binding.key = retained.handle.key := congrArg Handle.key bound; rw [hk] at hr
  exact ⟨lock, start, u, v, w, x, y, z, a, binding, valid, opened, entered, read, bound, active, roots, table, registered, ⟨⟨y, hr⟩, action⟩, left⟩

end Hydra.Controller.ManagedPublication

namespace Hydra.Completion.ManagedRetention

open Hydra.WP

/-- Across an ordered roster of retirement authorities naming one reference
and a surviving set of active retained holds at one coherent store view,
every listed authority returning ready before physical release implies that
every listed authority is fenced with all distinct admitted uses drained,
the last authority in the plan witnesses `reclaim` returning `.ready owner`,
and the surviving independent holds remain usable after removing `lost`
if and only if `lost` misses the union of their recorded reachable closures. -/
public theorem multi_history_collection_iff {Op Claimant Descriptor Ref : Type}
    {Hold Use : Type*}
    {authorities : List (Authority Op Claimant Descriptor Ref)}
    {backend : Releaser Op Ref} {ref : Ref} {owner : Owner Op} {s u t : World}
    {name : Authority Op Claimant Descriptor Ref → Use → HoldId}
    {roster admitted ended : Authority Op Claimant Descriptor Ref → Set Use}
    {fenced : Authority Op Claimant Descriptor Ref → Prop}
    {pins : Hold → Hydra.Store.Retention.Retained} {active : Set Hold}
    {view : Hydra.JobPublication.DestinationObservation Hydra.Store.PublicationEvidence.Artifact String}
    (unique : ∀ a ∈ authorities, Set.InjOn (name a) (roster a))
    (joins : ∀ a ∈ authorities, admitted a ⊆ roster a)
    (ends : ∀ a ∈ authorities, ended a ⊆ roster a)
    (cut : ∀ a ∈ authorities, ∀ x y, a.retire ref x = .ok (.ready owner) y →
      fenced a ∧ name a '' admitted a \ name a '' ended a = ∅)
    (coherent : ∀ i ∈ active, Hydra.Store.PublicationEvidence.Coherent (pins i).observation.table
      view.references view.resolve view.accepted)
    (lost : Set Hydra.Store.PublicationEvidence.Artifact)
    (calls : ReadyCalls owner ref authorities s u)
    (released : backend.release owner ref u = .ok () t) :
    (∀ a ∈ authorities, fenced a ∧ admitted a ⊆ ended a) ∧
    (∀ before last, authorities = before ++ [last] →
      ∃ x, ReadyCalls owner ref before s x ∧ reclaim last backend ref x = .ok (.ready owner) t) ∧
    (Hydra.Availability.usable view.resolved.refersTo (view.accepted \ lost)
      (SetRel.image ({p | p.2 ∈ (pins p.1).observation.roots} :
        SetRel Hold Hydra.Store.PublicationEvidence.Artifact) active) ↔
      Disjoint (⋃ i ∈ active,
        Hydra.Availability.referenceClosure
          (Hydra.Store.PublicationRefinement.recordedView (pins i).original).resolved.refersTo
          {x | x ∈ (pins i).observation.roots}) lost) := by
  have hlast : ∀ (xs : List (Authority Op Claimant Descriptor Ref)) (s0 : World),
      ReadyCalls owner ref xs s0 u → ∀ before last, xs = before ++ [last] →
        ∃ x, ReadyCalls owner ref before s0 x ∧ last.retire ref x = .ok (.ready owner) u := by
    intro xs
    induction xs with
    | nil => intro _ _ before last h; cases before <;> cases h
    | cons a rest ih =>
      intro s0 hc before last h
      cases before with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨v, ret, eq⟩ := hc
        cases eq
        exact ⟨s0, rfl, ret⟩
      | cons b bs =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨v, ret, more⟩ := hc
        obtain ⟨x, pre, tail⟩ := ih v more bs last rfl
        exact ⟨x, ⟨v, ret, pre⟩, tail⟩
  refine ⟨fun a mem => ?_, fun before last heq => ?_,
    Hydra.Store.PublicationRefinement.retained_after_collection_iff pins active coherent lost⟩
  · obtain ⟨_, _, x, y, _, _, retired, _⟩ := calls.member mem
    obtain ⟨hf, hdrain⟩ := cut a mem x y retired
    exact ⟨hf, ((drain_iff_injOn (name a) (roster a)).mpr (unique a mem)
      (admitted a) (joins a mem) (ended a) (ends a mem)).mp hdrain⟩
  · obtain ⟨x, pre, ret⟩ := hlast authorities s calls before last heq
    exact ⟨x, pre, reclaim_ready_iff.mpr ⟨u, ret, released⟩⟩

end Hydra.Completion.ManagedRetention
