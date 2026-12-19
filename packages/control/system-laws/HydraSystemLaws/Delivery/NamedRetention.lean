module

public import HydraDeliveryNix.NamedRetention
public import HydraNixExecution.NixExecutionBoundary.OutputRoot
public import HydraNixExecution.NativeResult
public import HydraSystemLaws.Store.NamedReceipt.Guard
public import HydraWorkerLaws.WorkerDispatch.Grant
import all HydraDeliveryNix.NamedRetention
import all HydraSystemLaws.Store.NamedReceipt.Guard
public import HydraFoundationProof.WP

namespace Hydra.Controller.NamedRetention

open Hydra.Completion Hydra.Agent Hydra.Controller.NamedRealizationConsumer
open Hydra.Store Hydra.Agent.ExecutionAuthority NixExecutionBoundary
open Hydra.WP

variable {id : Identity} {ledger : Ledger id}
  {boundary : ManagedExecution UInt64 UInt64 String Realization.Bundle}
  {registry : Retention.Registry} {call : Hydra.GrantProposal.Call UInt64 UInt64 String}
  {reference : Option ByteArray} {directory : System.FilePath}
  {retained : Retention.Retained} {s t : World}

/-- Acceptance preserves the whole observation and compares both the full
proposal (including its predecessor) and the executor's scoped identity. -/
public theorem checkRetired_iff (target : Target)
    (execution : ManagedExecution UInt64 UInt64 String Realization.Bundle)
    (r : Retired) :
    (checkRetired target execution r).map Subtype.val = some r ↔
      r.target = target ∧ r.quiet.identity = execution.identity target.handle := by
  unfold checkRetired
  split <;> simp_all

/-- Trace the authority side to the exact grant receipt and the managed
journal's drain record. These are successive observations in the pinned
history, not a transaction or proof of an adapter's faithfulness. -/
public theorem readRetired_source {r : Retired}
    (ok : readRetired ledger call s = .ok r t) :
    ∃ a b c d journal,
      r.target = ⟨id, call, r.target.assignment⟩ ∧
      ledger.verify s = .ok () a ∧
      ledger.store.authority.authority call.key a =
        .ok (.terminal r.target.assignment .succeeded) b ∧
      ledger.store.authority.lookupGrantReceipt call.key call.operation call.request b =
        .ok (some (.recorded (.granted r.target.assignment))) c ∧
      ledger.journal.read r.target.handle.key r.target.handle.dispatch c =
        .ok .retiredClaimed d ∧
      ledger.journal.managed = some journal ∧
      journal.read r.target.handle.key r.target.handle.dispatch d =
        .ok (some ⟨r.quiet.identity, some r.quiet.evidence⟩) t := by
  unfold readRetired at ok
  obtain ⟨_, a, verify, ok⟩ := EIO.bind_ok ok
  obtain ⟨status, b, terminal, ok⟩ := EIO.bind_ok ok
  split at ok
  case h_2 => exact (EIO.throw_ok_absurd ok).elim
  obtain ⟨result, c, recovered, ok⟩ := EIO.bind_ok ok
  split at ok
  case h_2 => exact (EIO.throw_ok_absurd ok).elim
  rename_i grant
  obtain ⟨assignment, receipt, handle⟩ := (WorkerDispatch.recover_iff _ _ _).mp recovered
  dsimp only at ok
  split at ok
  case isFalse =>
    obtain ⟨_, _, impossible, _⟩ := EIO.bind_ok ok
    exact (EIO.throw_ok_absurd impossible).elim
  rename_i same
  rw [handle] at same
  simp only [beq_iff_eq] at same
  subst assignment
  obtain ⟨permission, d, retired, ok⟩ := EIO.bind_ok ok
  split at ok
  case isFalse =>
    obtain ⟨_, _, impossible, _⟩ := EIO.bind_ok ok
    exact (EIO.throw_ok_absurd impossible).elim
  rename_i retiredEq
  cases managed : ledger.journal.managed <;> rw [managed] at ok
  case none => exact (EIO.throw_ok_absurd ok).elim
  rename_i journal
  obtain ⟨permission, _, recorded, ok⟩ := EIO.bind_ok ok
  split at ok
  case h_2 => exact (EIO.throw_ok_absurd ok).elim
  rename_i claim
  rcases claim with ⟨identity, _ | evidence⟩
  · exact (EIO.throw_ok_absurd ok).elim
  · obtain ⟨rfl, rfl⟩ := EIO.pure_ok ok
    exact ⟨_, _, _, _, journal, rfl, verify, terminal, receipt,
      by simpa [Target.handle, handle, eq_of_beq retiredEq] using retired,
      rfl, by simpa [Target.handle, handle] using recorded⟩

/-- A successful selection actually read the matching retirement and pinned
the ledger before recovering the result on that exact occurrence. -/
public theorem selection_recovery {identity assignment output}
    (ok : selection ledger boundary registry call s = .ok (identity, assignment, output) t) :
    let target : Target := ⟨id, call, assignment⟩
    ∃ receipt recover bundle a b,
      readRetired ledger call s = .ok receipt a ∧
      receipt.target = target ∧ receipt.quiet.identity = identity ∧
      identity = boundary.identity target.handle ∧
      boundary.recoverResult = some recover ∧
      boundary.pinLedger ledger.store.authority.lineage a = .ok () b ∧
      recover identity target.handle b = .ok (some bundle) t := by
  unfold selection selectionVia at ok
  split at ok
  case isFalse =>
    obtain ⟨_, _, impossible, _⟩ := EIO.bind_ok ok
    exact (EIO.throw_ok_absurd impossible).elim
  obtain ⟨⟨_, _⟩, _, parsed, ok⟩ := EIO.bind_ok ok
  obtain ⟨parsedVal, rfl⟩ := IO.ofExcept_ok parsed
  cases h : LaunchDescriptor.NamedCapacity.interpret call.request.descriptor <;>
    rw [h] at parsedVal <;> cases parsedVal
  obtain ⟨⟨_, _, joinedBundle⟩, _, got, ok⟩ := EIO.bind_ok ok
  dsimp only at ok
  cases outputRead : NativeResult.evidenceOf joinedBundle <;> rw [outputRead] at ok
  case none => exact (EIO.throw_ok_absurd ok).elim
  dsimp only at ok
  split at ok
  case isFalse =>
    obtain ⟨_, _, impossible, _⟩ := EIO.bind_ok ok
    exact (EIO.throw_ok_absurd impossible).elim
  obtain ⟨heq, rfl⟩ := EIO.pure_ok ok
  cases heq
  unfold joined at got
  obtain ⟨receipt, a, read, got⟩ := EIO.bind_ok got
  dsimp only at got
  cases check : checkRetired ⟨id, call, receipt.target.assignment⟩ boundary receipt <;> rw [check] at got
  case none => exact (EIO.throw_ok_absurd got).elim
  rename_i checked
  unfold checkRetired at check
  split at check
  case isFalse => cases check
  rename_i same
  cases check
  obtain ⟨_, _, recovered, got⟩ := EIO.bind_ok got
  obtain ⟨hEq, rfl⟩ := EIO.pure_ok got
  cases hEq
  unfold recoverChecked at recovered
  split at recovered
  case isFalse =>
    obtain ⟨_, _, impossible, _⟩ := EIO.bind_ok recovered
    exact (EIO.throw_ok_absurd impossible).elim
  cases has : boundary.recoverResult <;> rw [has] at recovered
  case none => exact (EIO.throw_ok_absurd recovered).elim
  rename_i recover
  obtain ⟨_, b, pinned, recovered⟩ := EIO.bind_ok recovered
  obtain ⟨_ | bundle, _, fetched, recovered⟩ := EIO.bind_ok recovered
  · exact (EIO.throw_ok_absurd recovered).elim
  · obtain ⟨rfl, rfl⟩ := EIO.pure_ok recovered
    exact ⟨receipt, recover, _, a, b, read, same.1, rfl, same.2, rfl, pinned, fetched⟩

private theorem guarded {check : IO Unit} {key : String} {act : IO Unit} {before after : World}
    (ok : registry.withRetained key retained (do check; act) before = .ok () after) :
    retained.handle.key = key ∧ Retention.GuardedBy registry key retained
      (fun a b => ∃ c, check a = .ok () c ∧ act c = .ok () b) before after := by
  obtain ⟨same, lock, start, a, b, c, d, e, f, g, binding,
    valid, opened, enter, read, identity, active, roots, table, live, ran, leave⟩ :=
    Retention.Registry.withRetained_guarded ok
  obtain ⟨_, _, verify, done⟩ := EIO.bind_ok ran
  exact ⟨same, lock, start, a, b, c, d, e, f, g, binding,
    valid, opened, enter, read, identity, active, roots, table, live, ⟨_, verify, done⟩, leave⟩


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

private structure HandoverWitness (id : Identity) (registry : Retention.Registry)
    (call : Hydra.GrantProposal.Call UInt64 UInt64 String) (reference : Option ByteArray)
    (directory : System.FilePath) (verify : IO Unit)
    (fetch : IO (Recovery.ExecutionIdentity × Authorized.Assignment × Protocol.WorkerControl.Evidence))
    (retained : Retention.Retained) (s t : World) where
  identity : Recovery.ExecutionIdentity
  assignment : Authorized.Assignment
  output : Protocol.WorkerControl.Evidence
  u : World
  random : ByteArray
  v : World
  root : PublicationEvidence.Artifact
  evidence : PublicationEvidence.Receipt
  w : World
  x : World
  y : World
  z : World
  selected : fetch s = .ok (identity, assignment, output) u
  generated : IO.getRandomBytes 16 u = .ok random v
  captured : PublicationEvidence.captureAt registry.nix registry.client
    ⟨registry.destination, Lean.Json.compress (Lean.toJson ((random : ByteArray).data.map UInt8.toNat)),
      registry.storeDir⟩ output.outputPath v = .ok (root, evidence) w
  first : verify w = .ok () x
  last : verify z = .ok () t
  handover : Handover registry (retentionKey id call.key) reference verify directory identity
    output (Lean.Json.compress (Lean.toJson ((random : ByteArray).data.map UInt8.toNat)))
    root evidence retained x y z

private theorem via_handover {verify : IO Unit}
    {fetch : IO (Recovery.ExecutionIdentity × Authorized.Assignment × Protocol.WorkerControl.Evidence)}
    {expected : Option PublicationEvidence.Artifact}
    (ok : retainVia id registry call reference (some directory) verify fetch expected s = .ok retained t) :
    ∃ h : HandoverWitness id registry call reference directory verify fetch retained s t,
      ∀ artifact, expected = some artifact → artifact = h.root := by
  unfold retainVia at ok
  obtain ⟨⟨identity, assignment, output⟩, u, selected, ok⟩ := EIO.bind_ok ok
  obtain ⟨random, v, generated, ok⟩ := EIO.bind_ok ok
  obtain ⟨⟨root, evidence⟩, w, captured, ok⟩ := EIO.bind_ok ok
  dsimp only at ok
  split at ok
  case isFalse =>
    obtain ⟨_, _, impossible, _⟩ := EIO.bind_ok ok
    exact (EIO.throw_ok_absurd impossible).elim
  rename_i same
  have agreedRoot : ∀ artifact, expected = some artifact → artifact = root := by
    rintro artifact rfl
    exact eq_of_beq same
  obtain ⟨_, x, verified, ok⟩ := EIO.bind_ok ok
  obtain ⟨present, y, checked, ok⟩ := EIO.bind_ok ok
  cases present
  · simp only [Bool.false_eq_true, ↓reduceIte] at ok
    obtain ⟨prior, a, found, ok⟩ := EIO.bind_ok ok
    cases prior
    · obtain ⟨_, _, bad, _⟩ := EIO.bind_ok ok; exact (EIO.throw_ok_absurd bad).elim
    rename_i bytes
    obtain ⟨matched, b, valid, ok⟩ := EIO.bind_ok ok
    split at ok
    case isFalse => obtain ⟨_, _, bad, _⟩ := EIO.bind_ok ok; exact (EIO.throw_ok_absurd bad).elim
    rename_i combined
    obtain ⟨reply, z, observed, ok⟩ := EIO.bind_ok ok
    cases reply with
    | retained _ =>
      obtain ⟨_, _, last, done⟩ := EIO.bind_ok ok
      obtain ⟨rfl, rfl⟩ := EIO.pure_ok done
      obtain ⟨agreed, rfl⟩ := Bool.and_eq_true_iff.mp combined
      exact ⟨⟨identity, assignment, output, u, random, v, root, evidence, w, x, y, z,
        selected, generated, captured, verified, last, .inl
          ⟨checked, bytes, a, b, found, fun r hr => by rw [hr] at agreed; exact eq_of_beq agreed, valid, observed⟩⟩, agreedRoot⟩
    | _ =>
      obtain ⟨_, _, bad, _⟩ := EIO.bind_ok ok
      exact (EIO.throw_ok_absurd bad).elim
  · simp only [↓reduceIte] at ok
    cases reference with
    | none =>
      obtain ⟨_, prepared, installed, ok⟩ := EIO.bind_ok ok
      obtain ⟨_, z, held, ok⟩ := EIO.bind_ok ok
      obtain ⟨_, _, last, done⟩ := EIO.bind_ok ok
      obtain ⟨rfl, rfl⟩ := EIO.pure_ok done
      exact ⟨⟨identity, assignment, output, u, random, v, root, evidence, w, x, y, z,
        selected, generated, captured, verified, last, .inr
          ⟨checked, prepared, .inl ⟨rfl, installed⟩, guarded held⟩⟩, agreedRoot⟩
    | some bytes =>
      obtain ⟨matched, a, valid, ok⟩ := EIO.bind_ok ok
      cases matched
      · obtain ⟨_, _, bad, _⟩ := EIO.bind_ok ok; exact (EIO.throw_ok_absurd bad).elim
      obtain ⟨reply, prepared, resumed, ok⟩ := EIO.bind_ok ok
      cases reply with
      | retained _ =>
        obtain ⟨_, _, pureLive, ok⟩ := EIO.bind_ok ok
        obtain ⟨hEq, rfl⟩ := EIO.pure_ok pureLive
        cases hEq
        obtain ⟨_, z, held, ok⟩ := EIO.bind_ok ok
        obtain ⟨_, _, last, done⟩ := EIO.bind_ok ok
        obtain ⟨rfl, rfl⟩ := EIO.pure_ok done
        exact ⟨⟨identity, assignment, output, u, random, v, root, evidence, w, x, y, z,
          selected, generated, captured, verified, last, .inr
            ⟨checked, prepared, .inr ⟨bytes, a, rfl, valid, resumed⟩, guarded held⟩⟩, agreedRoot⟩
      | _ =>
        obtain ⟨_, _, bad, _⟩ := EIO.bind_ok ok
        exact (EIO.throw_ok_absurd bad).elim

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
  unfold retain at ok
  obtain ⟨h, _⟩ := via_handover ok
  exact ⟨h.identity, h.assignment, h.output, h.u, h.random, h.v, h.root, h.evidence, h.w, h.x,
    h.y, h.z, h.selected, h.generated, h.captured, h.first, h.last, h.handover⟩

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
  unfold originalFetch selectionVia
  constructor
  · intro ok
    split at ok
    case isFalse =>
      obtain ⟨_, _, impossible, _⟩ := EIO.bind_ok ok
      exact (EIO.throw_ok_absurd impossible).elim
    rename_i shape
    obtain ⟨domain, length⟩ := Bool.and_eq_true_iff.mp shape
    obtain ⟨⟨_, _⟩, _, parsed, ok⟩ := EIO.bind_ok ok
    obtain ⟨parsedVal, rfl⟩ := IO.ofExcept_ok parsed
    cases decoded : LaunchDescriptor.NamedCapacity.interpret target.proposal.request.descriptor <;>
      rw [decoded] at parsedVal <;> cases parsedVal
    obtain ⟨⟨_, _, bundle⟩, _, got, ok⟩ := EIO.bind_ok ok
    obtain ⟨_ | b, _, read, done⟩ := EIO.bind_ok got
    · exact (EIO.throw_ok_absurd done).elim
    obtain ⟨hEq, rfl⟩ := EIO.pure_ok done
    cases hEq
    dsimp only at ok
    cases evidence : NativeResult.evidenceOf bundle <;> rw [evidence] at ok
    case none => exact (EIO.throw_ok_absurd ok).elim
    dsimp only at ok
    split at ok
    case isFalse =>
      obtain ⟨_, _, impossible, _⟩ := EIO.bind_ok ok
      exact (EIO.throw_ok_absurd impossible).elim
    rename_i matchesOutput
    obtain ⟨heq, rfl⟩ := EIO.pure_ok ok
    cases heq
    exact ⟨rfl, rfl, eq_of_beq domain, eq_of_beq length, _, _, _, decoded, read, evidence, matchesOutput⟩
  · rintro ⟨rfl, rfl, domain, length, descriptor, work, bundle, parsed, got, evidence, matched⟩
    simp only [domain, length, beq_self_eq_true, Bool.true_and, ↓reduceIte, parsed]
    refine (EIO.bind_of_ok _ (by rw [IO.ofExcept_ok_eq, EIO.pure_eq])).trans ?_
    refine (EIO.bind_of_ok (a := (quiet.identity, target.assignment, bundle)) (t := t) _ ?_).trans ?_
    · rw [EIO.bind_of_ok _ got]
      exact EIO.pure_eq (quiet.identity, target.assignment, bundle) t
    · simp only [evidence, matched, ↓reduceIte]
      exact EIO.pure_eq _ t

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
  unfold retainOriginal
  rw [EIO.bind_of_ok _ found]
  rfl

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
  obtain ⟨reference, a, found, _⟩ := EIO.bind_ok ok
  rw [after_lookup found] at ok
  obtain ⟨h, eq⟩ := via_handover ok
  obtain ⟨hid, _, picked⟩ := originalFetch_iff.mp h.selected
  have hroot := eq expected rfl
  refine ⟨reference, h.output, _, h.evidence, h.w, h.x, h.y, h.z,
    ⟨a, h.u, h.random, h.v, found, picked, h.generated, rfl, by rw [hroot]; exact h.captured⟩,
    h.first, by rw [← hid, hroot]; exact h.handover, h.last⟩

variable {tag : String} {root : PublicationEvidence.Artifact} {evidence : PublicationEvidence.Receipt}
  {a u v w x y : World} {random : ByteArray}

/-- An unavailable source capture propagates its own error and world
before the adapter can install or release a root. -/
public theorem retainOriginal_capture_error {e : IO.Error}
    (found : registry.lookupReference (retentionKey target.reservation target.proposal.key) s =
      .ok reference a)
    (picked : OriginalSelection target quiet recover registry output a u)
    (generated : IO.getRandomBytes 16 u = .ok random v)
    (failed : PublicationEvidence.captureAt registry.nix registry.client
      ⟨registry.destination, Lean.Json.compress (Lean.toJson (random.data.map UInt8.toNat)), registry.storeDir⟩
      output.outputPath v = .error e w) :
    retainOriginal target quiet recover verify registry directory expected s = .error e w := by
  rw [after_lookup found]
  unfold retainVia
  rw [EIO.bind_of_ok _ (originalFetch_iff.mpr ⟨rfl, rfl, picked⟩)]
  dsimp only
  rw [EIO.bind_of_ok _ generated]
  exact EIO.bind_of_error _ failed

/-- Even a same-path change in the NAR hash or size stops at the end
of capture, before the ledger recheck, registry installation or release. -/
public theorem retainOriginal_mismatch
    (captured : OriginalCapture target quiet recover registry reference output tag root evidence s w)
    (changed : expected ≠ root) :
    retainOriginal target quiet recover verify registry directory expected s =
      .error (IO.userError "named source differs from terminal artifact") w := by
  obtain ⟨a, u, r, v, found, picked, gen, rfl, cap⟩ := captured
  rw [after_lookup found]
  unfold retainVia
  rw [EIO.bind_of_ok _ (originalFetch_iff.mpr ⟨rfl, rfl, picked⟩)]
  dsimp only
  rw [EIO.bind_of_ok _ gen, EIO.bind_of_ok _ cap]
  have ne : (expected == root) = false := by simp [changed]
  simp only [Option.all_some, ne, Bool.false_eq_true, ↓reduceIte]
  exact EIO.bind_of_error _ (EIO.throw_eq _ w)

/-- With no provisional root, even a matching capture cannot create
a new binding when the second reference lookup is empty. -/
public theorem retainOriginal_unprotected
    (captured : OriginalCapture target quiet recover registry reference output tag expected evidence s w)
    (verified : verify w = .ok () x)
    (gone : OutputRoot.present directory quiet.identity output.outputName output.outputPath registry.client x =
      .ok false y)
    (missing : registry.lookupReference (retentionKey target.reservation target.proposal.key) y = .ok none t) :
    retainOriginal target quiet recover verify registry directory expected s =
      .error (IO.userError "missing provisional root before retention") t := by
  obtain ⟨a, u, r, v, found, picked, gen, rfl, cap⟩ := captured
  rw [after_lookup found]
  unfold retainVia
  rw [EIO.bind_of_ok _ (originalFetch_iff.mpr ⟨rfl, rfl, picked⟩)]
  dsimp only
  rw [EIO.bind_of_ok _ gen, EIO.bind_of_ok _ cap]
  simp only [Option.all_some, beq_self_eq_true, ↓reduceIte]
  rw [EIO.bind_of_ok _ verified, EIO.bind_of_ok _ gone]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [EIO.bind_of_ok _ missing]
  exact EIO.bind_of_error _ (EIO.throw_eq _ t)

end Hydra.Controller.NamedRetention
