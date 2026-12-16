module

public import HydraDelivery.NamedRetention
public import HydraNixExecution.NixExecutionBoundary.OutputRoot
public import HydraStoreLaws.NamedReceipt.Guard
import all HydraDelivery.NamedRetention
import all HydraStoreLaws.NamedReceipt.Guard
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

namespace Hydra.Controller.NamedRetention

open Hydra.Completion Hydra.Agent Hydra.Controller.NamedRealizationConsumer
open Hydra.Store Hydra.Agent.ExecutionAuthority NixExecutionBoundary

local notation "World" => ST.Internal.Void IO.RealWorld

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
  obtain ⟨_, a, verify, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨status, b, terminal, ok⟩ := EST.bind_ok.mp ok
  split at ok
  case h_2 => cases ok
  obtain ⟨result, c, recovered, ok⟩ := EST.bind_ok.mp ok
  split at ok
  case h_2 => cases ok
  rename_i grant
  obtain ⟨assignment, receipt, handle⟩ := (WorkerDispatch.recover_iff _ _ _).mp recovered
  dsimp only at ok
  split at ok
  case isFalse =>
    obtain ⟨_, _, impossible, _⟩ := EST.bind_ok.mp ok
    cases impossible
  rename_i same
  rw [handle] at same
  simp only [beq_iff_eq] at same
  subst assignment
  obtain ⟨permission, d, retired, ok⟩ := EST.bind_ok.mp ok
  split at ok
  case isFalse =>
    obtain ⟨_, _, impossible, _⟩ := EST.bind_ok.mp ok
    cases impossible
  rename_i retiredEq
  cases managed : ledger.journal.managed <;> rw [managed] at ok
  case none => cases ok
  rename_i journal
  obtain ⟨permission, _, recorded, ok⟩ := EST.bind_ok.mp ok
  split at ok
  case h_2 => cases ok
  rename_i claim
  rcases claim with ⟨identity, _ | evidence⟩ <;> cases ok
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
    obtain ⟨_, _, impossible, _⟩ := EST.bind_ok.mp ok
    cases impossible
  obtain ⟨⟨_, _⟩, _, parsed, ok⟩ := EST.bind_ok.mp ok
  unfold IO.ofExcept at parsed
  cases h : LaunchDescriptor.NamedCapacity.interpret call.request.descriptor <;> rw [h] at parsed <;> cases parsed
  obtain ⟨⟨_, _, joinedBundle⟩, _, got, ok⟩ := EST.bind_ok.mp ok
  dsimp only at ok
  cases outputRead : NativeResult.evidenceOf joinedBundle <;> rw [outputRead] at ok
  case none => cases ok
  dsimp only at ok
  split at ok
  case isFalse =>
    obtain ⟨_, _, impossible, _⟩ := EST.bind_ok.mp ok
    cases impossible
  cases ok
  unfold joined at got
  obtain ⟨receipt, a, read, got⟩ := EST.bind_ok.mp got
  dsimp only at got
  cases check : checkRetired ⟨id, call, receipt.target.assignment⟩ boundary receipt <;> rw [check] at got
  case none => cases got
  rename_i checked
  unfold checkRetired at check
  split at check
  case isFalse => cases check
  rename_i same
  cases check
  obtain ⟨_, _, recovered, got⟩ := EST.bind_ok.mp got
  cases got
  unfold recoverChecked at recovered
  split at recovered
  case isFalse =>
    obtain ⟨_, _, impossible, _⟩ := EST.bind_ok.mp recovered
    cases impossible
  cases has : boundary.recoverResult <;> rw [has] at recovered
  case none => cases recovered
  rename_i recover
  obtain ⟨_, b, pinned, recovered⟩ := EST.bind_ok.mp recovered
  obtain ⟨_ | bundle, _, fetched, recovered⟩ := EST.bind_ok.mp recovered <;> cases recovered
  exact ⟨receipt, recover, _, a, b, read, same.1, rfl, same.2, rfl, pinned, fetched⟩

private theorem guarded {key : String} {act : IO Unit} {before after : World}
    (ok : registry.withRetained key retained (do ledger.verify; act) before = .ok () after) :
    retained.handle.key = key ∧ Retention.GuardedBy registry key retained
      (fun a b => ∃ c, ledger.verify a = .ok () c ∧ act c = .ok () b) before after := by
  obtain ⟨same, lock, start, a, b, c, d, e, f, g, binding,
    valid, opened, enter, read, identity, active, roots, table, live, ran, leave⟩ :=
    Retention.Registry.withRetained_guarded ok
  obtain ⟨_, _, verify, done⟩ := EST.bind_ok.mp ran
  exact ⟨same, lock, start, a, b, c, d, e, f, g, binding,
    valid, opened, enter, read, identity, active, roots, table, live, ⟨_, verify, done⟩, leave⟩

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
            (fun a b => ∃ c, ledger.verify a = .ok () c ∧
              OutputRoot.release directory identity output.outputName output.outputPath registry.client c =
                .ok () b) prepared z)) := by
  unfold retain retainVia at ok
  obtain ⟨⟨identity, assignment, output⟩, u, selected, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨random, v, generated, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨⟨root, evidence⟩, w, captured, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨_, x, verified, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨present, y, checked, ok⟩ := EST.bind_ok.mp ok
  refine ⟨identity, assignment, output, u, random, v, root, evidence, w, x, y, ?_⟩
  cases present
  · simp only [Bool.false_eq_true, ↓reduceIte] at ok
    obtain ⟨prior, a, found, ok⟩ := EST.bind_ok.mp ok
    cases prior
    · cases ok
    rename_i bytes
    obtain ⟨matched, b, valid, ok⟩ := EST.bind_ok.mp ok
    split at ok
    case isFalse => cases ok
    rename_i combined
    obtain ⟨reply, z, observed, ok⟩ := EST.bind_ok.mp ok
    cases reply <;> try cases ok
    obtain ⟨_, _, last, done⟩ := EST.bind_ok.mp ok
    cases done
    obtain ⟨agreed, rfl⟩ := Bool.and_eq_true_iff.mp combined
    refine ⟨z, selected, generated, captured, verified, last, .inl
      ⟨checked, bytes, a, b, found, ?_, valid, observed⟩⟩
    rintro r rfl
    exact eq_of_beq agreed
  · simp only [↓reduceIte] at ok
    cases reference with
    | none =>
      obtain ⟨_, prepared, installed, ok⟩ := EST.bind_ok.mp ok
      obtain ⟨_, z, held, ok⟩ := EST.bind_ok.mp ok
      obtain ⟨_, _, last, done⟩ := EST.bind_ok.mp ok
      cases done
      exact ⟨z, selected, generated, captured, verified, last, .inr
        ⟨checked, prepared, .inl ⟨rfl, installed⟩, guarded held⟩⟩
    | some bytes =>
      obtain ⟨matched, a, valid, ok⟩ := EST.bind_ok.mp ok
      cases matched
      · cases ok
      obtain ⟨reply, prepared, resumed, ok⟩ := EST.bind_ok.mp ok
      cases reply <;> try cases ok
      obtain ⟨_, _, pureLive, ok⟩ := EST.bind_ok.mp ok
      cases pureLive
      obtain ⟨_, z, held, ok⟩ := EST.bind_ok.mp ok
      obtain ⟨_, _, last, done⟩ := EST.bind_ok.mp ok
      cases done
      exact ⟨z, selected, generated, captured, verified, last, .inr
        ⟨checked, prepared, .inr ⟨bytes, a, rfl, valid, resumed⟩, guarded held⟩⟩

end Hydra.Controller.NamedRetention
