module

public import HydraNixExecutionLaws.NixExecutionBoundary.Positive
public import HydraWorkerLaws.ExecutionAuthority.CompletionSession
public import HydraWorkerServer.Grpc
import HydraFoundationProof.WP
public import HydraWorkerServerLaws.Grpc
import all HydraNixExecutionLaws.NixExecutionBoundary.Positive
import all HydraWorkerLaws.ExecutionAuthority.CompletionSession
import all HydraWorkerServer.Grpc
import all HydraWorkerServerLaws.Grpc

namespace Hydra.Agent.NixExecutionBoundary

open Hydra.Completion Hydra.Agent.ExecutionAuthority Hydra.Agent.Recovery
open Hydra.Agent.Control (DispatchHandle Evidence)
open Hydra.Agent.Grpc (InterpretedCompletion interpreted_completion)
open CompletionHistory Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Native" => Worker UInt64 UInt64 String Store.Realization.Bundle (Evidenced.Decision ByteArray)
local notation "Reader" => Key → IO (Evidenced.Observation ByteArray)

variable {worker : Native} {h : DispatchHandle} {echo : Evidence} {s t : Token}
    {nix : System.FilePath} {read : Reader}

open Hydra.Agent.Grpc (interpret completeEvidenced)

/-- A terminal read binds the replay reply to the full original dispatch,
the named evidence and the actual end of that read. This assumes a
successful round trip only for the one receipt under consideration. -/
public theorem replay_iff {receipt : NativeResult.Receipt h} {other : DispatchHandle} {finish : Token}
    (decoded : NativeResult.read h receipt.encode = some receipt)
    (seen : read other.key s = .ok (.terminal (.succeeded receipt.encode)) t) :
    InterpretedCompletion worker read nix other echo .alreadyCommitted s finish ↔
      other = h ∧ echo = receipt.result.evidence ∧ finish = t := by
  constructor
  · intro returned
    obtain ⟨got, same, branch⟩ := interpreted_completion returned (.inr rfl)
    rcases branch with ⟨_, historical, checked⟩ | ⟨history, _, observed, allowed, _⟩
    · have henc : receipt.encode = got.encode :=
        Evidenced.Decision.succeeded.inj (Evidenced.Observation.terminal.inj
          (EST.Out.ok.inj (seen.symm.trans historical)).1)
      rw [← henc] at checked
      obtain ⟨binding, result⟩ := Hydra.Agent.Grpc.Completion.read_unique checked decoded
      have hfin : t = finish := (EST.Out.ok.inj (seen.symm.trans historical)).2
      exact ⟨binding, same.symm.trans (congrArg NativeResult.Result.evidence result), hfin.symm⟩
    · rw [seen] at observed
      cases observed
      rcases allowed with impossible | impossible | impossible <;> cases impossible
  · rintro ⟨rfl, rfl, rfl⟩
    simp only [InterpretedCompletion, Hydra.Agent.Grpc.interpret]
    rw [map_eq_pure_bind, EIO.bind_of_ok _ (show Hydra.Agent.Grpc.completeEvidenced worker read nix other
        receipt.result.evidence .exact s = .ok (.decided .alreadyCommitted) finish from ?_)]
    · exact Triple.ok_of (Triple.pure _ fun _ h => by subst h; exact ⟨rfl, rfl⟩)
    unfold Hydra.Agent.Grpc.completeEvidenced
    rw [EIO.bind_of_ok _ seen]
    simp only [decoded, ↓reduceIte]
    exact Triple.ok_of (Triple.pure _ fun _ h => by subst h; exact ⟨rfl, rfl⟩)

/-- From the writer's interpreted request through a later historical
replay. The authority must explain this invocation's grant, guard and
later read in one history. The read immediately before the taskless
observation is supplied separately. Only the replay equivalence needs
the codec premise. A reply can be lost after the writer returns.
Physical origin, current store contents and settlement remain separate. -/
public theorem taskless_replay {config : Configuration} {resolve : String → IO NixSelection}
    {protect : Bool} {adapter : ManagedExecution UInt64 UInt64 String Store.Realization.Bundle}
    {launches : Recovery.Journal UInt64 UInt64 String} {journal : ManagedJournal UInt64 UInt64 String}
    {store : EvidenceStore UInt64 UInt64 String ByteArray} {cut : Ledger}
    {a b c d u e f : Token} {answer : Evidenced.Observation ByteArray}
    (opened : openExecution config resolve protect a = .ok adapter b)
    (route : worker.RetirementRoute launches journal adapter)
    (uses : worker.UsesExecutionAt h store.execution)
    (issued : store.dispatch h.key c = .ok (some h.dispatch) d)
    (pending : store.read h.key s = .ok .pending u)
    (empty : Taskless worker h u)
    (committed : InterpretedCompletion worker store.read nix h echo .committed s t)
    (later : store.read h.key e = .ok answer f)
    (project : ∀ phase bundle v (receipt : NativeResult.Receipt h) w,
      worker.observe h u = .ok (some ⟨phase, some (.ok bundle)⟩) v →
      NativeResult.capture nix h echo bundle v = .ok (some receipt) w →
      Explains store h receipt.encode .committed answer c d w t e f cut) :
    ∃ (receipt : NativeResult.Receipt h), ∃ phase bundle z y v w,
      receipt.result.evidence = echo ∧
      worker.observe h u = .ok (some ⟨phase, some (.ok bundle)⟩) v ∧ worker.AtSample h u z y ∧
      Readback config resolve protect b journal h (adapter.identity h) bundle y v ∧
      NativeResult.capture nix h echo bundle v = .ok (some receipt) w ∧
      store.resolve h.key h.dispatch.claimant h.dispatch.assignment
        (.succeeded receipt.encode) w = .ok .committed t ∧
      completed cut h.key = some (.completed h (.succeeded receipt.encode)) ∧
      answer = .terminal (.succeeded receipt.encode) ∧
      (NativeResult.read h receipt.encode = some receipt →
        ∀ (replacement : Native) bin (other : DispatchHandle) evidence finish, other.key = h.key →
          (InterpretedCompletion replacement store.read bin other evidence .alreadyCommitted e finish ↔
            other = h ∧ evidence = echo ∧ finish = f)) := by
  obtain ⟨receipt, same, branch⟩ := interpreted_completion committed (.inl rfl)
  rcases branch with ⟨impossible, _⟩ | ⟨_, _, seen, _, phase, bundle, v, w, obs, _, _, capture, guard⟩
  · cases impossible
  rw [pending] at seen
  cases seen
  obtain ⟨z, y, sample, got⟩ := Hydra.Agent.NixExecutionBoundary.recovered empty obs
  have saved := Hydra.Agent.NixExecutionBoundary.readback opened route got
  have resolved := guard.call_at uses
  obtain ⟨_, _, dispatch, steps, accepted, suffix, atRead⟩ :=
    project phase bundle v receipt w obs capture issued resolved later
  obtain ⟨session, retained, _⟩ := confirmed dispatch steps (.inl accepted) suffix
  have terminal := atRead.symm.trans retained
  refine ⟨receipt, phase, bundle, z, y, v, w, same, obs, sample, saved, capture, resolved,
    session, terminal, ?_⟩
  intro decoded replacement bin other evidence finish key
  subst answer
  rw [retained] at later
  rw [← key] at later
  exact same ▸ replay_iff decoded later

/-- The terminal reader alone cannot identify which grant wrote the
receipt. A successor can commit bytes that decode under the old grant.
Replaying through the reader then succeeds while the old guard is stale. -/
public theorem replay_after_takeover (descriptor : String)
    (receipt : NativeResult.Receipt ⟨⟨42, 1⟩, ⟨7, 8, 0, descriptor⟩⟩)
    (decoded : NativeResult.read _ receipt.encode = some receipt)
    (replacement : Native) (bin : System.FilePath) (start : Token) :
    let h : DispatchHandle := ⟨⟨42, 1⟩, ⟨7, 8, 0, descriptor⟩⟩
    let issued := (((Evidenced.State.empty : Ledger).reserve h.key).grant h.key 7
      ⟨8, none, descriptor⟩).2
    let next := (issued.grant h.key 9 ⟨8, some 0, descriptor⟩).2
    let written := next.resolve h.key 8 1 (.succeeded receipt.encode)
    issued.authority.pendingDispatch h.key = some h.dispatch ∧ written.1 = .committed ∧
      (written.2.resolve h.key 8 0 (.succeeded receipt.encode)).1 = .stale ∧
      InterpretedCompletion replacement (fun k => pure (written.2.read k)) bin h
        receipt.result.evidence .alreadyCommitted start start := by
  intro h issued next written
  refine ⟨rfl, rfl, rfl, ?_⟩
  exact (replay_iff decoded (Triple.ok_of (Triple.pure _ fun _ hs => by
    subst hs; exact ⟨rfl, rfl⟩))).mpr ⟨rfl, rfl, rfl⟩

/-- A managed Observe served after an ordinary miss returns the named
output of the retained transcript. The configured winner and journal
callbacks must still account for these reads in one protected history. -/
public theorem retired_observation {serving : Worker UInt64 UInt64 String Store.Realization.Bundle}
    {config : Configuration} {resolve : String → IO NixSelection} {protect : Bool}
    {adapter : ManagedExecution UInt64 UInt64 String Store.Realization.Bundle}
    {launches : Recovery.Journal UInt64 UInt64 String} {journal : ManagedJournal UInt64 UInt64 String}
    {winner : String → Key → IO (Option (GrantRecovery.Dispatch UInt64 UInt64 String))}
    {a b u : Token} {scope : String} {snap : Control.Snapshot}
    (opened : openExecution config resolve protect a = .ok adapter b)
    (route : serving.RetirementRoute launches journal adapter)
    (fresh : FreshAttachment serving h)
    (miss : Hydra.Agent.Grpc.ordinaryControl serving ⟨h, .observe⟩ s = .ok (.observation none) u)
    (hit : Hydra.Agent.Grpc.managedControl serving winner scope ⟨h, .observe⟩ s =
      .ok (.observation (some snap)) t) :
    ∃ ev bundle v w x z ref y,
      snap = ⟨.quiescent, some (.ok ev)⟩ ∧
      serving.observeRetired (winner scope) h u = .ok (some ⟨.quiescent, some (.ok bundle)⟩) t ∧
      FallbackSample serving h u v z y ∧
      winner scope h.key v = .ok (some h.dispatch) w ∧
      launches.read h.key h.dispatch w = .ok .retiredClaimed x ∧
      journal.read h.key h.dispatch x = .ok (some ⟨adapter.identity h, some ref⟩) z ∧
      Readback config resolve protect b journal h (adapter.identity h) bundle y t ∧
      bundle.derivationPath = ev.derivationPath ∧
      bundle.outputs.toList = [(ev.outputName, ev.outputPath)] := by
  obtain ⟨⟨phase, reply⟩, bundle, ev, observed, same, evidence, rfl⟩ :=
    Hydra.Agent.Grpc.managed_after_miss miss hit
  dsimp only at same
  subst reply
  obtain ⟨rfl, v, w, x, z, ref, y, sample, won, retired, permission, checked⟩ :=
    retired_readback opened route fresh observed
  exact ⟨ev, bundle, v, w, x, z, ref, y, rfl, observed, sample, won, retired, permission, checked,
    NativeResult.evidenceOf_exact evidence⟩

end Hydra.Agent.NixExecutionBoundary
