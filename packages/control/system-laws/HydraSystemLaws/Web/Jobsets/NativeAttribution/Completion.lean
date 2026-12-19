module

public import HydraWorkerLaws.ExecutionAuthority.CompletionSession
public import HydraWorkerServer.Grpc
public import HydraSystemLaws.Web.Jobsets.NativeAttribution.Display
public import HydraSystemLaws.Delivery.NativePublication
public import HydraWorkerServerLaws.Grpc
import all HydraWeb.Jobsets.Remote
import all HydraWeb.Jobsets.NativeWorker
import all HydraNixExecution.NativeResult

/-! Compare the native completion handler and a dynamic gateway read.
Each adapter projects its own call into a decision history. A shared cut
links the projections without assuming equality of the result bytes. -/


namespace Hydra.Web.Jobsets.NativeAttribution

open Hydra.Agent Hydra.Completion Hydra.Controller NativeWorker
open Hydra.Agent.ExecutionAuthority (Worker)
open Hydra.Agent.ExecutionAuthority.CompletionHistory
open Hydra.Agent.Grpc (InterpretedCompletion interpreted_completion)
open NativePublication

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Native" => Worker UInt64 UInt64 String Store.Realization.Bundle (Evidenced.Decision ByteArray)
local notation "Reader" => Key → IO (Evidenced.Observation ByteArray)


/-- Locate the worker's guard in a history that issued the entire dispatch,
including its operation and descriptor. The common cut may follow more
ledger transitions. No gateway read enters this premise. -/
public def WriterProjection (cut : Ledger) (writer : Native) (reader : Reader)
    (nix : System.FilePath) (h : NativeResult.Dispatch) (echo : Control.Evidence)
    (a b : Token) : Prop :=
  ∀ receipt history u phase bundle v w,
    reader h.key a = .ok history u →
    (history = .unknown ∨ history = .pending ∨ history = .terminal .cancelled) →
    writer.observe h u = .ok (some ⟨phase, some (.ok bundle)⟩) v →
    NativeResult.capture nix h echo bundle v = .ok (some receipt) w →
    writer.Guard h (.succeeded receipt.encode) .committed w b →
    ∃ first prior : Ledger,
      let step := prior.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded receipt.encode)
      first.authority.pendingDispatch h.key = some h.dispatch ∧
      Relation.ReflTransGen Step first prior ∧ step.1 = .committed ∧
      Relation.ReflTransGen Step step.2 cut

/-- Locate the terminal read on the gateway's own store at or after the
cut. This premise receives only the key, without a worker receipt. -/
public def GatewayProjection (cut : Ledger) (pool : Pool) (intent : RealizationHandoff.SelectedIntent)
    (key : Key) (s : Token) : Prop :=
  ∀ store bytes evidence q assignment v w,
    WorkEvidence.decode intent s = .ok evidence q →
    Hydra.Web.Jobsets.NativeWorker.Pool.store pool = .inr store →
    store.authority key q = .ok (.terminal assignment .succeeded) v →
    store.read key v = .ok (.terminal (.succeeded bytes)) w →
    ∃ after : Ledger, Relation.ReflTransGen Step cut after ∧
      after.read key = .terminal (.succeeded bytes)

/-- A committed interpreter call and a path advertised for the same key
agree on the full dispatch and native result. The round trip concerns
only the receipt made by this call. The adapter still has to justify the
projections and the origin of the supplied intent and key. -/
public theorem advertised_commit
    {pool : Pool} {scope : DynamicScope} {service : RemoteService}
    {observed : Option RunObservation} {intent : RealizationHandoff.SelectedIntent}
    {build : Hydra.Jobset.Build} {info : Hydra.Jobset.Publication} {path : String}
    {writer : Native} {reader : Reader} {cut : Ledger}
    {nix : System.FilePath} {h : NativeResult.Dispatch} {echo : Control.Evidence} {a b s t : Token}
    (called : InterpretedCompletion writer reader nix h echo .committed a b)
    (worker : Hydra.Web.Jobsets.Stores.worker (RemoteService.stores service) = some pool.observer)
    (dynamic : (Hydra.Web.Jobsets.NativeWorker.Pool.config pool).dynamicScope = some scope)
    (read : RemoteService.readUnreserved service observed intent h.key s = .ok build t)
    (publication : build.publication = some info) (advertised : build.outputPath = some path)
    (roundtrip : ∀ receipt history u, reader h.key a = .ok history u →
      Agent.Grpc.Completion.Fresh writer nix h echo receipt .committed u b →
      NativeResult.read h receipt.encode = some receipt)
    (writes : WriterProjection cut writer reader nix h echo a b)
    (reads : GatewayProjection cut pool intent h.key s) :
    ∃ (receipt : NativeResult.Receipt h), ∃ history u store pub result current evidence q v w z,
      reader h.key a = .ok history u ∧
      Agent.Grpc.Completion.Fresh writer nix h echo receipt .committed u b ∧
      receipt.result.evidence = echo ∧
      completed cut h.key = some (.completed h (.succeeded receipt.encode)) ∧
      WorkEvidence.decode intent s = .ok evidence q ∧
      Hydra.Web.Jobsets.NativeWorker.Pool.store pool = .inr store ∧
      store.authority h.key q = .ok (.terminal h.dispatch.assignment .succeeded) v ∧
      store.read h.key v = .ok (.terminal (.succeeded receipt.encode)) w ∧
      store.lookupGrantReceipt h.key h.dispatch.operation
        ⟨h.dispatch.claimant, none, h.dispatch.descriptor⟩ w =
          .ok (some (.recorded (.granted h.dispatch.assignment))) z ∧
      NativeResult.read result.handle receipt.encode = some result.receipt ∧
      Hydra.Web.Jobsets.NativeWorker.Pool.publication pool = some pub ∧
      NativePublication.observe (Hydra.Web.Jobsets.NativeWorker.Publication.journal pub) (Hydra.Web.Jobsets.NativeWorker.Publication.destination pub) result z =
        .ok (some current) t ∧
      current.captured (Hydra.Web.Jobsets.NativeWorker.Publication.journal pub) z t ∧
      result.handle = h ∧ result.receipt.result = receipt.result ∧
      current.retained.observation.roots = #[receipt.result.artifact] ∧
      path = receipt.result.path ∧ path = echo.outputPath ∧ build.status = .succeeded := by
  obtain ⟨receipt, same, branch⟩ := interpreted_completion called (.inl rfl)
  rcases branch with ⟨bad, _⟩ | ⟨history, u, first, eligible, fresh⟩
  · cases bad
  obtain ⟨evidence, store, pub, result, current, assignment, bytes, _, q, v, w, z, checked, stores,
    pubs, authority, seen, lookup, now, root, dispatch, decoded, _, status, _, _, _, shown, _⟩ :=
    published worker dynamic read publication advertised
  have checkedWrite := fresh
  obtain ⟨phase, bundle, o, p, obs, _, _, capture, guard⟩ := checkedWrite
  obtain ⟨_, _, pending, prefixSteps, accepted, future⟩ :=
    writes receipt history u phase bundle o p first eligible obs capture guard
  obtain ⟨confirmedAt, atCut, _⟩ := confirmed pending prefixSteps (.inl accepted) future
  obtain ⟨_, steps, later⟩ := reads store bytes evidence q assignment v w checked stores authority seen
  have eq := (retained steps atCut).symm.trans later
  cases eq
  obtain ⟨handle, contents⟩ := Agent.Grpc.Completion.read_unique decoded (roundtrip receipt history u first fresh)
  refine ⟨receipt, history, u, store, pub, result, current, evidence, q, v, w, z, first, fresh, same,
    confirmedAt, checked, stores, ?_, seen, ?_, decoded, pubs, now, observe_exact now, handle, contents,
    by rw [root, contents], by rw [shown, contents], by rw [shown, contents, ← same]; rfl, status⟩
  · rw [← handle, dispatch]
    exact authority
  · rw [← handle, dispatch]
    exact lookup

end Hydra.Web.Jobsets.NativeAttribution
