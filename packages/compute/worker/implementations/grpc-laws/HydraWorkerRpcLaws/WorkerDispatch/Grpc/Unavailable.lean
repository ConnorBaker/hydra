module

public import HydraWorkerRpcLaws.WorkerDispatch.Grpc.CompletionRecovery
import all HydraWorkerRpc.Grpc
import all HydraWorkerRpc.WorkerDispatch.Grpc
import all HydraWorkerRpcLaws.WorkerDispatch.Grpc.Refusal
import all HydraWorkerRpcLaws.WorkerDispatch.Grpc.Reply
import all HydraWorkerRpcLaws.WorkerDispatch.Grpc.Completion
import all HydraWorkerRpcLaws.WorkerDispatch.Grpc.CompletionRecovery
import all HydraWorkerServer.Grpc
import all HydraWorkerServerLaws.Grpc
import HydraFoundationProof.WP

/-! An outer peer can return an unavailable status even after the mounted
worker has produced a commit. The caller sees no checked observation. -/

namespace Hydra.Controller.WorkerDispatch.Client.Completion.Unavailable

open Hydra.Agent Hydra.Completion
open Hydra.Protocol.AuthorityCall (answered_iff)
open Hydra.Agent.Control (DispatchHandle Evidence Reply)
open Hydra.Agent.Grpc (Request)
open Hydra.Agent.ExecutionAuthority.CompletionHistory
open Hydra.Agent.Grpc (encodeRequest serviceName methodName)
open Hydra.WP Std.WP

private theorem eio_bind_ok {α β : Type} {x : IO α} {f : α → IO β}
    {b : β} {s t : ST.Internal.Void IO.RealWorld} (ok : (x >>= f) s = .ok b t) :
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

private theorem eio_pure_ok {α : Type} {a b : α} {s t : ST.Internal.Void IO.RealWorld}
    (ok : (pure a : IO α) s = .ok b t) : a = b ∧ s = t :=
  Triple.of_ok ok (Triple.pure a fun _ hs hr ht => ⟨hr, hs.symm.trans ht⟩)

private theorem baseio_pure {α : Type} (a : α) (s : ST.Internal.Void IO.RealWorld) :
    (pure a : BaseIO α) s = .mk a s :=
  Triple.BaseIO_of (Triple.pure a fun _ hs => by subst hs; exact ⟨rfl, rfl⟩)

private theorem eio_pure {α : Type} (a : α) (s : ST.Internal.Void IO.RealWorld) :
    (pure a : IO α) s = .ok a s :=
  Triple.ok_of (Triple.pure a fun _ hs => by subst hs; exact ⟨rfl, rfl⟩)

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Call" => String → String → ByteArray → IO _root_.Grpc.CallResult
local notation "Authority" => ReservedEvidenceStore UInt64 UInt64 String ByteArray

variable {mode later : NativeResult.DescriptorMode} {l retry : Listener}
  {h : DispatchHandle} {e : Evidence} {scope : String}
  {s t a b x y : Token} {call : Call} {reply : Reply}

/-- Replace the final response at an HTTP/2 peer. At half-close,
optionally run and record the whole mounted callback before returning
the same trailers-only failure. -/
public def peer (server : _root_.Grpc.Server) (forward : Bool)
    (record : H2.StreamResponse → IO Unit) : H2.StreamHandler :=
  fun stream headers wire closed sent => do
    unless closed do return { finished := false }
    if forward then
      let original ← server.handlerFor none false stream headers wire true sent
      record original
    return { headers := _root_.Grpc.Metadata.trailersOnly (.unavailable "completion interrupted") }

/-- On the intercepted stream the caller receives a status, distinct
from both worker refusal classes and any checked completion. -/
public theorem unobserved {response : _root_.Grpc.CallResult}
    (codec : Refusal.RoundTrip ⟨h, .complete e⟩ scope)
    (called : call serviceName methodName (encodeRequest ⟨h, .complete e⟩ scope) a =
      .ok response b)
    (status : response.status.code = .unavailable) :
    (viaGrpc call scope).send h (.complete e) a =
      ⟨.error (.unobserved (IO.userError s!"gRPC worker call failed: {response.status.message}")), b⟩ := by
  unfold Refusal.RoundTrip at codec
  simp only [viaGrpc, Refusal.base_bind, Agent.Grpc.callVia, codec, ↓reduceIte,
    Refusal.caught_bind, called, status]
  obtain ⟨⟨code, _, _⟩, _, _, _⟩ := response
  change code = .unavailable at status
  subst code
  rw [ite_eq_right (by decide), eio_pure]
  exact baseio_pure _ _

/-- Before dispatch, neither the mounted handler nor recorder runs. -/
public theorem before (server : _root_.Grpc.Server) (record : H2.StreamResponse → IO Unit)
    (stream : UInt32) (headers : Array Hpack.HeaderField) (wire : ByteArray) :
    peer server false record stream headers wire true false s =
      .ok { headers := _root_.Grpc.Metadata.trailersOnly (.unavailable "completion interrupted") } s := by
  unfold peer
  simp only [↓reduceIte, Bool.false_eq_true]
  exact eio_pure _ s

/-- At the later cut the same wire response follows a recorded original
emission. Require the actual decoded request and encoded answer at those
codec boundaries to identify this invocation. -/
public theorem after {server : _root_.Grpc.Server} {stream : UInt32} {wire : ByteArray}
    {headers : Array Hpack.HeaderField} {record : H2.StreamResponse → IO Unit}
    {outer : H2.StreamResponse}
    (mounted : l.Mounted mode server)
    (path : Transport.Grpc.Routes.requestPath headers = "/hydra.worker.v1.RealizationWorker/Control")
    (served : peer server true record stream headers wire true false s = .ok outer t)
    (checked : ∀ response u, server.handlerFor none false stream headers wire true false s = .ok response u →
      record response u = .ok () t →
      response.trailers = _root_.Grpc.Metadata.statusHeaders .ok ∧
      ∀ input output entered exited reqAlg respAlg status,
        _root_.Grpc.Message.decodeAllIO (Bytes.Slice.ofByteArray wire) true reqAlg server.maxMsgSize
          s = .ok (.ok #[input]) entered →
        l.runIn mode input entered = .ok (output, status) exited → status.code = .ok →
        _root_.Grpc.Message.encodeIO output respAlg exited = .ok response.body u →
        input = encodeRequest ⟨h, .complete e⟩ scope ∧
        Accepts scope (.completion (.decided .committed)) ⟨h, .complete e⟩ output) :
    outer = { headers := _root_.Grpc.Metadata.trailersOnly (.unavailable "completion interrupted") } ∧
    ∃ entered exited body status,
      l.runIn mode (encodeRequest ⟨h, .complete e⟩ scope) entered = .ok (body, status) exited ∧
      status.code = .ok ∧
      Accepts scope (.completion (.decided .committed)) ⟨h, .complete e⟩ body := by
  unfold peer at served
  simp only [↓reduceIte] at served
  obtain ⟨res, u, ran, rest⟩ := eio_bind_ok served
  obtain ⟨_, _, recorded, ret⟩ := eio_bind_ok rest
  obtain ⟨heq, rfl⟩ := eio_pure_ok ret
  cases heq
  obtain ⟨ok, matchCodec⟩ := checked res u ran recorded
  obtain ⟨input, output, status, entered, exited, ra, wa, decoded, original, good, encoded, _⟩ :=
    mounted.callback path ran ok
  obtain ⟨rfl, recognized⟩ := matchCodec _ _ _ _ _ _ _ decoded original good encoded
  exact ⟨rfl, entered, exited, output, status, original, good, recognized⟩

/-- An actual returned unavailable status cannot be paired with the
intercepted successful interpreter call. The identical submission gets
its only answer at a separately paired retry, under the original lookup,
guard and protected history assumptions. -/
public theorem recovered {store : Authority} {g : Grant}
    {proposal : GrantProposal.Call UInt64 UInt64 String} {i j : Token}
    {lookup cut : Ledger} {again : Call} {m n : Token}
    {response : _root_.Grpc.CallResult}
    (called : call serviceName methodName (encodeRequest ⟨g.handle, .complete e⟩ scope) a =
      .ok response b)
    (unavailable : response.status.code = .unavailable)
    (recovered : recover store proposal i = .ok (.granted g) j)
    (reachable : Relation.ReflTransGen Step Evidenced.State.empty lookup)
    (reflects : ∀ answer, store.lookupGrantReceipt proposal.key proposal.operation proposal.request i =
      .ok answer j → lookup.authority.lookupGrantReceipt proposal.key proposal.operation proposal.request = answer)
    (uses : l.worker.UsesExecutionAt g.handle store.execution)
    (codec : Refusal.RoundTrip ⟨g.handle, .complete e⟩ scope)
    (first : ∃ body status, l.runIn mode (encodeRequest ⟨g.handle, .complete e⟩ scope) s =
      .ok (body, status) t ∧ status.code = .ok ∧
      Accepts scope (.completion (.decided .committed)) ⟨g.handle, .complete e⟩ body)
    (nonempty : scope.isEmpty = false)
    (pinnedStore : store.lineage.map (·.identity) = l.worker.ledgerIdentity)
    (samePin : l.worker.ledgerIdentity = retry.worker.ledgerIdentity)
    (paired : Paired retry again ⟨g.handle, .complete e⟩ scope m n x y later)
    (received : (viaGrpc again scope).send g.handle (.complete e) m = ⟨.ok reply, n⟩)
    (aligned : ∀ (receipt : NativeResult.Receipt g.handle mode) v u,
      store.resolve g.handle.key g.handle.dispatch.claimant g.handle.dispatch.assignment
        (.succeeded receipt.encode) v = .ok .committed t →
      Permitted retry scope g.handle x u →
      ∃ before : Ledger,
        let guard := before.resolve g.handle.key g.handle.dispatch.claimant
          g.handle.dispatch.assignment (.succeeded receipt.encode)
        Relation.ReflTransGen Step lookup before ∧ guard.1 = .committed ∧
        Relation.ReflTransGen Step guard.2 cut ∧
        ∃ z, retry.read g.handle.key u = .ok (cut.read g.handle.key) z) :
    let q : Request := ⟨g.handle, .complete e⟩
    (viaGrpc call scope).send g.handle (.complete e) a =
      ⟨.error (.unobserved (IO.userError s!"gRPC worker call failed: {response.status.message}")), b⟩ ∧
    ¬ Paired l call q scope a b s t mode ∧
    (∀ (replacement : Authority) p r,
      replacement.lookupGrantReceipt proposal.key proposal.operation proposal.request p =
        .ok (cut.authority.lookupGrantReceipt proposal.key proposal.operation proposal.request) r →
      recover replacement proposal p = .ok (.granted g) r) ∧
    ∃ receipt : NativeResult.Receipt g.handle mode, ∃ v u,
      store.resolve g.handle.key g.handle.dispatch.claimant g.handle.dispatch.assignment
        (.succeeded receipt.encode) v = .ok .committed t ∧
      completed cut g.handle.key = some (.completed g.handle (.succeeded receipt.encode)) ∧
      retry.read g.handle.key u = .ok (.terminal (.succeeded receipt.encode)) y ∧
      (Hydra.Protocol.AuthorityCall.caller q (fun answer =>
        (viaGrpc again scope).send q.handle q.command m = ⟨.ok answer, n⟩ ∧
        answer = .completion (terminalReply g.handle e receipt.encode later))).MTr .ready
          [.call q, .cut q, .call q, .response q reply] (.answered reply) := by
  have notPaired : ¬ Paired l call ⟨g.handle, .complete e⟩ scope a b s t mode := by
    intro proposed
    obtain ⟨status, ran, same⟩ := proposed response called
    obtain ⟨_, _, served, ok, _⟩ := first
    cases ran.symm.trans served
    rw [ok, unavailable] at same
    contradiction
  obtain ⟨receipt, _, _, v, u, _, _, _, _, _, guard, _, lookupAgain, done, _, read, projected⟩ :=
    Paired.recovered_retry recovered reachable reflects uses codec first nonempty pinnedStore samePin
      rfl paired received aligned
  have checked := (answered_iff.mp (projected (.request ⟨g.handle, .complete e⟩))).2
  refine ⟨unobserved codec called unavailable, notPaired, lookupAgain, receipt, v, u, guard, done, read, ?_⟩
  exact .stepL ⟨.request, rfl⟩ (.stepL ⟨.transportCut, rfl⟩
    (.stepL ⟨.retry, rfl⟩ (.stepL ⟨.response reply ⟨received, checked.2⟩, rfl⟩ .refl)))

end Hydra.Controller.WorkerDispatch.Client.Completion.Unavailable
