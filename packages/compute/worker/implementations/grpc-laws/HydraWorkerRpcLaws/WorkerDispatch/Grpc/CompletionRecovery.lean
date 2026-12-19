module

public import HydraTransport.Grpc.Callback
public import HydraWorkerRpc.NamedAuthority.ManagedAdmission
public import HydraWorkerRpcLaws.WorkerDispatch.Grpc.Completion
public import HydraWorkerLaws.WorkerDispatch.RecoveredReport
public import HydraWorkerLaws.ExecutionAuthority.CompletionSession
public import HydraWorkerRpcLaws.NamedAuthority.ManagedAdmission
public import HydraTransportLaws.Grpc.Callback
import all HydraCompletionApi.Reserved
import all HydraSessions.AuthorityCall
import all HydraWorkerRpc.Grpc
import all HydraWorkerRpc.Grpc.RouteCheck
import all HydraWorkerRpc.NamedAuthority.ManagedAdmission
import all HydraWorkerRpc.WorkerDispatch.Grpc
import all HydraWorkerRpcLaws.Grpc.Routes
import all HydraWorkerRpcLaws.WorkerDispatch.Grpc.Refusal
import all HydraWorkerRpcLaws.WorkerDispatch.Grpc.Reply
import all HydraWorkerRpcLaws.WorkerDispatch.Grpc.Completion
import all HydraWorkerLaws.ExecutionAuthority.CompletionSession
import all HydraWorkerServer.Grpc
import all HydraWorkerServerLaws.Grpc
import all HydraTransport.Grpc.Callback
import all HydraTransport.Grpc.Routes
import all HydraTransport.Grpc
import HydraFoundationProof.WP

/-! Recover the original proposal across a missing response and a listener
replacement. A common reservation pin cannot substitute for the order
of effects in the protected grant and decision history. -/

namespace Hydra.Controller.WorkerDispatch.Client.Completion

open Hydra.Agent Hydra.Completion
open Hydra.Protocol.AuthorityCall (Answered Value answered_iff)
open Hydra.Agent.Control (DispatchHandle Evidence Reply)
open Hydra.Agent.Grpc (Request)
open Hydra.Agent.ExecutionAuthority.CompletionHistory
open Hydra.Agent.Grpc (encodeRequest)
open Hydra.WP Std.WP

private theorem eio_pure_ok {α : Type} {a b : α} {s t : ST.Internal.Void IO.RealWorld}
    (ok : (pure a : IO α) s = .ok b t) : a = b ∧ s = t :=
  Triple.of_ok ok (Triple.pure a fun _ hs hr ht => ⟨hr, hs.symm.trans ht⟩)

private theorem eio_pure {α : Type} (a : α) (s : ST.Internal.Void IO.RealWorld) :
    (pure a : IO α) s = .ok a s :=
  Triple.ok_of (Triple.pure a fun _ hs => by subst hs; exact ⟨rfl, rfl⟩)

private theorem baseio_pure {α : Type} (a : α) (s : ST.Internal.Void IO.RealWorld) :
    (pure a : BaseIO α) s = .mk a s :=
  Triple.BaseIO_of (Triple.pure a fun _ hs => by subst hs; exact ⟨rfl, rfl⟩)

private theorem st_bind {α β : Type} (x : BaseIO α) (f : α → BaseIO β)
    (s : ST.Internal.Void IO.RealWorld) :
    (x >>= f) s = f (x s).val (x s).state := by
  cases hx : x s with
  | mk a u =>
    cases hf : f a u with
    | mk b v =>
      apply Triple.BaseIO_of
      refine Triple.bind x f (fun a' u' => a' = a ∧ u' = u) ?_ ?_
      · refine Triple.intro fun s' hs' => ?_
        subst hs'; rw [BaseIO.wp_apply_eq, hx]; exact ⟨rfl, rfl⟩
      · intro a'
        refine Triple.intro fun u' ⟨ha, hu⟩ => ?_
        subst ha hu; rw [BaseIO.wp_apply_eq, hf]; exact ⟨rfl, rfl⟩

private theorem eio_throw_eq {α : Type} (e : IO.Error) (s : ST.Internal.Void IO.RealWorld) :
    (throw e : IO α) s = .error e s := by
  apply Triple.error_of (Triple.intro fun w hw => ?_)
  rw [hw]
  exact (Spec.throw_EIO (ε := IO.Error) (α := α) e (fun _ _ => False)
    (fun err u => err = e ∧ u = s)).le_wp s ⟨rfl, rfl⟩
open Hydra.Agent.ExecutionAuthority.CompletionHistory (grants confirmed_from_grant)

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Call" => String → String → ByteArray → IO _root_.Grpc.CallResult
local notation "Authority" => ReservedEvidenceStore UInt64 UInt64 String ByteArray

variable {mode later : NativeResult.DescriptorMode} {l retry : Listener}
  {h other : DispatchHandle} {e submitted : Evidence} {scope : String}
  {s t a b x y : Token} {call : Call} {reply : Reply}

/-- If the original encoding reads back, even another descriptor policy
can only recognize the original handle and evidence. Failure to recognize
the receipt is distinct from recognizing it and disputing the echo. -/
public theorem classify_retry {receipt : NativeResult.Receipt h mode}
    (codec : NativeResult.read h receipt.encode mode = some receipt)
    (echo : receipt.result.evidence = e) :
    terminalReply other submitted receipt.encode later =
      (if (NativeResult.read other receipt.encode later).isSome then
        .decided (if e = submitted then .alreadyCommitted else .conflict)
      else .unknown) ∧
    (other ≠ h → terminalReply other submitted receipt.encode later = .unknown) := by
  unfold terminalReply
  cases read : NativeResult.read other receipt.encode later with
  | none => exact ⟨rfl, fun _ => rfl⟩
  | some checked =>
    obtain ⟨same, result⟩ := Agent.Grpc.Completion.read_unique read codec
    exact ⟨by simp [result, echo], fun different => (different same).elim⟩

/-- A recovered dispatch submitted a commit at the installed listener.
No delivery of that emission is required. Place the grant lookup, the
actual guard and the replacement listener's read in one reachable
history. Every paired, delivered retry for the generation then finishes
at that read and reports the classification of the original guard bytes. -/
public theorem Paired.recovered_retry {store : Authority} {g : Grant}
    {proposal : GrantProposal.Call UInt64 UInt64 String} {i j : Token}
    {lookup cut : Ledger}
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
    (sameKey : other.key = g.handle.key)
    (paired : Paired retry call ⟨other, .complete submitted⟩ scope a b x y later)
    (received : (viaGrpc call scope).send other (.complete submitted) a = ⟨.ok reply, b⟩)
    (aligned : ∀ (receipt : NativeResult.Receipt g.handle mode) v u,
      store.resolve g.handle.key g.handle.dispatch.claimant g.handle.dispatch.assignment
        (.succeeded receipt.encode) v = .ok .committed t →
      Permitted retry scope other x u →
      ∃ before : Ledger,
        let guard := before.resolve g.handle.key g.handle.dispatch.claimant
          g.handle.dispatch.assignment (.succeeded receipt.encode)
        Relation.ReflTransGen Step lookup before ∧ guard.1 = .committed ∧
        Relation.ReflTransGen Step guard.2 cut ∧
        ∃ z, retry.read g.handle.key u = .ok (cut.read g.handle.key) z) :
    ∃ receipt : NativeResult.Receipt g.handle mode, ∃ id p v u,
      store.lineage.map (·.identity) = some id ∧
      l.route.read s = .ok (id, some scope) p ∧ retry.route.read x = .ok (id, some scope) u ∧
      (∃ history w, l.read g.handle.key p = .ok history w ∧
        Agent.Grpc.Completion.Fresh l.worker l.nix g.handle e receipt .committed w t) ∧
      receipt.result.evidence = e ∧
      store.resolve g.handle.key g.handle.dispatch.claimant g.handle.dispatch.assignment
        (.succeeded receipt.encode) v = .ok .committed t ∧
      cut.authority.grant proposal.key proposal.operation proposal.request =
        (.recorded (.granted g.handle.dispatch.assignment), cut.authority) ∧
      (∀ (replacement : Authority) m n,
        replacement.lookupGrantReceipt proposal.key proposal.operation proposal.request m =
          .ok (cut.authority.lookupGrantReceipt proposal.key proposal.operation proposal.request) n →
        recover replacement proposal m = .ok (.granted g) n) ∧
      completed cut g.handle.key = some (.completed g.handle (.succeeded receipt.encode)) ∧
      cut.resolve g.handle.key g.handle.dispatch.claimant g.handle.dispatch.assignment
        (.succeeded receipt.encode) = (.alreadyCommitted, cut) ∧
      retry.read other.key u = .ok (.terminal (.succeeded receipt.encode)) y ∧
      ∀ old : Value Request Reply,
        Answered (fun request response => request = ⟨other, .complete submitted⟩ ∧
          response = .completion (terminalReply other submitted receipt.encode later))
          ⟨other, .complete submitted⟩ old [reply] reply := by
  obtain ⟨⟨_, _, record, pending, prior⟩, replay⟩ := recovered_issue recovered reflects (grants reachable)
  obtain ⟨_, _, ran, ok, checked⟩ := first
  obtain ⟨p, actual, ⟨id, original, pin, _⟩, command, encoded⟩ := invoked nonempty codec ran ok
  have decoded := (checked_reply encoded).2
  unfold Accepts at checked decoded
  cases Except.ok.inj (checked.symm.trans decoded)
  obtain ⟨receipt, echo, historical | fresh⟩ :=
    Agent.Grpc.interpreted_completion command (.inl rfl)
  · cases historical.1
  obtain ⟨initial, w, seen, _, captured⟩ := fresh
  have capture := captured
  obtain ⟨_, _, _, v, _, _, _, _, guard⟩ := captured
  have resolved := guard.call_at uses
  obtain ⟨u, permitted, interpreted⟩ := paired.interpreted received nonempty
  obtain ⟨before, path, decision, suffix, z, read⟩ := aligned receipt v u resolved permitted
  obtain ⟨phase, terminal, unchanged⟩ :=
    confirmed_from_grant pending (prior.trans (grants path)) (.inl decision) suffix
  have history := (path.tail (.resolve before g.handle.key g.handle.dispatch.claimant
    g.handle.dispatch.assignment (.succeeded receipt.encode))).trans suffix
  rw [terminal, ← sameKey] at read
  obtain ⟨answer, rfl⟩ := (interpreted_terminal read).mp interpreted
  obtain ⟨second, replacement, pinned, _⟩ := permitted
  have same := Option.some.inj (pin.symm.trans (samePin.trans pinned))
  subst second
  have retainedGrant := GrantRecovery.State.records_survive_steps (prior.trans (grants history)) record
  have laterLookup := cut.authority.lookupGrantReceipt_recorded _ _ _ _ retainedGrant
  refine ⟨receipt, id, p, v, u, pinnedStore.trans pin, original, replacement,
    ⟨initial, w, seen, capture⟩, echo, resolved,
    replay _ (grants history), ?_,
    phase, unchanged, read, fun _ => answered_iff.mpr ⟨rfl, rfl, answer⟩⟩
  intro replacementStore m n observed
  rw [laterLookup] at observed
  obtain ⟨assignment, _, handle⟩ := (recover_iff ..).mp recovered
  exact (recover_iff ..).mpr ⟨_, observed, by rw [handle]⟩

open Hydra.Agent.Grpc (serviceName methodName)

private theorem viaGrpc_cut {cmd : Agent.Control.Command} {why : IO.Error}
    (codec : Refusal.RoundTrip ⟨h, cmd⟩ scope)
    (failed : call serviceName methodName (encodeRequest ⟨h, cmd⟩ scope) a = .error why b) :
    (viaGrpc call scope).send h cmd a = ⟨.error (.unobserved why), b⟩ := by
  unfold Refusal.RoundTrip at codec
  simp only [viaGrpc, Refusal.base_bind, Agent.Grpc.callVia, codec, ↓reduceIte, Refusal.caught_bind, failed]
  rw [eio_pure]
  exact baseio_pure _ _

private theorem Paired.masked_answer {cmd : Agent.Control.Command} {response : _root_.Grpc.CallResult} {why : IO.Error}
    {captured : IO.Ref (Option _root_.Grpc.CallResult)} {c d f : Token}
    (paired : Paired l call ⟨h, cmd⟩ scope a b s t mode)
    (returned : call serviceName methodName (encodeRequest ⟨h, cmd⟩ scope) a = .ok response b)
    (recorded : (captured.set (some response) : IO Unit) b = .ok () c)
    (retained : (captured.get : BaseIO _) c = ⟨some response, d⟩)
    (monitor : (captured.get >>= fun
      | some value => (viaGrpc (fun _ _ _ => pure value) scope).send h cmd
      | none => pure (.error (.unobserved why))) c =
      ⟨.ok reply, f⟩) :
    let interrupted := viaGrpc (fun service method bytes => do
      captured.set (some (← call service method bytes))
      throw why) scope
    interrupted.send h cmd a = ⟨.error (.unobserved why), c⟩ ∧
    Refusal.RoundTrip ⟨h, cmd⟩ scope ∧
    ∃ body status, l.runIn mode (encodeRequest ⟨h, cmd⟩ scope) s =
      .ok (body, status) t ∧ status.code = .ok ∧
      Accepts scope reply ⟨h, cmd⟩ body := by
  simp only [st_bind, retained] at monitor
  have codec := viaGrpc_request monitor
  obtain ⟨result, read, ok, accepted, _⟩ := viaGrpc_answered monitor
  change (pure response : IO _) d = .ok result f at read
  obtain ⟨hres, rfl⟩ := eio_pure_ok read
  cases hres
  obtain ⟨status, ran, same⟩ := paired _ returned
  refine ⟨viaGrpc_cut codec ?_, codec, _, _, ran, same.trans ok, accepted⟩
  apply Triple.error_of
  refine Triple.bind (call serviceName methodName (encodeRequest ⟨h, cmd⟩ scope)) _
    (fun r u => r = response ∧ u = b)
    (Triple.intro fun u hu => by rw [hu, EIO.wp_apply_eq, returned]; exact ⟨rfl, rfl⟩)
    fun r => Triple.intro fun u ⟨hr, hu⟩ => ?_
  rw [hr, hu]
  exact (Triple.bind (captured.set (some response) : IO Unit) (fun _ => throw why)
    (fun _ v => v = c)
    (Triple.intro fun v hv => by rw [← hv, EIO.wp_apply_eq, recorded])
    fun _ => Triple.intro fun v hv => by
      rw [hv]
      exact (Spec.throw_EIO (ε := IO.Error) why (fun _ _ => False)
        (fun err u' => err = why ∧ u' = c)).le_wp c ⟨rfl, rfl⟩).le_wp b rfl

/-- A monitor checks the response retained before the caller's transport
failure. Attribute the successful underlying invocation, never the error,
to this listener. This supplies the two initial emission premises for
`Paired.recovered_retry`. -/
public theorem Paired.masked_commit {response : _root_.Grpc.CallResult} {why : IO.Error}
    {captured : IO.Ref (Option _root_.Grpc.CallResult)} {c d f : Token}
    (paired : Paired l call ⟨h, .complete e⟩ scope a b s t mode)
    (returned : call serviceName methodName (encodeRequest ⟨h, .complete e⟩ scope) a = .ok response b)
    (recorded : (captured.set (some response) : IO Unit) b = .ok () c)
    (retained : (captured.get : BaseIO _) c = ⟨some response, d⟩)
    (monitor : (captured.get >>= fun
      | some value => (viaGrpc (fun _ _ _ => pure value) scope).send h (.complete e)
      | none => pure (.error (.unobserved why))) c =
      ⟨.ok (.completion (.decided .committed)), f⟩) :
    let interrupted := viaGrpc (fun service method bytes => do
      captured.set (some (← call service method bytes))
      throw why) scope
    interrupted.send h (.complete e) a = ⟨.error (.unobserved why), c⟩ ∧
    Refusal.RoundTrip ⟨h, .complete e⟩ scope ∧
    ∃ body status, l.runIn mode (encodeRequest ⟨h, .complete e⟩ scope) s =
      .ok (body, status) t ∧ status.code = .ok ∧
      Accepts scope (.completion (.decided .committed)) ⟨h, .complete e⟩ body :=
  paired.masked_answer returned recorded retained monitor

/-- The transport returned a response and a separate monitor decoded
the captured bytes before we attribute the hidden Start to a listener.
The monitor is evidence for the proof, unavailable to the caller. -/
public def MonitoredStart (l : Listener) (call : Call) (h : DispatchHandle) (scope : String)
    (why : IO.Error) (captured : IO.Ref (Option _root_.Grpc.CallResult)) (a c s t : Token) : Prop :=
  ∃ b response d f,
    Paired l call ⟨h, .start⟩ scope a b s t .named ∧
    call serviceName methodName (encodeRequest ⟨h, .start⟩ scope) a = .ok response b ∧
    (captured.set (some response) : IO Unit) b = .ok () c ∧
    (captured.get : BaseIO _) c = ⟨some response, d⟩ ∧
    (captured.get >>= fun
      | some value => (viaGrpc (fun _ _ _ => pure value) scope).send h .start
      | none => pure (.error (.unobserved why))) c = ⟨.ok (.start .started), f⟩

/-- Both clients return the same failure. Only the second call has a
paired, independently checked emission from the named worker. -/
public def StartCuts (call : Call) (h : DispatchHandle) (scope : String) (why : IO.Error)
    (captured : IO.Ref (Option _root_.Grpc.CallResult)) (a c : Token) : Prop :=
  let interrupted := viaGrpc (fun service method bytes => do
    captured.set (some (← call service method bytes))
    throw why) scope
  (viaGrpc (fun _ _ _ => throw why) scope).send h .start a = ⟨.error (.unobserved why), a⟩ ∧
    interrupted.send h .start a = ⟨.error (.unobserved why), c⟩

/-- Invert the masked named Start through the scoped method and its
interpreter. The error itself supplies no evidence that the handler ran. -/
public theorem MonitoredStart.started {why captured c}
    (seen : MonitoredStart l call h scope why captured a c s t)
    (nonempty : scope.isEmpty = false) :
    StartCuts call h scope why captured a c ∧
      ∃ u, Permitted l scope h s u ∧ l.worker.start h u = .ok .started t := by
  obtain ⟨_, _, _, _, paired, returned, recorded, retained, monitor⟩ := seen
  obtain ⟨lost, codec, _, _, ran, good, checked⟩ :=
    paired.masked_answer returned recorded retained monitor
  obtain ⟨u, actual, allowed, command, encoded⟩ := invoked nonempty codec ran good
  have decoded := (checked_reply encoded).2
  unfold Accepts at decoded checked
  cases Except.ok.inj (checked.symm.trans decoded)
  exact ⟨⟨viaGrpc_cut codec (eio_throw_eq why _), lost⟩, u, allowed, command.start (nix := l.nix) (read := l.read)⟩

/-- An exact retry after the masked response has its own route check.
An active cache answers from its own action, independently of whether
the first listener still holds its original task. -/
public theorem MonitoredStart.retried {why captured c} {again : Call} {z : Token}
    {result : WorkerExecution.StartResult}
    (seen : MonitoredStart l call h scope why captured a c s t)
    (nonempty : scope.isEmpty = false)
    (paired : Paired retry again ⟨h, .start⟩ scope c z x y .named)
    (heard : (viaGrpc again scope).send h .start c = ⟨.ok (.start result), z⟩) :
    let q : Request := ⟨h, .start⟩
    StartCuts call h scope why captured a c ∧
    (Hydra.Protocol.AuthorityCall.caller q (fun answer =>
      (viaGrpc again scope).send h .start c = ⟨.ok answer, z⟩)).MTr .ready
        [.call q, .cut q, .call q, .response q (.start result)] (.answered (.start result)) ∧
    ∃ u v, Permitted l scope h s u ∧ l.worker.start h u = .ok .started t ∧
      Permitted retry scope h x v ∧ retry.worker.start h v = .ok result y ∧
      ∀ present, retry.worker.StartRead h v .active → retry.worker.StartAction h v present →
        result = if present then .existing else .unavailable := by
  obtain ⟨cuts, u, first, started⟩ := seen.started nonempty
  obtain ⟨v, later, command⟩ := paired.interpreted heard nonempty
  have invoked := command.start (nix := retry.nix) (read := retry.read)
  refine ⟨cuts, ?_, u, v, first, started, later, invoked,
    fun _ => ExecutionAuthority.Worker.active_retry invoked⟩
  exact .stepL ⟨.request, rfl⟩ (.stepL ⟨.transportCut, rfl⟩
    (.stepL ⟨.retry, rfl⟩ (.stepL ⟨.response _ heard, rfl⟩ .refl)))

/-- The same caller failure can precede submission or follow a checked
commit. In the latter run, retry exactly this request after the protected
guard. Only the response from the retry appears in the caller trace. -/
public theorem Paired.interrupted_retry {store : Authority} {g : Grant}
    {proposal : GrantProposal.Call UInt64 UInt64 String} {i j : Token}
    {lookup cut : Ledger} {again : Call} {m n : Token}
    {response : _root_.Grpc.CallResult} {why : IO.Error}
    {captured : IO.Ref (Option _root_.Grpc.CallResult)} {c d f : Token}
    (recovered : recover store proposal i = .ok (.granted g) j)
    (reachable : Relation.ReflTransGen Step Evidenced.State.empty lookup)
    (reflects : ∀ answer, store.lookupGrantReceipt proposal.key proposal.operation proposal.request i =
      .ok answer j → lookup.authority.lookupGrantReceipt proposal.key proposal.operation proposal.request = answer)
    (uses : l.worker.UsesExecutionAt g.handle store.execution)
    (original : Paired l call ⟨g.handle, .complete e⟩ scope a b s t mode)
    (returned : call serviceName methodName (encodeRequest ⟨g.handle, .complete e⟩ scope) a =
      .ok response b)
    (recorded : (captured.set (some response) : IO Unit) b = .ok () c)
    (retained : (captured.get : BaseIO _) c = ⟨some response, d⟩)
    (monitor : (captured.get >>= fun
      | some value => (viaGrpc (fun _ _ _ => pure value) scope).send g.handle (.complete e)
      | none => pure (.error (.unobserved why))) c =
      ⟨.ok (.completion (.decided .committed)), f⟩)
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
    let interrupted := viaGrpc (fun service method bytes => do
      captured.set (some (← call service method bytes))
      throw why) scope
    (viaGrpc (fun _ _ _ => throw why) scope).send g.handle (.complete e) a =
      ⟨.error (.unobserved why), a⟩ ∧
    interrupted.send g.handle (.complete e) a = ⟨.error (.unobserved why), c⟩ ∧
    ∃ receipt : NativeResult.Receipt g.handle mode, ∃ v u,
      store.resolve g.handle.key g.handle.dispatch.claimant g.handle.dispatch.assignment
        (.succeeded receipt.encode) v = .ok .committed t ∧
      completed cut g.handle.key = some (.completed g.handle (.succeeded receipt.encode)) ∧
      retry.read g.handle.key u = .ok (.terminal (.succeeded receipt.encode)) y ∧
      (Hydra.Protocol.AuthorityCall.caller q (fun answer =>
        (viaGrpc again scope).send q.handle q.command m = ⟨.ok answer, n⟩ ∧
        answer = .completion (terminalReply g.handle e receipt.encode later))).MTr .ready
          [.call q, .cut q, .call q, .response q reply] (.answered reply) := by
  obtain ⟨lost, codec, first⟩ := original.masked_commit returned recorded retained monitor
  obtain ⟨receipt, _, _, v, u, _, _, _, _, _, guard, _, _, done, _, read, projected⟩ :=
    recovered_retry recovered reachable reflects uses codec first nonempty pinnedStore samePin
      rfl paired received aligned
  have checked := (answered_iff.mp (projected (.request ⟨g.handle, .complete e⟩))).2
  refine ⟨viaGrpc_cut codec (eio_throw_eq why _), lost, receipt, v, u, guard, done, read, ?_⟩
  exact .stepL ⟨.request, rfl⟩ (.stepL ⟨.transportCut, rfl⟩
    (.stepL ⟨.retry, rfl⟩ (.stepL ⟨.response reply ⟨received, checked.2⟩, rfl⟩ .refl)))

open Hydra.Transport.Grpc (oneRequest oneRequest_ok)
open Hydra.Transport.Grpc.Routes (lookup requestPath)

/-- The final server dispatches the entire Control batch through this
evidenced listener’s singleton check. -/
public def Listener.Mounted (l : Listener) (mode : NativeResult.DescriptorMode)
    (server : _root_.Grpc.Server) : Prop :=
  lookup server "/hydra.worker.v1.RealizationWorker/Control" =
    some (.clientStream (oneRequest (l.runIn mode)))

/-- Direct evidenced workers install health and optional footprint probes
before the exact Control interpreter. -/
public theorem Listener.direct (l : Listener) :
    let base := Agent.Grpc.Routes.base l.probes l.probeClaimant l.probeScope l.scalar l.batch
    l.Mounted .exact
      (Agent.Grpc.registerEvidenced base l.worker l.read l.nix l.allowed (some l.route)) := by
  unfold Mounted runIn
  cases l.probes <;> rfl

/-- The managed warm worker adds instance checks and admission readback
after named Control. Neither can replace its registered interpreter. -/
public theorem Listener.warm (l : Listener) (actor : WorkerInstance) {route : NamedAuthority.Route}
    (admission : NamedAuthority.ManagedAdmission.At route) :
    let base := _root_.Grpc.Health.register _root_.Grpc.Server.empty
    let control := Agent.Grpc.registerEvidenced base l.worker l.read l.nix l.allowed (some l.route) .named
    let checked := Agent.Grpc.RouteCheck.registerInstance control l.worker.ledgerIdentity l.route actor
    l.Mounted .named (NamedAuthority.ManagedAdmission.Grpc.register checked
      {admission with claim := fun _ _ _ => pure .refused}) := by
  unfold Mounted runIn
  cases l.probes <;> rfl

/-- Invert the successful half-close at the final table. Relate an actual
client return to this invocation by matching its request and decoded
reply at the two codec boundaries. The transport must identify the peer
and the occurrence. Matching bytes cannot supply that attribution. -/
public theorem Listener.Mounted.callback {server : _root_.Grpc.Server} {stream : UInt32}
    {headers : Array Hpack.HeaderField} {wire : ByteArray} {response : H2.StreamResponse}
    (mounted : l.Mounted mode server)
    (path : requestPath headers = "/hydra.worker.v1.RealizationWorker/Control")
    (ran : server.handlerFor none false stream headers wire true false s = .ok response t)
    (ok : response.trailers = _root_.Grpc.Metadata.statusHeaders .ok) :
    ∃ input output status entered exited reqAlg respAlg,
      _root_.Grpc.Message.decodeAllIO (Bytes.Slice.ofByteArray wire) true reqAlg server.maxMsgSize
        s = .ok (.ok #[input]) entered ∧
      l.runIn mode input entered = .ok (output, status) exited ∧ status.code = .ok ∧
      _root_.Grpc.Message.encodeIO output respAlg exited = .ok response.body t ∧
      response.finished = true ∧
      ∀ (q : Request) scope (call : Call) (result : _root_.Grpc.CallResult) a b,
        call serviceName methodName (encodeRequest q scope) a = .ok result b →
        input = encodeRequest q scope → output = result.message → result.status.code = .ok →
        Paired l call q scope a b entered exited mode := by
  obtain ⟨messages, output, status, entered, exited, reqAlg, respAlg, decoded, handled, good, encoded,
    finished⟩ := Transport.Grpc.Routes.callback path mounted ran ok
  obtain ⟨input, rfl, dispatched⟩ := oneRequest_ok handled good
  refine ⟨_, _, _, _, _, _, _, decoded, dispatched, good, encoded, finished, ?_⟩
  intro q scope call result a b returned sent received success actual observed
  cases returned.symm.trans observed
  exact ⟨status, by rw [← sent, ← received]; exact dispatched, good.trans success.symm⟩

end Hydra.Controller.WorkerDispatch.Client.Completion
