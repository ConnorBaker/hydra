module

public import HydraWorkerLaws.WorkerDispatch.Observation
public import HydraWorkerLaws.ExecutionAuthority.Report
public import HydraWorkerRpcLaws.WorkerDispatch.Grpc.NamedControl
public import HydraQueueNixLaws.NamedRealizationConsumer.Replay
import HydraFoundationProof.WP
import all HydraWorker.WorkerDispatch
import all HydraWorkerLaws.WorkerDispatch.Observation
import all HydraWorkerRpcLaws.WorkerDispatch.Grpc.NamedControl
import all HydraWorkerLaws.ExecutionAuthority.Report
import all HydraWorkerServer.Grpc

/-! An ordinary named completion can commit even when the controller's
last call returns an unobserved failure. Invert the caller and worker at
separate boundaries before interpreting the guard in one history. -/

namespace Hydra.Controller.NamedRealizationConsumer.CompletionCut

open Hydra.Agent Hydra.Agent.Control Hydra.Completion Hydra.Controller.WorkerDispatch
open Hydra.WorkerExecution (StartResult)
open Hydra.Controller.WorkerDispatch.Client (bind observe propose call)
open Hydra.Controller.WorkerDispatch (Succeeds bound read call_ok policy)
open Hydra.WP Std.WP

local notation "World" => ST.Internal.Void IO.RealWorld

private theorem eio_bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {s t : World} (h : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen
  subst_vars
  apply Exists.intro; apply Exists.intro; constructor <;> assumption

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : World}
    (h : (pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen <;> assumption

private theorem eio_pure_eq {ε α : Type} (a : α) (s : World) :
    (pure a : EIO ε α) s = .ok a s := by
  apply Triple.ok_of
  set_option experimental.vcgen true in vcgen

private theorem eio_throw_ok {ε α : Type} {e : ε} {b : α} {s t : World}
    (h : (throw e : EIO ε α) s = .ok b t) : False := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen

variable {client : Client} {grant : Grant} {accept : Evidence → IO Bool}
  {e : Evidence} {why : IO.Error} {s t : World}

private abbrev Interrupted (action : ExceptT Error IO α) (e : Evidence) (why : IO.Error)
    (s t : World) : Prop :=
  action.run s = .ok (.error (.command (.complete e) (.unobserved why))) t

private theorem interrupted_bind {action : ExceptT Error IO α} {next : α → ExceptT Error IO β}
    (lost : Interrupted (action >>= next) e why s t) :
    Interrupted action e why s t ∨ ∃ value u, Succeeds action value s u ∧ Interrupted (next value) e why u t := by
  change (action.run >>= ExceptT.bindCont next) s = _ at lost
  obtain ⟨r, u, front, tail⟩ := eio_bind_ok lost
  cases r with
  | error cause =>
    obtain ⟨hEq, rfl⟩ := eio_pure_ok tail
    cases hEq
    exact .inl front
  | ok value =>
    exact .inr ⟨value, u, front, tail⟩

private theorem interrupted_call {cmd : Command} (lost : Interrupted (call client grant cmd) e why s t) :
    cmd = .complete e ∧ (client.send grant.handle cmd).toIO s = .ok (.error (.unobserved why)) t := by
  unfold call at lost
  dsimp only [Interrupted, ExceptT.run] at lost
  obtain ⟨response, u, sent, result⟩ := eio_bind_ok lost
  obtain ⟨hEq, rfl⟩ := eio_pure_ok result
  cases response <;> cases hEq
  refine ⟨rfl, ?_⟩
  apply Triple.of_ok sent
  set_option experimental.vcgen true in vcgen; simp_all [Hydra.WP.BaseIO.toIO_eq_ok]

private theorem binding_did_not_fail (lost : Interrupted (bind client grant) e why s t) : False := by
  change Interrupted (do
    let reply ← call client grant .bind
    let .binding binding := reply | throw (.unexpectedReply .bind reply)
    pure binding) e why s t at lost
  rcases interrupted_bind lost with failed | ⟨reply, _, _, rest⟩
  · cases (interrupted_call failed).1
  · cases reply <;> exact absurd (eio_pure_ok rest).1 (by intro h; cases h)

private theorem observation_did_not_fail (lost : Interrupted (observe client grant) e why s t) : False := by
  unfold observe at lost
  rcases interrupted_bind lost with failed | ⟨reply, _, _, rest⟩
  · cases (interrupted_call failed).1
  · cases reply with
    | observation result =>
      simp only at rest
      split at rest <;> exact absurd (eio_pure_ok rest).1 (by intro h; cases h)
    | _ => exact absurd (eio_pure_ok rest).1 (by intro h; cases h)

private theorem interrupted_proposal {seen start}
    (lost : Interrupted (propose client grant accept seen start) e why s t) :
    ∃ (snapshot : Snapshot) (u : World), seen = some snapshot ∧ snapshot.localReply = some (.ok e) ∧
      accept e s = .ok true u ∧
      (client.send grant.handle (.complete e)).toIO u = .ok (.error (.unobserved why)) t := by
  unfold propose at lost
  split at lost
  · rename_i seenEvidence found
    rcases interrupted_bind lost with failed | ⟨approved, u, checked, rest⟩
    · change ((Functor.map Except.ok (liftM (EIO.toBaseIO (accept seenEvidence)) : IO _)) : IO _) s = _ at failed
      rw [← bind_pure_comp] at failed
      obtain ⟨_, _, _, hPure⟩ := eio_bind_ok failed
      cases (eio_pure_ok hPure).1
    rcases approved with _ | (false | true)
    · cases (eio_pure_ok rest).1
    · cases (eio_pure_ok rest).1
    · rcases interrupted_bind rest with failed | ⟨reply, _, _, rest⟩
      · obtain ⟨same, sent⟩ := interrupted_call failed
        cases same
        cases seen with
        | none => cases found
        | some snapshot => exact ⟨snapshot, u, rfl, found, policy checked, sent⟩
      · cases reply <;> exact absurd (eio_pure_ok rest).1 (by intro h; cases h)
  · cases (eio_pure_ok lost).1

/-- The actual advance reached the final policy check and sent Complete
for the accepted evidence. This caller cut supplies no worker effect. -/
public def Attempted (client : Client) (h : DispatchHandle) (accept : Evidence → IO Bool)
    (snapshot : Snapshot) (e : Evidence) (why : IO.Error) (s sendAt t : World) : Prop :=
  ∃ started b u v,
    snapshot.localReply = some (.ok e) ∧ snapshot.replyFitsPhase = true ∧
    Sent client h .bind (.binding .bound) s b ∧
    CheckedBeforeObservation client h snapshot started b u ∧
    Sent client h .observe (.observation (some snapshot)) u v ∧
    accept e v = .ok true sendAt ∧
    (client.send h (.complete e)).toIO sendAt = .ok (.error (.unobserved why)) t

/-- A failure on Complete came after a bound handle and a positive local
observation, with the optional Start dictated by the initial snapshot. -/
public theorem advance_cut (lost : client.advance grant accept s =
    .ok (.error (.command (.complete e) (.unobserved why))) t) :
    ∃ snapshot sendAt, Attempted client grant.handle accept snapshot e why s sendAt t := by
  unfold Client.advance at lost
  rcases interrupted_bind lost with failed | ⟨binding, b, started, rest⟩
  · exact (binding_did_not_fail failed).elim
  split at rest
  case isFalse => cases (eio_pure_ok rest).1
  subst binding
  rcases interrupted_bind rest with failed | ⟨first, u, initial, rest⟩
  · exact (observation_did_not_fail failed).elim
  split at rest
  · rename_i pending
    rcases interrupted_bind rest with failed | ⟨reply, v, submitted, rest⟩
    · cases (interrupted_call failed).1
    cases reply with
    | start launch =>
      rcases interrupted_bind rest with failed | ⟨seen, w, fresh, done⟩
      · exact (observation_did_not_fail failed).elim
      obtain ⟨snapshot, sendAt, rfl, found, accepted, sent⟩ := interrupted_proposal done
      cases first with
      | none => contradiction
      | some prior =>
        simp at pending
        exact ⟨snapshot, sendAt, some launch, b, v, w, found, (read fresh).2,
          bound started, ⟨prior, u, pending, (read initial).2, (read initial).1, call_ok submitted⟩,
          (read fresh).1, accepted, sent⟩
    | _ =>
      rcases interrupted_bind rest with f | ⟨_, _, f, _⟩ <;>
        exact absurd (eio_pure_ok f).1 (by intro h; cases h)
  · rename_i notPending
    obtain ⟨snapshot, sendAt, rfl, found, accepted, sent⟩ := interrupted_proposal rest
    simp at notPending
    exact ⟨snapshot, sendAt, none, b, b, u, found, (read initial).2, bound started,
      ⟨notPending, rfl⟩, (read initial).1, accepted, sent⟩


open Client.NamedControl (Listener Paired Permitted)
open ExecutionAuthority (Worker CompletionResult)
open Hydra.Controller.WorkerDispatch.Client.NamedControl (nonobserve)
open Hydra.Agent.Grpc (interpret completionReply)

local notation "Native" => Worker UInt64 UInt64 String Store.Realization.Bundle
local notation "Ledger" => GrantRecovery.State UInt64 UInt64 String
local notation "Call" => String → String → ByteArray → IO _root_.Grpc.CallResult

/-- Recheck the echoed evidence against this worker's own named output. -/
public def classify (echo : Evidence) (output : Except IO.Error Store.Realization.Bundle) : IO (Option Outcome) :=
  pure (if output.toOption.bind NativeResult.evidenceOf = some echo then some .succeeded else none)

private theorem ordinary_proposal {worker : Native} {h : DispatchHandle} {result : Authorized.ResolveResult}
    (served : Grpc.ordinaryControl worker ⟨h, .complete e⟩ s = .ok (.completion (.decided result)) t) :
    worker.complete h (classify e) s = .ok (.proposed .succeeded (.ok result)) t ∧
    ∃ readAt bundle sample, worker.observe h s = .ok (some sample) readAt ∧
      sample.reply = some (.ok bundle) ∧ NativeResult.evidenceOf bundle = some e := by
  simp only [Grpc.ordinaryControl, interpret] at served
  change ((do
    let result ← worker.complete h (classify e)
    completionReply result) >>= fun answer => pure (.completion answer : Reply)) s = _ at served
  obtain ⟨answer, u, receipt, final⟩ := eio_bind_ok served
  obtain ⟨hEq, rfl⟩ := eio_pure_ok final
  cases hEq
  obtain ⟨proposal, v, proposed, checked⟩ := eio_bind_ok receipt
  unfold completionReply at checked
  cases proposal with
  | unknown => cases (eio_pure_ok checked).1
  | noReply => cases (eio_pure_ok checked).1
  | abstained => cases (eio_pure_ok checked).1
  | proposed decision reply =>
    cases reply with
    | error why =>
      dsimp only at checked
      rw [← bind_pure_comp] at checked
      obtain ⟨val, _, hEx, hPure⟩ := eio_bind_ok checked
      exfalso
      apply Triple.of_ok hEx
      set_option experimental.vcgen true in vcgen
      contradiction
    | ok value =>
      dsimp only at checked
      rw [← bind_pure_comp] at checked
      obtain ⟨val, w', hEx, hPure⟩ := eio_bind_ok checked
      obtain ⟨hEq, rfl⟩ := eio_pure_ok hPure
      cases hEq
      have ⟨hDec, hv⟩ : value = result ∧ v = w' := by
        apply Triple.of_ok hEx
        set_option experimental.vcgen true in vcgen <;> simp_all
      cases hDec
      cases hv
      obtain ⟨seen, output, sampleAt, _, observed, _, exactOutput, classified, _⟩ := worker.complete_proposed proposed
      obtain ⟨hCls, _⟩ := eio_pure_ok classified
      split at hCls
      · rename_i attributed
        cases hCls
        cases output with
        | error =>
          change (none : Option Evidence) = some e at attributed
          cases attributed
        | ok bundle => exact ⟨proposed, sampleAt, bundle, seen, observed, exactOutput, attributed⟩
      · cases hCls

/-- The caller checks the route and loses a committed reply at the adapter boundary. -/
public def hideCommit (verify : BaseIO (Except IO.Error Unit)) (call : Call)
    (scope : String) (handle : DispatchHandle) (output : Evidence) (cause : IO.Error) :
    BaseIO (Except Failure Reply) := do
  if let .error why ← verify then return .error (.unobserved why)
  match ← (ScopedTransport.viaGrpc call).send scope handle (.complete output) with
  | .ok (.completion (.decided .committed)) => return .error (.unobserved cause)
  | other => return other

/-- This caller send checked the route, forwarded the exact command, and
discarded the checked committed reply. Pairing still requires attribution
to the installed callback for this request. -/
public structure Dropped (client : Client) (listener : Listener) (handle : DispatchHandle)
    (scope : String) (output : Evidence) (cause : IO.Error) (before : World) : Prop where
  /-- The success of the preflight pins the next lower transport call. -/
  exchange : ∃ (verify : BaseIO (Except IO.Error Unit)) (server : _root_.Grpc.Server)
      (call : Call) (u v a b : World),
    client.send handle (.complete output) = hideCommit verify call scope handle output cause ∧
    verify before = ⟨.ok (), u⟩ ∧
    listener.Installed server ∧ Paired server call ⟨handle, .complete output⟩ scope u v a b ∧
    (ScopedTransport.viaGrpc call).send scope handle (.complete output) u =
      ⟨.ok (.completion (.decided .committed)), v⟩

/-- Interpret the actual resolve invocation as the comparison at this cut.
The same protected history supplies the current full dispatch. -/
public structure AtCut (worker : Native) (handle : DispatchHandle) (cut : Ledger) : Prop where
  /-- Full dispatch, with its operation and descriptor, at the comparison. -/
  pending : cut.pendingDispatch handle.key = some handle.dispatch
  /-- The resolver used by this worker. -/
  guard : ∃ authority, worker.UsesExecutionAt handle authority ∧
    ∀ a b, authority.resolve handle.key handle.dispatch.claimant handle.dispatch.assignment .succeeded a =
      .ok .committed b → (cut.resolve handle.key handle.dispatch.claimant handle.dispatch.assignment .succeeded).1 = .committed

open Hydra.RequestResolution
open Hydra.Agent.ExecutionAuthority.Worker.Report (retained winner)

/-- The policy-approved ordinary Complete may commit before the caller's
response disappears. Attribute the emitted reply and the protected ledger
transition independently. Every later state that includes the effect
retains that decision. Repeating the agreeing guard changes no state. -/
public theorem approved_commit {listener : Listener} {scope : String} {cut last : Ledger}
    {request : Request BuildIngress.Identity BuildIngress.Build Nat}
    {attempt : Attempt UInt64 DispatchHandle Nat} {work : LaunchDescriptor.Expected}
    {approved : BuildIngress.Identity → BuildIngress.Build → DispatchHandle → Prop}
    (requestLink : Replay.Linked request attempt grant.handle work)
    (allowed : approved request.principal request.intent grant.handle)
    (lost : client.advance grant (pure <| Replay.matchesOutput work ·) s =
      .ok (.error (.command (.complete e) (.unobserved why))) t)
    (active : scope.isEmpty = false)
    (paired : ∀ snapshot sendAt,
      Attempted client grant.handle (pure <| Replay.matchesOutput work ·) snapshot e why s sendAt t →
        Dropped client listener grant.handle scope e why sendAt)
    (comparison : AtCut listener.worker grant.handle cut)
    (kept : Relation.ReflTransGen GrantRecovery.State.Step
      (cut.resolve grant.handle.key grant.handle.dispatch.claimant grant.handle.dispatch.assignment .succeeded).2 last) :
    (∃ snapshot sendAt,
      Attempted client grant.handle (pure <| Replay.matchesOutput work ·) snapshot e why s sendAt t ∧
      request.propose (Replay.reuse approved) attempt (Replay.report snapshot) = some (.succeeded e)) ∧
    (∃ a u b, Permitted listener ⟨grant.handle, .complete e⟩ scope a u ∧
      (∀ old : Protocol.AuthorityCall.Value Agent.Grpc.Request Reply,
        Protocol.AuthorityCall.Answered (fun cmd answer =>
          cmd = ⟨grant.handle, .complete e⟩ ∧ listener.control scope cmd u = .ok answer b)
          ⟨grant.handle, .complete e⟩ old [.completion (.decided .committed)] (.completion (.decided .committed))) ∧
      ∃ readAt bundle sample, listener.worker.observe grant.handle u = .ok (some sample) readAt ∧
        sample.reply = some (.ok bundle) ∧ NativeResult.evidenceOf bundle = some e ∧
        listener.worker.complete grant.handle (classify e) u = .ok (.proposed .succeeded (.ok .committed)) b) ∧
    cut.pendingDispatch grant.handle.key = some grant.handle.dispatch ∧
    listener.worker.Report grant.handle .succeeded .committed cut ∧
    last.authority grant.handle.key = .terminal grant.handle.dispatch.assignment .succeeded ∧
    last.resolve grant.handle.key grant.handle.dispatch.claimant grant.handle.dispatch.assignment .succeeded =
      (.alreadyCommitted, last) := by
  obtain ⟨snapshot, sendAt, attempted⟩ := advance_cut lost
  have observed := attempted
  obtain ⟨_, _, _, _, evidence, _, _, _, _, accept, _⟩ := observed
  have accepted : Replay.matchesOutput work e = true :=
    (eio_pure_ok accept).1
  have policy := (requestLink.proposes (approved := approved) snapshot _).mpr ⟨e, evidence, allowed, accepted, rfl⟩
  obtain ⟨⟨_, server, call, _, _, a, b, _, _, installed, linked, received⟩⟩ := paired snapshot sendAt attempted
  obtain ⟨u, permitted, served, answered⟩ := linked.control installed active received
  rw [nonobserve (q := ⟨grant.handle, .complete e⟩) (by intro no; cases no)] at served
  obtain ⟨finished, readAt, bundle, sample, sampled, observed, exactEvidence⟩ := ordinary_proposal served
  obtain ⟨authority, uses, reflect⟩ := comparison.guard
  have report : listener.worker.Report grant.handle .succeeded .committed cut :=
    ⟨_, _, _, authority, finished, uses, fun _ => reflect _ _⟩
  have preserved := retained report kept
  refine ⟨⟨snapshot, sendAt, attempted, policy⟩,
    ⟨a, u, b, permitted, answered, readAt, bundle, sample, sampled, observed, exactEvidence, finished⟩,
    comparison.pending, report, preserved.1, ?_⟩
  obtain ⟨terminal, winnerMatches⟩ := preserved
  unfold winner at winnerMatches
  simp [GrantRecovery.State.resolve, terminal, winnerMatches, Authorized.State.resolve]

end Hydra.Controller.NamedRealizationConsumer.CompletionCut
