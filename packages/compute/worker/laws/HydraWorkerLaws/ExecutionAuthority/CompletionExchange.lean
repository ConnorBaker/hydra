module

public import HydraWorkerLaws.WorkerDispatch.RecoveredReport
public import HydraWorkerLaws.WorkerDispatch.Observation
public import HydraCompletionLaws.Execution.Protocol.CompletionRecovery.Persistence
import all HydraWorkerLaws.WorkerDispatch.Interval
import all HydraWorkerLaws.ExecutionAuthority.CompletionSession
import all HydraWorker.WorkerDispatch.Grant
import all HydraWorker.WorkerDispatch
import all HydraWorkerLaws.WorkerDispatch.Observation
import all HydraWorker.NamedAuthority
import all HydraWorker.NamedAuthority.Completion
import all HydraWorkerLaws.ExecutionAuthority.Report
import all HydraWorkerLaws.ExecutionAuthority.ReportCut
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import HydraCompletionLaws.AuthorizedCompletion
import all HydraCompletionApi.Completion
import all HydraCompletionApi.Reserved
import all HydraCompletionLaws.Execution.Protocol.CompletionRecovery.Persistence
import HydraFoundationProof.WP
public import HydraWorkerLaws.NamedAuthority.Completion
public import HydraWorkerLaws.WorkerDispatch.Grant
import all HydraWorkerLaws.WorkerDispatch.Grant

/-! The worker's direct named guard, original dispatch recovery and
public reads through one protected authority. The transport pairs the
client call with the server invocation. The provider supplies its order
of effects, including committed operations with no delivered receipt. -/

namespace Hydra.Agent.ExecutionAuthority.CompletionExchange

open Hydra.Completion Hydra.Controller.WorkerDispatch Hydra.Agent.NamedAuthority
open Hydra.Protocol.NamedAuthority Relation
open Hydra.Agent.Control (DispatchHandle)
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Ledger" => GrantRecovery.State UInt64 UInt64 String
local notation "Steps" => ReflTransGen GrantRecovery.State.Step
local notation "GrantCall" => GrantProposal.Call UInt64 UInt64 String

private theorem eio_bind_error {α β : Type} {x : IO α} {f : α → IO β}
    {e : IO.Error} {s t : Token} (err : (x >>= f) s = .error e t) :
    x s = .error e t ∨ ∃ a u, x s = .ok a u ∧ f a u = .error e t := by
  apply Triple.of_error err
  refine Triple.bind x f (fun a u => x s = .ok a u) ?_ ?_
  · refine Triple.intro fun u hu => ?_
    rw [EIO.wp_apply_eq]
    cases hxs : x u with
    | ok a u' => subst hu; exact hxs
    | error err' v => subst hu; intro h1 h2; subst h1 h2; exact .inl hxs
  · intro a
    refine Triple.intro fun u ha => ?_
    rw [EIO.wp_apply_eq]
    cases hfa : f a u with
    | ok _ _ => trivial
    | error err' v => intro h1 h2; subst h1 h2; exact .inr ⟨a, u, ha, hfa⟩

private theorem eio_pure_error_absurd {α : Type} {a : α} {e : IO.Error} {s t : Token}
    (h : (pure a : IO α) s = .error e t) : False :=
  Triple.of_error h (Triple.pure (m := EIO IO.Error) a
    (pre := fun u => u = s) (post := fun _ _ => True)
    (eposts := fun err u => err = e → u = t → False) fun _ _ => trivial)

private theorem eio_throw_error_eq {α : Type} {e e' : IO.Error} {s t : Token}
    (h : (throw e' : IO α) s = .error e t) : e' = e ∧ s = t :=
  Triple.of_error (show (MonadExceptOf.throw e' : EIO IO.Error α) s = .error e t from h)
    (Triple.intro fun u hu => (Spec.throw_EIO (ε := IO.Error) (α := α) e'
      (fun _ _ => True) (fun err v => err = e → v = t → e' = e ∧ s = t)).le_wp u
      (fun herr hv => ⟨herr, hu.symm.trans hv⟩))

variable {Output : Type} {worker : Worker UInt64 UInt64 String Output}
  {route : Route} {call : Call} {observe : IO (String × Option String)}
  {direct : Hydra.Agent.Recovery.DirectJournal} {store server : ReservedStore}
  {proposal : GrantCall} {g : Grant} {decision : Outcome} {receipt : Authorized.ResolveResult}
  {lookup before after : Ledger} {a b c d x y : Token}

/-- Both the direct and managed named workers install a guard indexed by
the full dispatch. A failed proposal either propagates the exact call error
or rejects a wrong reply constructor. Neither delivers a session answer. -/
public theorem failed_proposal {h : DispatchHandle} {err : IO.Error}
    {policy : Except IO.Error Output → IO (Option Outcome)}
    (uses : worker.UsesExecutionAt h (route.execution call h))
    (failed : worker.complete h policy c = .ok (.proposed decision (.error err)) d) :
    ∃ seen reply u v, worker.observe h c = .ok (some seen) u ∧ seen.reply = some reply ∧
      policy reply u = .ok (some decision) v ∧
      (∀ t answer, ¬ Delivered call v t (route, .resolve h decision) answer) ∧
      (call route (.resolve h decision) v = .error err d ∨
        ∃ answer, call route (.resolve h decision) v = .ok answer d ∧
          Command.accepts (.resolve h decision) answer = false) := by
  obtain ⟨seen, reply, u, v, obs, _, found, classified, guard⟩ := Worker.complete_attempt failed
  refine ⟨seen, reply, u, v, obs, found, classified, ?_⟩
  have called := guard _ uses
  simp only [Route.execution, and_self, ↓reduceIte] at called
  rcases eio_bind_error called with error | ⟨answer, _, sent, rejected⟩
  · exact ⟨(error_cut (q := (route, .resolve h decision)) error).1, .inl error⟩
  · have mismatch : Command.accepts (.resolve h decision) answer = false ∧
        call route (.resolve h decision) v = .ok answer d := by
      cases answer with
      | resolve _ => exact False.elim (eio_pure_error_absurd rejected)
      | _ =>
        obtain ⟨_, hw⟩ := eio_throw_error_eq rejected
        subst hw
        exact ⟨rfl, sent⟩
    refine ⟨?_, .inr ⟨answer, mismatch.2, mismatch.1⟩⟩
    intro t reply delivered
    obtain ⟨returned, accepted⟩ := exchange_iff.mp delivered
    cases sent.symm.trans returned
    exact Bool.false_ne_true (mismatch.1.symm.trans accepted)

/-- The full request at the named authority. Neither the caller's IO
tokens nor the route string alone identify the effect in the ledger.
The provider places this particular server invocation and its successor
state in the protected order, after the original receipt lookup. -/
public theorem paired
    {policy : Except IO.Error Output → IO (Option Outcome)}
    (recovered : recover store proposal a = .ok (.granted g) b)
    (reflects : ∀ answer, store.lookupGrantReceipt proposal.key proposal.operation proposal.request a =
      .ok answer b → lookup.lookupGrantReceipt proposal.key proposal.operation proposal.request = answer)
    (reachable : Steps .empty lookup) (later : Steps lookup before)
    (uses : worker.UsesExecutionAt g.handle (route.execution call g.handle))
    (completed : worker.complete g.handle policy c = .ok (.proposed decision (.ok receipt)) d)
    (transport : ∀ u, call route (.resolve g.handle decision) u = .ok (.resolve receipt) d →
      Delivered (serve route observe server direct) x y
        (route, .resolve g.handle decision) (.resolve receipt))
    (effect : ∀ u v p, observe x = .ok (route.history, some route.scope) u →
      direct.journal.read g.handle.key g.handle.dispatch u = .ok p v →
      (p = .claimed ∨ p = .retiredClaimed) →
      server.resolve g.handle.key g.handle.dispatch.claimant g.handle.dispatch.assignment decision v =
        .ok receipt y →
      before.resolve g.handle.key g.handle.dispatch.claimant g.handle.dispatch.assignment decision =
        (receipt, after)) :
    let h := g.handle
    h = ⟨proposal.key, ⟨proposal.operation, proposal.request.claimant,
      h.dispatch.assignment, proposal.request.descriptor⟩⟩ ∧
    h.dispatch.claimant = route.claimant ∧ direct.scope = route.scope ∧
    (∃ i v p, observe x = .ok (route.history, some route.scope) i ∧
      direct.journal.read h.key h.dispatch i = .ok p v ∧ (p = .claimed ∨ p = .retiredClaimed) ∧
      server.resolve h.key h.dispatch.claimant h.dispatch.assignment decision v = .ok receipt y) ∧
    worker.Report h decision receipt before ∧
    before.resolve h.key h.dispatch.claimant h.dispatch.assignment decision = (receipt, after) ∧
    (receipt = .committed ↔ before.pendingDispatch h.key = some h.dispatch) ∧
    (receipt = .stale ↔ ∃ n, (before.authority h.key).assignment = some n ∧ h.dispatch.assignment < n) ∧
    (receipt = .stale ∨ receipt = .committed ∨
      ∃ old, before.authority h.key = .terminal h.dispatch.assignment old ∧
        receipt = if decision = old then .alreadyCommitted else .conflict) ∧
    ∀ t, Steps after t →
      t.lookupGrantReceipt proposal.key proposal.operation proposal.request =
        some (.recorded (.granted h.dispatch.assignment)) ∧
      t.grant proposal.key proposal.operation proposal.request =
        (.recorded (.granted h.dispatch.assignment), t) := by
  obtain ⟨u, client⟩ := complete_resolve uses completed
  obtain ⟨_, scope, who, i, v, p, pinned, read, held, applied⟩ := served_resolve (transport u client)
  have exactEffect := effect i v p pinned read held applied
  have report : worker.Report g.handle decision receipt before :=
    ⟨policy, c, d, _, completed, uses, fun _ _ => congrArg Prod.fst exactEffect⟩
  obtain ⟨_, found, named⟩ := (recover_iff ..).mp recovered
  obtain ⟨⟨_, _, _, issued, path⟩, replay⟩ := recovered_issue recovered reflects reachable
  obtain ⟨_, commits, stale⟩ := recovered_report recovered reflects reachable later report
  refine ⟨by rw [named], who, scope, ⟨i, v, p, pinned, read, held, applied⟩, report, exactEffect, commits, stale, ?_, ?_⟩
  · rcases Worker.Report.after_dispatch issued (path.trans later) report with old | first | last
    · exact Or.inl old.1
    · exact Or.inr (Or.inl first.1)
    · exact Or.inr (Or.inr last)
  · intro t suffix
    have path : Steps lookup t := by
      refine later.trans (Relation.ReflTransGen.trans ?_ suffix)
      rw [← show (before.resolve g.handle.key g.handle.dispatch.claimant
        g.handle.dispatch.assignment decision).2 = after from congrArg Prod.snd exactEffect]
      exact .single (.resolve ..)
    refine ⟨?_, replay t path⟩
    rw [named]
    exact GrantRecovery.State.lookupGrantReceipt_survives_steps path _ _ _ (reflects _ found)

variable {h : DispatchHandle} {cut : Ledger}

/-- Any committed guard, including one whose response was lost, fixes
the assignment and decision. Its pre-state must exhibit the matching
pending assignment. -/
public theorem committed
    (effect : before.resolve h.key h.dispatch.claimant h.dispatch.assignment decision =
      (.committed, after)) :
    before.authority h.key = .pending (some h.dispatch.assignment) ∧
      after.authority h.key = .terminal h.dispatch.assignment decision := by
  unfold GrantRecovery.State.resolve at effect
  split at effect
  · cases effect
  split at effect
  case isFalse => cases effect
  have active := (Authorized.State.resolve_commits_iff before.authority h.key
    h.dispatch.assignment decision).mp (congrArg Prod.fst effect)
  refine ⟨active, ?_⟩
  rw [← show ({ before with authority :=
    (before.authority.resolve h.key h.dispatch.assignment decision).2 } : Ledger) =
    after from congrArg Prod.snd effect]
  simp [Authorized.State.resolve, active]

/-- Interpret a server-side return even if transport drops its receipt.
A claimed journal entry and the guard effect must belong to this route's
history at the transaction. The caller need never receive the answer. -/
public theorem hidden_commit
    (served : serve route observe server direct route (.resolve h decision) x =
      .ok (.resolve .committed) y)
    (effect : ∀ u v p, observe x = .ok (route.history, some route.scope) u →
      direct.journal.read h.key h.dispatch u = .ok p v →
      (p = .claimed ∨ p = .retiredClaimed) →
      server.resolve h.key h.dispatch.claimant h.dispatch.assignment decision v =
        .ok .committed y →
      before.resolve h.key h.dispatch.claimant h.dispatch.assignment decision = (.committed, after))
    (reachable : Steps .empty before)
    (stored : before.records (proposal.key, proposal.operation) =
      some ⟨proposal.request, .granted h.dispatch.assignment⟩)
    (identity : h = ⟨proposal.key, ⟨proposal.operation, proposal.request.claimant,
        h.dispatch.assignment, proposal.request.descriptor⟩⟩)
    (later : Steps after cut) :
    h.dispatch.claimant = route.claimant ∧ direct.scope = route.scope ∧
    before.pendingDispatch h.key = some h.dispatch ∧
    cut.lookupGrantReceipt proposal.key proposal.operation proposal.request =
      some (.recorded (.granted h.dispatch.assignment)) ∧
    cut.authority h.key = .terminal h.dispatch.assignment decision ∧
    cut.pendingDispatch h.key = none ∧
    ∀ other, cut.resolve h.key h.dispatch.claimant h.dispatch.assignment other =
      (if other = decision then .alreadyCommitted else .conflict, cut) := by
  have pairedServer : Delivered (serve route observe server direct) x y
      (route, .resolve h decision) (.resolve .committed) := exchange_iff.mpr ⟨served, rfl⟩
  obtain ⟨_, scope, who, i, v, p, pinned, read, held, applied⟩ := served_resolve pairedServer
  have installed := effect i v p pinned read held applied
  have facts := committed (h := h) installed
  have issued := GrantRecovery.State.issued_of_record reachable stored
  obtain ⟨s, _, _, original, path⟩ := issued
  have exactHandle : s.pendingDispatch h.key = some h.dispatch := by
    rw [identity]; exact original
  have update : Steps before after := by
    rw [← show (before.resolve h.key h.dispatch.claimant h.dispatch.assignment decision).2 =
      after from congrArg Prod.snd installed]
    exact .single (.resolve ..)
  have final := (Worker.Report.keep facts.2 later).1
  have winner := Worker.Report.original exactHandle (path.trans (update.trans later))
    (by simp [final, Authorized.Entry.assignment])
  refine ⟨who, scope, ?_, cut.lookupGrantReceipt_recorded _ _ _ _
    (GrantRecovery.State.records_survive_steps (update.trans later) stored), final, ?_, ?_⟩
  · obtain ⟨pending, latest, expected, record⟩ := GrantRecovery.State.pending_iff_record.mp exactHandle
    have same := CompletionHistory.same_latest path (k := h.key) (by
      simp [Authorized.State.assignmentCount, pending, facts.1])
    exact GrantRecovery.State.pending_iff_record.mpr ⟨facts.1, same.trans latest, expected,
      GrantRecovery.State.records_survive_steps path record⟩
  · simp [GrantRecovery.State.pendingDispatch, final]
  · intro other
    unfold Worker.Report.winner at winner
    simp [GrantRecovery.State.resolve, final, winner, Authorized.State.resolve]

open Hydra.Protocol.CompletionRecovery

/-- Recover the exact original handle and the public answer through
actual store calls at ordered cuts. The projections include the optional
wake exchange, even after replacement or a dropped guard response. -/
public theorem recover_after_cut {first last : Ledger}
    {winner : Authorized.Assignment}
    {grantReply : Option GrantRecovery.Result} {answer : Hydra.Completion.Observation}
    (identity : h = ⟨proposal.key, ⟨proposal.operation, proposal.request.claimant,
        h.dispatch.assignment, proposal.request.descriptor⟩⟩)
    (grant : cut.lookupGrantReceipt proposal.key proposal.operation proposal.request =
      some (.recorded (.granted h.dispatch.assignment)))
    (terminal : cut.authority h.key = .terminal winner decision)
    (earlier : Steps cut first) (later : Steps first last)
    (found : store.lookupGrantReceipt proposal.key proposal.operation proposal.request a =
      .ok grantReply b)
    (reflects : first.lookupGrantReceipt proposal.key proposal.operation proposal.request = grantReply)
    (received : server.read h.key x = .ok answer y)
    (observed : last.authority.read h.key = answer) :
    (∃ recovered, recover store proposal a = .ok (.granted recovered) b ∧ recovered.handle = h) ∧
    server.read h.key x = .ok (.terminal decision) y ∧
    ∀ wake, ∃ final,
      endpointLts.MTr (initial last.authority.history wake h.key)
        (readLabels wake h.key answer) final ∧
      final.store .caller .answer = .observation (.terminal decision) ∧
      ∀ role, final.net role = .nil := by
  have retained := GrantRecovery.State.lookupGrantReceipt_survives_steps earlier _ _ _ grant
  have atRead := (Worker.Report.keep terminal (earlier.trans later)).1
  have equal : last.authority.history.read h.key = .terminal decision := by
    simp [History.read, Authorized.State.history, atRead, Authorized.Entry.observe]
  have value : answer = .terminal decision := observed.symm.trans equal
  refine ⟨?_, by rwa [← value], ?_⟩
  · refine ⟨Hydra.Controller.WorkerDispatch.observed h, ?_, ?_⟩
    · apply (recover_iff ..).mpr
      refine ⟨h.dispatch.assignment, ?_, ?_⟩
      · rwa [← retained, reflects]
      · exact ((observed_eq ..).mp rfl).trans identity
    · exact (observed_eq ..).mp rfl
  · intro wake
    obtain ⟨final, trace, cell, done⟩ := readTrace last.authority.history h.key wake
    rw [equal] at trace cell
    rw [value]
    exact ⟨final, trace, cell, done⟩

/-- A shared order of observations, allowing arbitrarily many intervening
ledger steps and cuts at which the decision projection does not change. -/
public structure Timeline where
  /-- Grant and decision state at each observation point. -/
  state : Nat → Ledger
  /-- The protected order continues through writer changes. -/
  ordered : ∀ i j, i ≤ j → Steps (state i) (state j)

variable {timeline : Timeline}

/-- Each definitive poll reads one state of the same protected history
during its own time interval. The server may change between polls. -/
public def ReadsFrom (w : Waiter) (time : Nat) (timeline : Timeline) (key : Key) : Prop :=
  ∀ start finish answer, time < start → w.issued start → w.reply start = some (finish, answer) →
    ∃ (reader : ReservedStore) (s t : Token) (i : Nat) (observation : Hydra.Completion.Observation),
      start ≤ i ∧ i ≤ finish ∧ reader.read key s = .ok observation t ∧
      (timeline.state i).authority.read key = observation ∧ answer = .observed observation

private theorem poll_answer {w : Waiter} {time start finish : Nat} {key : Key}
    {winner : Authorized.Assignment} {answer : Hydra.Persistence.Reply}
    (terminal : (timeline.state time).authority key = .terminal winner decision)
    (linked : ReadsFrom w time timeline key) (later : time < start) (issued : w.issued start)
    (got : w.reply start = some (finish, answer)) :
    answer = .observed (.terminal decision) := by
  obtain ⟨_, _, _, i, _, since, _, _, read, rfl⟩ := linked start finish answer later issued got
  have kept := (Worker.Report.keep terminal (timeline.ordered time i (later.le.trans since))).1
  rw [← read]
  simp [Authorized.State.read, Authorized.State.history, History.read, kept, Authorized.Entry.observe]

/-- With a retrying reader and a responsive service, even a hidden
commit eventually reaches the reader. Hints may be absent or repeated.
The timer and connectivity supply a fresh post-cut poll. -/
public theorem eventual_response {w : Waiter} {time : Nat} {key : Key}
    {winner : Authorized.Assignment} {hints : Nat → Nat}
    (terminal : (timeline.state time).authority key = .terminal winner decision)
    (linked : ReadsFrom w time timeline key)
    (poll : w.Reconciles time hints)
    (fair : ∀ bound, ∃ n ≥ bound, w.timer n)
    (online : ∃ bound, ∀ n ≥ bound, w.connected n)
    (service : w.Responsive) :
    ∃ finish, w.Received time finish decision := by
  obtain ⟨bound, live⟩ := online
  obtain ⟨n, large, ready⟩ := fair (max bound (time + 1))
  obtain ⟨connected, later⟩ := max_le_iff.mp large
  by_cases prior : ∃ finish < n, ∃ outcome, w.Received time finish outcome
  · obtain ⟨finish, _, _, start, after, sent, ordered, got⟩ := prior
    have correct := poll_answer terminal linked after sent got
    exact ⟨finish, start, after, sent, ordered, got.trans (congrArg (fun r => some (finish, r)) correct)⟩
  · have sent := poll n later (.inl ready) prior
    obtain ⟨finish, ordered, _, got⟩ := service n sent (live n connected)
    have correct := poll_answer terminal linked later sent got
    exact ⟨finish, n, later, sent, ordered, got.trans (congrArg (fun r => some (finish, r)) correct)⟩

/-- A live controller observes the authority and then advances any grant
through the supplied client. The adapter must authenticate its route.
The service may refuse attachment or report an already active worker. -/
public def ResponsiveVisit (store : ReservedStore) (client : Client) (key : Key)
    (accept : Control.Evidence → IO Bool) (start : Token) : Prop :=
  ∃ answer mid, store.dispatch key start = .ok answer mid ∧
    ∀ grant, current store key start = .ok (some grant) mid →
      ∃ progress finish, client.advance grant accept mid = .ok (.ok progress) finish

/-- A persistently pending and held assignment reaches the exact Bind
command on a live retrying controller. Authority at launch and eventual
execution are separate questions. Each visit may use a new connection. -/
public theorem eventual_dispatch
    {stores : Nat → ReservedStore} {clients : Nat → Client}
    {accept : Control.Evidence → IO Bool} {start : Nat → Token}
    {issued online : Nat → Prop}
    {held : Nat → Key → Authorized.Assignment → Bool}
    (retry : ∀ bound, ∃ n ≥ bound, issued n)
    (live : ∃ bound, ∀ n ≥ bound, online n)
    (stable : ∃ bound, ∀ n ≥ bound,
      (timeline.state n).pendingDispatch h.key = some h.dispatch ∧ held n h.key h.dispatch.assignment)
    (reflects : ∀ n, issued n → ∀ answer mid, (stores n).dispatch h.key (start n) = .ok answer mid →
      answer = ((timeline.state n).pendingDispatch h.key).filter (fun d => held n h.key d.assignment))
    (service : ∀ n, issued n → online n →
      ResponsiveVisit (stores n) (clients n) h.key accept (start n)) :
    ∀ bound, ∃ n ≥ bound, issued n ∧
      ∃ grant mid result stop, current (stores n) h.key (start n) = .ok (some grant) mid ∧
        grant.handle = h ∧ Sent (clients n) h .bind (.binding result) mid stop := by
  intro bound
  obtain ⟨a, up⟩ := live
  obtain ⟨b, pending⟩ := stable
  obtain ⟨n, large, visit⟩ := retry (max bound (max a b))
  obtain ⟨later, rest⟩ := max_le_iff.mp large
  obtain ⟨connected, still⟩ := max_le_iff.mp rest
  obtain ⟨dispatch, charged⟩ := pending n still
  obtain ⟨reply, mid, lookup, advance⟩ := service n visit (up n connected)
  have same := reflects n visit reply mid lookup
  simp [dispatch, Option.filter, charged] at same
  subst reply
  let grant := Hydra.Controller.WorkerDispatch.observed h
  have handle : grant.handle = h := (observed_eq ..).mp rfl
  have now := (current_iff (s := start n) (t := mid) (stores n) h.key grant).mpr
    ⟨h.dispatch, lookup, handle⟩
  obtain ⟨progress, finish, done⟩ := advance grant now
  unfold Client.advance at done
  obtain ⟨result, stop, first, _⟩ := ExceptT.bind_ok done
  have sent := Hydra.Controller.WorkerDispatch.bound first
  rw [handle] at sent
  exact ⟨n, later, visit, grant, mid, result, stop, now, handle, sent⟩

/-- A live lookup retry recovers the original handle after takeover
or settlement without requiring current dispatch permission. -/
public theorem eventual_grant {stores : Nat → ReservedStore} {start : Nat → Token}
    {issued online : Nat → Prop} {time : Nat}
    (identity : h = ⟨proposal.key, ⟨proposal.operation, proposal.request.claimant,
        h.dispatch.assignment, proposal.request.descriptor⟩⟩)
    (grant : (timeline.state time).lookupGrantReceipt proposal.key proposal.operation proposal.request =
      some (.recorded (.granted h.dispatch.assignment)))
    (retry : ∀ bound, ∃ n ≥ bound, issued n)
    (live : ∃ bound, ∀ n ≥ bound, online n)
    (service : ∀ n, issued n → online n →
      ∃ (i : Nat) (answer : Option GrantRecovery.Result) (finish : Token), n ≤ i ∧
        (stores n).lookupGrantReceipt proposal.key proposal.operation proposal.request (start n) =
          .ok answer finish ∧
        (timeline.state i).lookupGrantReceipt proposal.key proposal.operation proposal.request = answer) :
    ∀ bound, ∃ n ≥ bound, issued n ∧
      ∃ g finish, recover (stores n) proposal (start n) = .ok (.granted g) finish ∧ g.handle = h := by
  intro bound
  obtain ⟨a, up⟩ := live
  obtain ⟨n, large, visit⟩ := retry (max bound (max a time))
  obtain ⟨later, rest⟩ := max_le_iff.mp large
  obtain ⟨connected, since⟩ := max_le_iff.mp rest
  obtain ⟨i, _, finish, called, found, reflects⟩ := service n visit (up n connected)
  have path := timeline.ordered time i (since.trans called)
  have retained := GrantRecovery.State.lookupGrantReceipt_survives_steps path _ _ _ grant
  refine ⟨n, later, visit, Hydra.Controller.WorkerDispatch.observed h, finish, ?_, (observed_eq ..).mp rfl⟩
  exact (recover_iff ..).mpr ⟨h.dispatch.assignment, by rwa [← retained, reflects],
    ((observed_eq ..).mp rfl).trans identity⟩

/-- A conflicting report, a confirmation and a stale report all preserve
the ledger. Only a first commit changes the decision projection. -/
public theorem no_new_decision
    (effect : before.resolve h.key h.dispatch.claimant h.dispatch.assignment decision =
      (receipt, after))
    (other : receipt ≠ .committed) : after = before := by
  unfold GrantRecovery.State.resolve at effect
  split at effect
  · exact (congrArg Prod.snd effect).symm
  split at effect
  case isFalse => exact (congrArg Prod.snd effect).symm
  simp only [Authorized.State.resolve] at effect
  split at effect
  all_goals
    try split_ifs at effect
    all_goals first | exact (congrArg Prod.snd effect).symm | exact (other (congrArg Prod.fst effect).symm).elim

/-- The old grant remains recoverable while a replacement is pending
and again after it resolves. A stale receipt alone cannot distinguish
the two observations or identify the winning operation. -/
public theorem stale_before_and_after :
    let key : Key := ⟨7, 1⟩
    let old : GrantRecovery.Request UInt64 String := ⟨21, none, "a"⟩
    let first := (((.empty : Ledger).reserve key).grant key 3 old).2
    let next := (first.grant key 4 ⟨22, some 0, "b"⟩).2
    let done := (next.resolve key 22 1 .failed).2
    next.lookupGrantReceipt key 3 old = some (.recorded (.granted 0)) ∧
    (next.resolve key 21 0 .failed).1 = .stale ∧
    next.pendingDispatch key = some ⟨4, 22, 1, "b"⟩ ∧
    done.lookupGrantReceipt key 3 old = some (.recorded (.granted 0)) ∧
    (done.resolve key 21 0 .failed).1 = .stale ∧
    done.authority key = .terminal 1 .failed ∧
    (done.resolve key 22 1 .succeeded).1 = .conflict := by
  decide

end Hydra.Agent.ExecutionAuthority.CompletionExchange
