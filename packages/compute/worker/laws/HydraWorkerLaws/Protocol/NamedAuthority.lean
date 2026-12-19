module

public import HydraWorker.NamedAuthority.Completion
public import HydraWorkerLaws.ExecutionAuthority.Launch
public import HydraSessions.AuthorityCall
import all HydraWorker.NamedAuthority.Completion
import all HydraWorkerLaws.ExecutionAuthority.Launch
import all HydraWorker.ExecutionAuthority.Core
import HydraFoundationProof.WP
import all HydraSessions.AuthorityCall
import all HydraWorker.NamedAuthority
public import HydraWorkerLaws.NamedAuthority.Completion

/-!
One direct worker call to its reservation authority. The projected endpoints
describe successful delivery at the typed interface. An IO error at the
caller supplies no evidence about whether the service acted.
-/

namespace Hydra.Protocol.NamedAuthority

open Hydra.Agent.NamedAuthority
open Hydra.Agent.Control (DispatchHandle)
open Cslib Cslib.StatefulProcesses
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem eio_bind_ok {α β : Type} {x : IO α} {f : α → IO β}
    {b : β} {s t : Token} (ok : (x >>= f) s = .ok b t) :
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

private theorem eio_pure_ok {α : Type} {a b : α} {s t : Token}
    (ok : (pure a : IO α) s = .ok b t) : a = b ∧ s = t :=
  Triple.of_ok ok (Triple.pure a fun _ hs hr ht => ⟨hr, hs.symm.trans ht⟩)

private theorem eio_pure {α : Type} (a : α) (s : Token) :
    (pure a : IO α) s = .ok a s :=
  Triple.ok_of (Triple.pure a fun _ hs => by subst hs; exact ⟨rfl, rfl⟩)

private theorem eio_throw_absurd {α : Type} {e : IO.Error} {a : α} {s t : Token}
    (h : (throw e : IO α) s = .ok a t) : False :=
  Triple.of_ok (show (MonadExceptOf.throw e : EIO IO.Error α) s = .ok a t from h)
    (Triple.intro fun u _ =>
      (Spec.throw_EIO (ε := IO.Error) (α := α) e
        (fun r v => r = a → v = t → False) (fun _ _ => True)).le_wp u trivial)

private theorem eio_bind_throw_absurd {α β : Type} {e : IO.Error} {k : α → IO β} {b : β} {s t : Token}
    (h : ((throw e : IO α) >>= k) s = .ok b t) : False := by
  obtain ⟨_, _, herr, _⟩ := eio_bind_ok h
  exact eio_throw_absurd herr

/-- Both the audience and the complete command are retained across the exchange. -/
public abbrev Request := Route × Command

/-- Values exchanged by the worker and capacity service. -/
public abbrev Value := AuthorityCall.Value Request Reply

/-- Synchronous communications of the two projected roles. -/
public abbrev Label := Cfg.TrLabel.{0} AuthorityCall.Role Empty

@[expose] public def answers (call : Call) (s t : Token) (q : Request) (r : Reply) : Prop :=
  call q.1 q.2 s = .ok r t ∧ q.2.accepts r

/-- Project the shared request and reply choreography at one IO boundary. -/
public abbrev network : LTS (AuthorityCall.Configuration Request Reply) Label :=
  AuthorityCall.serviceLts

variable {call : Call} {s t : Token} {q : Request} {r : Reply}

/-- Invert every terminated run. The worker received a matching answer and
the service cell holds the complete request, even on refusal. -/
public theorem completed_trace {events : List Label} {old : Value} {final}
    (run : network.MTr (AuthorityCall.initial (answers call s t) q old) events final)
    (done : ∀ role, final.net role = .nil) :
    ∃ r, events = [.com .client .service (.request q : Value), .com .service .client (.response q r : Value)] ∧
      final.store .client () = .response q r ∧ final.store .service () = .request q ∧
      call q.1 q.2 s = .ok r t ∧ q.2.accepts r :=
  AuthorityCall.service_completed_trace (answers := answers call s t) run done

/-- Both roles terminate and the worker sees this reply, independently of
the previous service cell. -/
public def Delivered (call : Call) (s t : Token) (q : Request) (r : Reply) : Prop :=
  ∀ old : Value, ∃ events final, network.MTr (AuthorityCall.initial (answers call s t) q old) events final ∧
    (∀ role, final.net role = .nil) ∧ final.store .client () = .response q r

/-- A delivered answer is exactly a normal return of this operation with
the matching reply constructor. -/
public theorem exchange_iff : Delivered call s t q r ↔
    call q.1 q.2 s = .ok r t ∧ q.2.accepts r := by
  constructor
  · intro delivered
    obtain ⟨_, _, run, done, heard⟩ := delivered (.request q)
    obtain ⟨_, _, stored, _, returned⟩ := completed_trace run done
    cases stored.symm.trans heard
    exact returned
  · intro returned old
    obtain ⟨final, run, heard, done⟩ := AuthorityCall.service_trace
      (answers := answers call s t) (request := q) (reply := r) returned old
    exact ⟨_, final, run, done, heard⟩

/-- An error cannot justify any completed answer at any output token.
The worker can still observe a cut while waiting. -/
public theorem error_cut {e : IO.Error} (failed : call q.1 q.2 s = .error e t) :
    (∀ u r, ¬ Delivered call s u q r) ∧
    (AuthorityCall.caller q (fun r => ∃ u, Delivered call s u q r)).MTr .ready
      [.call q, .cut q] .uncertain := by
  refine ⟨?_, .stepL ⟨.request, rfl⟩ (.stepL ⟨.transportCut, rfl⟩ .refl)⟩
  intro u r delivered
  cases failed.symm.trans (exchange_iff.mp delivered).1

/-- The worker's launch journal returns each claim outcome exactly when
the corresponding response can be delivered for this dispatch and claim source. -/
public theorem claim_iff (route : Route) (handle : DispatchHandle) (result : Agent.Recovery.Claim)
    (source : ClaimSource := .direct) :
    (route.journal call source).claim handle.key handle.dispatch s = .ok result t ↔
      Delivered call s t (route, source.command handle) (.claim result) := by
  rw [exchange_iff]
  simp only [Route.journal]
  cases hcall : call route (source.command handle) s with
  | error =>
    rw [EIO.bind_of_error _ hcall]
    simp
  | ok reply u =>
    rw [EIO.bind_of_ok _ hcall]
    cases reply with
    | claim v =>
      constructor
      · intro h
        obtain ⟨rfl, rfl⟩ := eio_pure_ok h
        cases source <;> exact ⟨rfl, rfl⟩
      · rintro ⟨heq, _⟩
        cases heq
        exact eio_pure _ _
    | _ => exact iff_of_false (fun h => eio_throw_absurd h) (by simp)

open Hydra.Agent.ExecutionAuthority Hydra.Completion

/-- A fresh Start acquired permission through the configured source
between the locked read and the handoff for this exact dispatch. -/
public theorem start_claim {route : Route} {source : ClaimSource} {handle : DispatchHandle}
    {worker : Worker UInt64 UInt64 String Output}
    (uses : UsesJournal worker route call source) (ok : worker.start handle s = .ok .started t) :
    ∃ u v, Delivered call u v (route, source.command handle) (.claim .acquired) ∧
      worker.Handoff handle s u v t := by
  obtain ⟨journal, ordinary⟩ := uses
  obtain ⟨u, v, acquired, post⟩ :=
    Worker.start_handoff ok (by simp [Worker.Journaled, journal])
  simp [Worker.Acquired, ordinary, journal] at acquired
  exact ⟨u, v, (claim_iff route handle _ source).mp acquired, post⟩

/-- The typed reply alone cannot attest the instance. A call ignoring the
request reports acquisition even to two distinct worker instances. -/
public theorem blind_claim (route : Route) (h : DispatchHandle) (s : Token)
    {i j : Agent.WorkerInstance} (different : i ≠ j) :
    let blind : Call := fun _ _ => pure (.claim .acquired)
    Command.claimAt h i ≠ Command.claimAt h j ∧
    (route.journal blind (.bound i)).claim h.key h.dispatch s = .ok .acquired s ∧
    (route.journal blind (.bound j)).claim h.key h.dispatch s = .ok .acquired s := by
  exact ⟨by simp [different],
    (claim_iff route h _ (.bound i)).mpr (exchange_iff.mpr ⟨eio_pure _ _, rfl⟩),
    (claim_iff route h _ (.bound j)).mpr (exchange_iff.mpr ⟨eio_pure _ _, rfl⟩)⟩

/-- A single held permission, with no competing changes. Only the claim
request for this example is submitted to the authority. -/
public def claimOnce (used : Bool) (_ : Request) : Reply × Bool :=
  (.claim (if used then .alreadyClaimed else .acquired), true)

/-- The first claim commits and its reply is lost. Retrying the exact
request returns no permission. A transport replaying the earlier reply
instead would make the worker's journal report acquisition. -/
public theorem lost_claim (route : Route) (handle : DispatchHandle) (s : Token)
    (source : ClaimSource := .direct) :
    let q : Request := (route, source.command handle)
    let replay : Call := fun _ _ => pure (claimOnce false q).1
    let retry : Call := fun _ _ => pure (claimOnce true q).1
    (∃ events : List (Option (AuthorityCall.Event Request Reply)),
      events.filterMap id = [.call q, .cut q, .call q, .response q (.claim .alreadyClaimed)] ∧
      (AuthorityCall.network claimOnce q Eq).MTr (false, .ready) events
        (true, .answered (.claim .alreadyClaimed))) ∧
    (route.journal retry source).claim handle.key handle.dispatch s = .ok .alreadyClaimed s ∧
    (route.journal replay source).claim handle.key handle.dispatch s = .ok .acquired s := by
  intro q replay retry
  refine ⟨?_, (claim_iff route handle _ source).mpr (exchange_iff.mpr ⟨eio_pure _ _, by cases source <;> rfl⟩),
    (claim_iff route handle _ source).mpr (exchange_iff.mpr ⟨eio_pure _ _, by cases source <;> rfl⟩)⟩
  exact AuthorityCall.recovered_reply_trace (perform := claimOnce) (request := q) (advance := Eq)
    false true true (.claim .acquired) (.claim .alreadyClaimed) rfl rfl rfl

/-- A claim answered by the configured service passed the route and claimant
checks, then used the exact dispatch and any supplied instance. -/
public theorem served_claim {route submitted : Route} {observe : IO (String × Option String)}
    {ledger : ReservedStore} {direct : Agent.Recovery.DirectJournal}
    {handle : DispatchHandle} {result : Agent.Recovery.Claim}
    (source : ClaimSource)
    (delivered : Delivered (serve route observe ledger direct) s t
      (submitted, source.command handle) (.claim result)) :
    submitted = route ∧ direct.scope = route.scope ∧ handle.dispatch.claimant = route.claimant ∧
    ∃ u, observe s = .ok (route.history, some route.scope) u ∧
      (match source with
       | .direct => direct.journal.claim handle.key handle.dispatch
       | .bound i => direct.claimAt i handle.key handle.dispatch) u = .ok result t := by
  have ok := (exchange_iff.mp delivered).1
  cases source <;> simp only [ClaimSource.command, serve, Command.handle?] at ok
  all_goals
    obtain ⟨observed, u, read, rest⟩ := eio_bind_ok ok
    split at rest
    · rename_i guard
      simp only [Bool.and_eq_true, beq_iff_eq] at guard
      split at rest
      · rename_i claimant
        obtain ⟨value, v, claim, finished⟩ := eio_bind_ok rest
        obtain ⟨heq, rfl⟩ := eio_pure_ok finished
        cases heq
        obtain ⟨⟨⟨⟨⟨⟨matched, scope⟩, _⟩, _⟩, _⟩, _⟩, observed⟩ := guard
        exact ⟨matched, scope, eq_of_beq claimant, u, observed ▸ read, claim⟩
      · exact False.elim (eio_bind_throw_absurd rest)
    · exact False.elim (eio_bind_throw_absurd rest)

variable {route submitted : Route} {observe : IO (String × Option String)}
  {ledger : ReservedStore} {direct : Agent.Recovery.DirectJournal} {handle : DispatchHandle}

private theorem checked_attempt {journal : Agent.Recovery.Journal UInt64 UInt64 String}
    {allowUnused : Bool}
    (checked : checkAttempt journal handle allowUnused s = .ok () t) :
    ∃ p, journal.read handle.key handle.dispatch s = .ok p t ∧
      (p = .claimed ∨ p = .retiredClaimed ∨ allowUnused = true ∧ p = .retiredUnused) := by
  unfold checkAttempt at checked
  obtain ⟨p, u, read, rest⟩ := eio_bind_ok checked
  cases p <;> cases allowUnused <;> first
    | (obtain ⟨_, rfl⟩ := eio_pure_ok rest; exact ⟨_, read, by simp⟩)
    | exact False.elim (eio_throw_absurd rest)

/-- Even a stale decision receipt requires a claim for this full dispatch.
The ledger sees the original decision and assignment immediately after the read. -/
public theorem served_resolve {decision : Outcome} {result : Authorized.ResolveResult}
    (delivered : Delivered (serve route observe ledger direct) s t
      (submitted, .resolve handle decision) (.resolve result)) :
    submitted = route ∧ direct.scope = route.scope ∧ handle.dispatch.claimant = route.claimant ∧
    ∃ u v p, observe s = .ok (route.history, some route.scope) u ∧
      direct.journal.read handle.key handle.dispatch u = .ok p v ∧
      (p = .claimed ∨ p = .retiredClaimed) ∧
      ledger.resolve handle.key handle.dispatch.claimant handle.dispatch.assignment decision v =
        .ok result t := by
  have ok := (exchange_iff.mp delivered).1
  simp only [serve, Command.handle?] at ok
  obtain ⟨observed, u, read, rest⟩ := eio_bind_ok ok
  split at rest <;> [skip; exact False.elim (eio_bind_throw_absurd rest)]
  rename_i guard
  simp only [Bool.and_eq_true, beq_iff_eq] at guard
  obtain ⟨⟨⟨⟨⟨⟨matched, scope⟩, _⟩, _⟩, _⟩, _⟩, observed⟩ := guard
  split at rest <;> [skip; exact False.elim (eio_bind_throw_absurd rest)]
  rename_i claimant
  obtain ⟨⟨⟩, v, checked, rest⟩ := eio_bind_ok rest
  obtain ⟨p, permission, allowed⟩ := checked_attempt checked
  obtain ⟨_, _, resolved, finished⟩ := eio_bind_ok rest
  obtain ⟨heq, rfl⟩ := eio_pure_ok finished
  cases heq
  exact ⟨matched, scope, eq_of_beq claimant, u, v, p, observed ▸ read, permission,
    by simpa using allowed, resolved⟩

/-- A release can also follow unused retirement. For a used permission,
whole-attempt quiescence remains the caller's responsibility. -/
public theorem served_release {result : Bool}
    (delivered : Delivered (serve route observe ledger direct) s t
      (submitted, .release handle) (.release result)) :
    submitted = route ∧ direct.scope = route.scope ∧ handle.dispatch.claimant = route.claimant ∧
    ∃ u v p, observe s = .ok (route.history, some route.scope) u ∧
      direct.journal.read handle.key handle.dispatch u = .ok p v ∧
      (p = .claimed ∨ p = .retiredClaimed ∨ p = .retiredUnused) ∧
      ledger.release handle.key handle.dispatch.assignment v = .ok result t := by
  have ok := (exchange_iff.mp delivered).1
  simp only [serve, Command.handle?] at ok
  obtain ⟨observed, u, read, rest⟩ := eio_bind_ok ok
  split at rest <;> [skip; exact False.elim (eio_bind_throw_absurd rest)]
  rename_i guard
  simp only [Bool.and_eq_true, beq_iff_eq] at guard
  obtain ⟨⟨⟨⟨⟨⟨matched, scope⟩, _⟩, _⟩, _⟩, _⟩, observed⟩ := guard
  split at rest <;> [skip; exact False.elim (eio_bind_throw_absurd rest)]
  rename_i claimant
  obtain ⟨⟨⟩, v, checked, rest⟩ := eio_bind_ok rest
  obtain ⟨p, permission, allowed⟩ := checked_attempt checked
  obtain ⟨_, _, released, finished⟩ := eio_bind_ok rest
  obtain ⟨heq, rfl⟩ := eio_pure_ok finished
  cases heq
  exact ⟨matched, scope, eq_of_beq claimant, u, v, p, observed ▸ read, permission,
    by simpa using allowed, released⟩

end Hydra.Protocol.NamedAuthority
