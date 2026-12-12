module

public import Hydra.Agent.NamedAuthority
public import Hydra.Protocol.AuthorityCall
import Hydra.EST
import all Hydra.Protocol.AuthorityCall
import all Hydra.Agent.NamedAuthority
import all Init.System.ST
import all Init.System.IO

/-!
One direct worker call to its reservation authority. The projected endpoints
describe successful delivery at the typed interface. An IO error at the
caller supplies no evidence about whether the service acted.
-/

namespace Hydra.Protocol.NamedAuthority

open Hydra.Agent.NamedAuthority
open Hydra.Agent.Control (DispatchHandle)
open Cslib Cslib.StatefulProcesses

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- Both the audience and the complete command are retained across the exchange. -/
public abbrev Request := Route × Command

/-- Values exchanged by the worker and capacity service. -/
public abbrev Value := AuthorityCall.Value Request Reply

/-- Synchronous communications of the two projected roles. -/
public abbrev Label := Cfg.TrLabel AuthorityCall.Role Value Empty

private def answers (call : Call) (s t : Token) (q : Request) (r : Reply) : Prop :=
  call q.1 q.2 s = .ok r t ∧ q.2.accepts r

/-- Project the shared request and reply choreography at one IO boundary. -/
public def network (call : Call) (s t : Token) :=
  AuthorityCall.serviceLts (answers call s t)

variable {call : Call} {s t : Token} {q : Request} {r : Reply}

/-- Invert every terminated run. The worker received a matching answer and
the service cell holds the complete request, even on refusal. -/
public theorem completed_trace {events : List Label} {old : Value} {final}
    (run : (network call s t).MTr (AuthorityCall.initial q old) events final)
    (done : ∀ role, final.net role = .nil) :
    ∃ r, events = [.com .client .service (.request q), .com .service .client (.response q r)] ∧
      final.store .client () = .response q r ∧ final.store .service () = .request q ∧
      call q.1 q.2 s = .ok r t ∧ q.2.accepts r :=
  AuthorityCall.service_completed_trace (answers := answers call s t) run done

/-- Both roles terminate and the worker sees this reply, independently of
the previous service cell. -/
public def Delivered (call : Call) (s t : Token) (q : Request) (r : Reply) : Prop :=
  ∀ old : Value, ∃ events final, (network call s t).MTr (AuthorityCall.initial q old) events final ∧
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
the corresponding response can be delivered for this dispatch. -/
public theorem claim_iff (route : Route) (handle : DispatchHandle) (result : Agent.Recovery.Claim) :
    (route.journal call).claim handle.key handle.dispatch s = .ok result t ↔
      Delivered call s t (route, .claim handle) (.claim result) := by
  rw [exchange_iff]
  simp only [Route.journal]
  erw [EST.bind_apply (x := call route (.claim handle))]
  cases call route (.claim handle) s with
  | error => simp
  | ok reply u =>
    cases reply with
    | claim v =>
      change EST.Out.ok v u = EST.Out.ok result t ↔ _
      simp [Command.accepts]
    | _ => exact iff_of_false (by intro h; cases h) (by simp)

/-- A single held permission, with no competing changes. Only the claim
request for this example is submitted to the authority. -/
public def claimOnce (used : Bool) (_ : Request) : Reply × Bool :=
  (.claim (if used then .alreadyClaimed else .acquired), true)

/-- The first claim commits and its reply is lost. Retrying the exact
request returns no permission. A transport replaying the earlier reply
instead would make the worker's journal report acquisition. -/
public theorem lost_claim (route : Route) (handle : DispatchHandle) (s : Token) :
    let q : Request := (route, .claim handle)
    let replay : Call := fun _ _ => pure (claimOnce false q).1
    let retry : Call := fun _ _ => pure (claimOnce true q).1
    (∃ events : List (Option (AuthorityCall.Event Request Reply)),
      events.filterMap id = [.call q, .cut q, .call q, .response q (.claim .alreadyClaimed)] ∧
      (AuthorityCall.network claimOnce q Eq).MTr (false, .ready) events
        (true, .answered (.claim .alreadyClaimed))) ∧
    (route.journal retry).claim handle.key handle.dispatch s = .ok .alreadyClaimed s ∧
    (route.journal replay).claim handle.key handle.dispatch s = .ok .acquired s := by
  intro q replay retry
  refine ⟨?_, (claim_iff ..).mpr (exchange_iff.mpr ⟨rfl, rfl⟩),
    (claim_iff ..).mpr (exchange_iff.mpr ⟨rfl, rfl⟩)⟩
  exact AuthorityCall.recovered_reply_trace (perform := claimOnce) (request := q) (advance := Eq)
    false true true (.claim .acquired) (.claim .alreadyClaimed) rfl rfl rfl

open Hydra.Completion

/-- A claim answered by the configured service passed the route and claimant
checks, then called the launch journal for this exact dispatch. -/
public theorem served_claim {route submitted : Route} {observe : IO (String × Option String)}
    {ledger : ReservedStore} {direct : Agent.Recovery.DirectJournal}
    {handle : DispatchHandle} {result : Agent.Recovery.Claim}
    (delivered : Delivered (serve route observe ledger direct) s t
      (submitted, .claim handle) (.claim result)) :
    submitted = route ∧ direct.scope = route.scope ∧ handle.dispatch.claimant = route.claimant ∧
    ∃ u, observe s = .ok (route.history, some route.scope) u ∧
      direct.journal.claim handle.key handle.dispatch u = .ok result t := by
  have ok := (exchange_iff.mp delivered).1
  simp only [serve, Command.handle?] at ok
  obtain ⟨observed, u, read, rest⟩ := EST.bind_ok.mp ok
  split at rest
  · rename_i guard
    simp only [Bool.and_eq_true, beq_iff_eq] at guard
    split at rest
    · rename_i claimant
      obtain ⟨value, v, claim, finished⟩ := EST.bind_ok.mp rest
      change EST.Out.ok (Reply.claim value) v = EST.Out.ok (Reply.claim result) t at finished
      obtain ⟨eq, rfl⟩ := EST.Out.ok.inj finished
      cases eq
      obtain ⟨⟨⟨⟨⟨⟨matched, scope⟩, _⟩, _⟩, _⟩, _⟩, observed⟩ := guard
      exact ⟨matched, scope, eq_of_beq claimant, u, observed ▸ read, claim⟩
    · cases rest
  · cases rest

end Hydra.Protocol.NamedAuthority
