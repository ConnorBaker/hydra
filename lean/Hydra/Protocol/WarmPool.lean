module

public import Cslib.Languages.Mech.Choreography.Basic
public import Cslib.Languages.StatefulProcesses.Network
public import Hydra.Controller.WarmPool.Verified
import Hydra.Protocol.EndpointSteps
import all Init.System.IO
import all Init.System.ST

/-!
Activation and contraction of one named worker. The scaler participates in every message.
The two services cannot exchange messages independently of it. A projected
trace presupposes agreement on a transcript. The reconciler supplies the
observations and the order between gate changes and provider writes.
-/

namespace Hydra.Protocol.WarmPool

open Cslib Cslib.StatefulProcesses EndpointSteps
open Hydra.Controller.WarmPool

/-- Independent observations come from the ledger and the fleet provider. -/
public inductive Role where
  /-- Reconcile one worker at a time. -/
  | scaler
  /-- Supply charge and launch gate observations. -/
  | ledger
  /-- Supply desired replica state, version and serving instance. -/
  | provider
  deriving DecidableEq

/-- Request arguments and observed answers at the typed interfaces. -/
public inductive Message where
  /-- Ask the ledger about a particular worker. -/
  | demand (claimant : UInt64)
  /-- Return charge presence, admitted instance and grant count together. -/
  | observedDemand (demand : Demand)
  /-- Read the provider state for this worker. -/
  | inspect (claimant : UInt64)
  /-- Return the provider version, desired state and serving instance. -/
  | inspected (view : View)
  /-- Request closure against the observed grant count. -/
  | close (claimant : UInt64) (generation : Nat)
  /-- Report whether the ledger accepted closure. -/
  | closed (accepted : Bool)
  /-- Request zero or one replica against the observed provider version. -/
  | set (claimant : UInt64) (version : String) (desired : Bool)
  /-- Confirm acceptance of the conditional provider write. -/
  | acknowledged
  /-- Ask the ledger to admit the serving instance of this worker. -/
  | reopen (claimant : UInt64) (worker : Agent.WorkerInstance)
  /-- Confirm that the ledger has reopened the gate. -/
  | reopened

/-- Every request and response includes the scaler in its rendezvous. -/
@[expose] public def Message.roles : Message → Role × Role
  | .demand _ | .close .. | .reopen .. => (.scaler, .ledger)
  | .observedDemand _ | .closed _ | .reopened => (.ledger, .scaler)
  | .inspect _ | .set .. => (.scaler, .provider)
  | .inspected _ | .acknowledged => (.provider, .scaler)

public abbrev Global := Languages.Mech.Choreography Role Unit Message Empty Empty Empty
public abbrev Endpoint := Process Role Unit Message Empty Empty Empty
public abbrev Configuration := Cfg Role Unit Message Empty Empty Empty
public abbrev Label := Cfg.TrLabel Role Message Empty
public abbrev Store := Mech.GlobalStore Role Unit Message

/-- The literal choreography selected by a transcript. -/
@[expose] public def exchange (messages : List Message) : Global :=
  messages.foldr (fun m rest => .pre (.com m.roles.1 (.val m) m.roles.2 ()) rest) .nil

private def localStep (role sender receiver : Role) (m : Message) (rest : Endpoint) : Endpoint :=
  if role = sender then .pre (.sendValue receiver (.val m)) rest
  else if role = receiver then .pre (.recvValue sender ()) rest
  else rest

/-- A participant skips exchanges between the other two roles. -/
public def project (role : Role) : Global → Option Endpoint
  | .nil => some .nil
  | .pre (.com sender (.val m) receiver ()) rest =>
    if sender = receiver then none else (project role rest).map (localStep role sender receiver m)
  | _ => none

/-- Local programs for the scaler and its two independent services. -/
public def endpoint (messages : List Message) (role : Role) : Endpoint :=
  messages.foldr (fun m => localStep role m.roles.1 m.roles.2 m) .nil

private theorem distinct (m : Message) : m.roles.1 ≠ m.roles.2 := by cases m <;> simp [Message.roles]

/-- Each local program is a projection of the same global choreography. -/
public theorem endpoint_projection (messages : List Message) (role : Role) :
    project role (exchange messages) = some (endpoint messages role) := by
  induction messages with
  | nil => rfl
  | cons m tail ih =>
    change project role (.pre (.com m.roles.1 (.val m) m.roles.2 ()) (exchange tail)) =
      some (localStep role m.roles.1 m.roles.2 m (endpoint tail role))
    simp [project, distinct, ih]

/-- Synchronous communication by the projected roles. -/
public def network : LTS Configuration Label :=
  Cfg.lts (fun _ => false) (fun f => f.elim)

/-- Sender and receiver for this value. -/
public def Message.label (m : Message) : Label := .com m.roles.1 m.roles.2 m

variable {messages : List Message} {m : Message} {store : Store}

private theorem resume :
    endpoint messages = Function.update (Function.update (endpoint (m :: messages))
      m.roles.1 (endpoint messages m.roles.1)) m.roles.2 (endpoint messages m.roles.2) := by
  funext role
  by_cases receiver : role = m.roles.2
  · rw [receiver, Function.update_self]
  by_cases sender : role = m.roles.1
  · rw [Function.update_of_ne receiver, sender, Function.update_self]
  · simp [Function.update_of_ne, receiver, sender, endpoint, localStep]

private theorem head :
    network.Tr ⟨endpoint (m :: messages), store⟩ m.label
      ⟨endpoint messages, store[(m.roles.2, ()) := m]⟩ := by
  refine .com (Network.Tr.com (prP := endpoint messages m.roles.1)
    (prQ := endpoint messages m.roles.2) ?_ ?_ resume) .val rfl
  · simp only [endpoint, List.foldr_cons, localStep, ite_true]; exact .pre
  · simp only [endpoint, List.foldr_cons, localStep, ite_eq_right (Ne.symm (distinct m))]
    exact .pre

/-- Any supplied transcript can be delivered, even one unsupported by the
reconciler. The terminating programs leave no further actions. -/
public theorem trace (messages : List Message) (store : Store) :
    ∃ final, network.MTr ⟨endpoint messages, store⟩ (messages.map Message.label) final ∧
      ∀ role, final.net role = .nil := by
  induction messages generalizing store with
  | nil => exact ⟨_, .refl, fun _ => rfl⟩
  | cons m tail ih =>
    obtain ⟨final, run, done⟩ := ih (store[(m.roles.2, ()) := m])
    exact ⟨_, .stepL head run, done⟩

private theorem external {role act next}
    (step : Process.lts.Tr (endpoint messages role) act next) : act.isInternal = false := by
  induction messages with
  | nil => cases step
  | cons m tail ih =>
    change Process.lts.Tr (localStep role m.roles.1 m.roles.2 m (endpoint tail role)) act next at step
    unfold localStep at step
    split at step
    · cases step; rfl
    split at step
    · cases step; rfl
    exact ih step

private theorem via_scaler {sender receiver value next}
    (send : Process.lts.Tr (endpoint messages sender) (.sendValue receiver value) next) :
    sender = .scaler ∨ receiver = .scaler := by
  induction messages with
  | nil => cases send
  | cons m tail ih =>
    change Process.lts.Tr (localStep sender m.roles.1 m.roles.2 m (endpoint tail sender)) _ _ at send
    unfold localStep at send
    split at send
    · cases send; subst sender; cases m <;> simp [Message.roles]
    split at send
    · cases send
    exact ih send

private theorem only {l : Label} {final}
    (step : network.Tr ⟨endpoint (m :: messages), store⟩ l final) :
    l = m.label ∧ final = ⟨endpoint messages, final.store⟩ := by
  change Cfg.Tr _ _ _ _ _ at step
  cases l with
  | «local» => exact (no_local (fun _ _ _ a => external a) step).elim
  | sel _ _ v => cases v
  | com sender receiver _ =>
    cases step with
    | com net ev write =>
      cases net with
      | com send recv hn =>
        have center : m.roles.1 = .scaler ∨ m.roles.2 = .scaler := by cases m <;> simp [Message.roles]
        have involved := via_scaler send
        have hit : sender = m.roles.1 ∨ sender = m.roles.2 ∨
            receiver = m.roles.1 ∨ receiver = m.roles.2 := by
          rcases involved with rfl | rfl <;> rcases center with h | h <;> simp [h]
        change Process.lts.Tr (localStep sender m.roles.1 m.roles.2 m (endpoint messages sender)) _ _ at send
        change Process.lts.Tr (localStep receiver m.roles.1 m.roles.2 m (endpoint messages receiver)) _ _ at recv
        rcases hit with rfl | rfl | rfl | rfl
        · simp only [localStep, ite_true] at send
          cases send
          simp only [localStep, ite_eq_right (Ne.symm (distinct m))] at recv
          cases recv
          cases ev
          exact ⟨rfl, cfg_eq (hn.trans resume.symm) rfl⟩
        · simp only [localStep, ite_eq_right (Ne.symm (distinct m))] at send
          cases send
        · simp only [localStep, ite_true] at recv
          cases recv
        · simp only [localStep, ite_eq_right (Ne.symm (distinct m))] at recv
          cases recv
          simp only [localStep, ite_true] at send
          cases send
          cases ev
          exact ⟨rfl, cfg_eq (hn.trans resume.symm) rfl⟩

/-- Every prefix follows the global order. In particular, neither service
can bypass the scaler to complete a later communication while a close is
still pending. -/
public theorem residual {events final}
    (run : network.MTr ⟨endpoint messages, store⟩ events final) :
    ∃ prior rest, messages = prior ++ rest ∧ events = prior.map Message.label ∧
      final.net = endpoint rest := by
  induction messages generalizing events store with
  | nil =>
    cases run with
    | refl => exact ⟨[], [], rfl, rfl, rfl⟩
    | stepL first _ => exact (no_step (fun _ => rfl) first).elim
  | cons m tail ih =>
    cases run with
    | refl => exact ⟨[], _, rfl, rfl, rfl⟩
    | stepL first more =>
      obtain ⟨rfl, net⟩ := only first
      rw [net] at more
      obtain ⟨prior, rest, eq, labels, programs⟩ := ih more
      exact ⟨m :: prior, rest, by simp [eq], by simp [labels], programs⟩

/-- A terminating projection cannot skip a communication. -/
public theorem completed_trace {events final}
    (run : network.MTr ⟨endpoint messages, store⟩ events final)
    (done : ∀ role, final.net role = .nil) : events = messages.map Message.label := by
  obtain ⟨prior, rest, eq, labels, programs⟩ := residual run
  cases rest with
  | nil => simpa [eq] using labels
  | cons m tail =>
    have stop := done m.roles.1
    simp [programs, endpoint, localStep] at stop

/-- The call arguments of one contraction, including both write guards.
A negative close is represented so the omitted-check example can be run. -/
@[expose] public def contraction (worker : Worker) (demand : Demand) (view : View)
    (closed : Bool) : List Message :=
  [.demand worker.claimant, .observedDemand demand,
   .inspect worker.claimant, .inspected view,
   .close worker.claimant demand.generation, .closed closed,
   .set worker.claimant view.version false, .acknowledged]

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {ledger : Ledger} {provider : Provider} {graceMs : Nat} {clock : IO Nat}
    {worker : Worker} {since idle : Option Idle} {s t : Token}

/-- A successful request for zero replicas selects a transcript. The clock
read is local. The observed grant generation guards the close, and the
observed provider version guards the subsequent write for this claimant.
The acknowledgment says nothing about actual replica termination. -/
public theorem scaledDown_trace
    (ok : reconcile ledger provider graceMs clock worker since s = .ok (idle, .scaledDown) t) :
    ∃ demand now view u c v w,
      ledger.observe worker.claimant s = .ok demand u ∧ clock u = .ok now c ∧
      provider.observe worker.claimant c = .ok view v ∧
      ledger.closeIdle worker.claimant demand.generation v = .ok true w ∧
      provider.set worker.claimant view.version false w = .ok () t ∧
      ∀ store : Store, ∃ final,
        let messages := contraction worker demand view true
        network.MTr ⟨endpoint messages, store⟩ (messages.map Message.label) final ∧
          ∀ role, final.net role = .nil := by
  obtain ⟨demand, now, view, u, c, v, w, observed, sampled, inspected, closed, written⟩ := scaledDown ok
  exact ⟨demand, now, view, u, c, v, w, observed, sampled, inspected, closed, written,
    trace (contraction worker demand view true)⟩

/-- Omitting the guard admits literal communication of a write after a
refused close. Those same observations exclude a successful contraction
at every output state of this invocation. -/
public theorem refused_close {demand : Demand} {view : View} {now : Nat} {u c v w : Token}
    (observed : ledger.observe worker.claimant s = .ok demand u) (sampled : clock u = .ok now c)
    (inspected : provider.observe worker.claimant c = .ok view v)
    (refused : ledger.closeIdle worker.claimant demand.generation v = .ok false w) :
    let messages := contraction worker demand view false
    (∀ store : Store, ∃ final, network.MTr ⟨endpoint messages, store⟩
      (messages.map Message.label) final ∧ ∀ role, final.net role = .nil) ∧
    ∀ idle t, reconcile ledger provider graceMs clock worker since s ≠ .ok (idle, .scaledDown) t := by
  refine ⟨trace _, ?_⟩
  intro idle t ok
  obtain ⟨_, _, _, _, _, _, _, read, time, current, closed, _⟩ := scaledDown ok
  cases observed.symm.trans read
  cases sampled.symm.trans time
  cases inspected.symm.trans current
  cases refused.symm.trans closed

/-- Recheck the requested worker after writing one desired replica and
before opening its launch gate. -/
@[expose] public def activation (worker : Worker) (demand : Demand) (view fresh : View)
    (i : Agent.WorkerInstance) : List Message :=
  [.demand worker.claimant, .observedDemand demand,
   .inspect worker.claimant, .inspected view,
   .set worker.claimant view.version true, .acknowledged,
   .inspect worker.claimant, .inspected fresh,
   .reopen worker.claimant i, .reopened]

/-- Successful activation selects a transcript with a second provider
observation. Reopening uses the instance in that fresh observation. -/
public theorem activated_trace
    (ok : reconcile ledger provider graceMs clock worker since s = .ok (idle, .activated) t) :
    ∃ demand now view fresh u c v p q,
      ledger.observe worker.claimant s = .ok demand u ∧ clock u = .ok now c ∧
      provider.observe worker.claimant c = .ok view v ∧
      (worker.baseline = true ∨ demand.charged = true) ∧
      provider.set worker.claimant view.version true v = .ok () p ∧
      provider.observe worker.claimant p = .ok fresh q ∧
      fresh.desired = true ∧ fresh.ready = true ∧ fresh.version ≠ view.version ∧
      ∃ i, fresh.serving = some i ∧ ledger.reopen worker.claimant i q = .ok () t ∧
      ∀ store : Store, ∃ final,
        let messages := activation worker demand view fresh i
        network.MTr ⟨endpoint messages, store⟩ (messages.map Message.label) final ∧
          ∀ role, final.net role = .nil := by
  obtain ⟨d, n, x, y, u, c, v, p, q, read, tick, inspect, needed, write, next, desired,
    ready, changed, i, serving, reopened⟩ := activated ok
  exact ⟨d, n, x, y, u, c, v, p, q, read, tick, inspect, needed, write, next, desired,
    ready, changed, i, serving, reopened, trace (activation worker d x y i)⟩

/-- Literal projection can send an unrelated instance. Such a transcript
differs from every activation using the serving instance it inspected. -/
public theorem wrong_instance {demand : Demand} {view fresh : View} {i : Agent.WorkerInstance}
    (wrong : fresh.serving ≠ some i) :
    let messages := activation worker demand view fresh i
    (∀ store : Store, ∃ final, network.MTr ⟨endpoint messages, store⟩
      (messages.map Message.label) final ∧ ∀ role, final.net role = .nil) ∧
    ∀ d x (y : View) j, y.serving = some j → messages ≠ activation worker d x y j := by
  refine ⟨trace _, ?_⟩
  intro d x y j serving equal
  simp [activation] at equal
  obtain ⟨_, _, _, rfl, rfl⟩ := equal
  exact wrong serving

end Hydra.Protocol.WarmPool
