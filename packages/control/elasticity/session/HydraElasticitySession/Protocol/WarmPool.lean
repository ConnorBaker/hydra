module

public import Cslib.Languages.Mech.Choreography.Basic
public import Cslib.Languages.StatefulProcesses.Network
public import HydraElasticity.WarmPool
public import HydraSessions.Transcript

/-!
Activation and contraction of one named worker. The scaler participates in every message.
The two services cannot exchange messages independently of it. A projected
trace presupposes agreement on a transcript. The reconciler supplies the
observations and the order between gate changes and provider writes.
-/

namespace Hydra.Protocol.WarmPool

open Cslib Cslib.StatefulProcesses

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

open _root_.Hydra.Sessions

/-- Transcript specification for scaler-mediated warm-pool exchanges. -/
@[expose] public def spec : Transcript.Spec Role Message where
  roles := Message.roles
  distinct m := by cases m <;> simp [Message.roles]
  hub := .scaler
  viaHub m := by cases m <;> simp [Message.roles]

/-- Global choreography type for warm-pool turns. -/
public abbrev Global := Languages.Mech.Choreography Role (Transcript.sig Role Message) Empty Empty
/-- Projected local process type for a warm-pool participant. -/
public abbrev Endpoint := Process Role (Transcript.localSig Message) Empty Empty
/-- Synchronous configuration of a warm-pool network. -/
public abbrev Configuration := Cfg Role (Transcript.sig Role Message) Empty Empty
/-- Synchronous transition label for a warm-pool network. -/
public abbrev Label := Cfg.TrLabel.{0} Role Empty
/-- Private stores of all warm-pool participants. -/
public abbrev Store := (Transcript.sig Role Message).Store

/-- The literal choreography selected by a transcript. -/
@[expose] public def exchange (messages : List Message) : Global :=
  spec.exchange messages

/-- A participant skips exchanges between the other two roles. -/
public abbrev project (role : Role) : Global → Option Endpoint :=
  StraightLine.project role

/-- Local programs for the scaler and its two independent services. -/
@[expose] public def endpoint (messages : List Message) (role : Role) : Endpoint :=
  spec.endpoint messages role

/-- Each local program is a projection of the same global choreography. -/
public theorem endpoint_projection (messages : List Message) (role : Role) :
    project role (exchange messages) = some (endpoint messages role) :=
  spec.endpoint_projection messages role

/-- Synchronous communication by the projected roles. -/
@[expose] public def network : LTS Configuration Label :=
  Cfg.lts

/-- Sender and receiver for this value. -/
@[expose] public def Message.label (m : Message) : Label :=
  .com m.roles.1 m.roles.2 m

variable {messages : List Message} {store : Store}

/-- Any supplied transcript can be delivered, even one unsupported by the
reconciler. The terminating programs leave no further actions. -/
public theorem trace (messages : List Message) (store : Store) :
    ∃ final, network.MTr ⟨endpoint messages, store⟩ (messages.map Message.label) final ∧
      ∀ role, final.net role = .nil :=
  let ⟨final, run, _, done⟩ := spec.trace messages store
  ⟨final, run, done⟩

/-- Every prefix follows the global order. In particular, neither service
can bypass the scaler to complete a later communication while a close is
still pending. -/
public theorem residual {events final}
    (run : network.MTr ⟨endpoint messages, store⟩ events final) :
    ∃ prior rest, messages = prior ++ rest ∧ events = prior.map Message.label ∧
      final.net = endpoint rest :=
  spec.residual run

/-- A terminating projection cannot skip a communication. -/
public theorem completed_trace {events final}
    (run : network.MTr ⟨endpoint messages, store⟩ events final)
    (done : ∀ role, final.net role = .nil) : events = messages.map Message.label :=
  spec.completed_trace run done

/-- The call arguments of one contraction, including both write guards.
A negative close is represented so the omitted-check example can be run. -/
@[expose] public def contraction (worker : Worker) (demand : Demand) (view : View)
    (closed : Bool) : List Message :=
  [.demand worker.claimant, .observedDemand demand,
   .inspect worker.claimant, .inspected view,
   .close worker.claimant demand.generation, .closed closed,
   .set worker.claimant view.version false, .acknowledged]

/-- Recheck the requested worker after writing one desired replica and
before opening its launch gate. -/
@[expose] public def activation (worker : Worker) (demand : Demand) (view fresh : View)
    (i : Agent.WorkerInstance) : List Message :=
  [.demand worker.claimant, .observedDemand demand,
   .inspect worker.claimant, .inspected view,
   .set worker.claimant view.version true, .acknowledged,
   .inspect worker.claimant, .inspected fresh,
   .reopen worker.claimant i, .reopened]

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
