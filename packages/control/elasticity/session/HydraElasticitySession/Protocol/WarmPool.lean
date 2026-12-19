module

public import Cslib.Languages.Mech.Choreography.Basic
public import Cslib.Languages.StatefulProcesses.Network
public import HydraElasticity.WarmPool
public import HydraSessions.EndpointSteps
public import HydraSessions.Transcript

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

open _root_.Hydra.Sessions

/-- Local signature for each participant in the warm pool choreography. -/
public abbrev localSig : Mech.LocalSig :=
  Transcript.localSig Message

/-- Network signature for the warm pool choreography. -/
public abbrev sig : Mech.Sig Role :=
  Transcript.sig Role Message

/-- The single local state variable of each participant. -/
public abbrev cell : localSig.Var Message :=
  Transcript.cell

public abbrev Global := Languages.Mech.Choreography Role sig Empty Empty

public abbrev Endpoint := Process Role localSig Empty Empty

public abbrev Configuration := Cfg Role sig Empty Empty

public abbrev Label := Cfg.TrLabel.{0} Role Empty

public abbrev Store := sig.Store

/-- The literal choreography selected by a transcript. -/
@[expose] public def exchange (messages : List Message) : Global :=
  Transcript.exchange Message.roles (fun m => by cases m <;> simp [Message.roles]) messages

/-- A participant skips exchanges between the other two roles. -/
@[expose] public def project (role : Role) : Global → Option Endpoint :=
  StraightLine.project role

/-- Local programs for the scaler and its two independent services. -/
@[expose] public def endpoint (messages : List Message) (role : Role) : Endpoint :=
  Transcript.endpoint Message.roles (fun m => by cases m <;> simp [Message.roles]) messages role

/-- Each local program is a projection of the same global choreography. -/
public theorem endpoint_projection (messages : List Message) (role : Role) :
    project role (exchange messages) = some (endpoint messages role) :=
  Transcript.endpoint_projection Message.roles (fun m => by cases m <;> simp [Message.roles]) messages role

/-- Synchronous communication by the projected roles. -/
@[expose] public def network : LTS Configuration Label :=
  Cfg.lts

/-- Sender and receiver for this value. -/
@[expose] public def Message.label (m : Message) : Label :=
  .com m.roles.1 m.roles.2 m

variable {messages : List Message} {store : Store}

private theorem via_scaler (m : Message) :
    m.roles.1 = .scaler ∨ m.roles.2 = .scaler := by
  cases m <;> simp [Message.roles]

/-- Any supplied transcript can be delivered, even one unsupported by the
reconciler. The terminating programs leave no further actions. -/
public theorem trace (messages : List Message) (store : Store) :
    ∃ final, network.MTr ⟨endpoint messages, store⟩ (messages.map Message.label) final ∧
      ∀ role, final.net role = .nil :=
  let ⟨final, run, _, done⟩ :=
    Transcript.trace Message.roles (fun m => by cases m <;> simp [Message.roles]) messages store
  ⟨final, run, done⟩

/-- Every prefix follows the global order. In particular, neither service
can bypass the scaler to complete a later communication while a close is
still pending. -/
public theorem residual {events final}
    (run : network.MTr ⟨endpoint messages, store⟩ events final) :
    ∃ prior rest, messages = prior ++ rest ∧ events = prior.map Message.label ∧
      final.net = endpoint rest :=
  Transcript.residual Message.roles (fun m => by cases m <;> simp [Message.roles])
    .scaler via_scaler run

/-- A terminating projection cannot skip a communication. -/
public theorem completed_trace {events final}
    (run : network.MTr ⟨endpoint messages, store⟩ events final)
    (done : ∀ role, final.net role = .nil) : events = messages.map Message.label :=
  Transcript.completed_trace Message.roles (fun m => by cases m <;> simp [Message.roles])
    .scaler via_scaler run done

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
