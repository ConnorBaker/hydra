module

public import Cslib.Languages.Mech.Choreography.Basic
public import HydraElasticity.WarmPool
public import HydraSessions.Transcript

/-!
Activation and contraction of one named worker. The scaler participates in every message.
The two services cannot exchange messages independently of it. A projected
trace presupposes agreement on a transcript. The reconciler supplies the
observations and the order between gate changes and provider writes.
-/

namespace Hydra.Protocol.WarmPool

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

/-- The global choreography selected by one reconciliation turn. -/
@[expose] public def exchange (messages : List Message) :
    Cslib.Languages.Mech.Choreography Role (Transcript.sig Role Message) Empty Empty :=
  spec.exchange messages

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
    spec.Projects messages (exchange messages) ∧
    ∀ d x (y : View) j, y.serving = some j → messages ≠ activation worker d x y j := by
  refine ⟨spec.projects _, ?_⟩
  intro d x y j serving equal
  simp [activation] at equal
  obtain ⟨_, _, _, rfl, rfl⟩ := equal
  exact wrong serving

end Hydra.Protocol.WarmPool
