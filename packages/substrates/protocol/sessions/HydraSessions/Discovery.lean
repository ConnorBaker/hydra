module

public import Cslib.Languages.Mech.Choreography.Basic
public import HydraSessions.EndpointSteps

namespace Hydra.Protocol.Discovery

open Cslib.Languages.Mech

/-- The participants in the discovery and admission exchange. -/
public inductive Role where
  /-- The source of job reports and the evaluation outcome. -/
  | evaluator
  /-- The consumer of job reports that decides what work to admit. -/
  | scheduler
  /-- The participant asked to realize a job's outputs. -/
  | worker
  deriving DecidableEq

/-- The job value sent along the successful admission path. -/
public inductive Variable where
  /-- A job bound in participant-local state. -/
  | job
  deriving DecidableEq

/-- The evaluation's terminal signal in the successful exchange. -/
public inductive Signal where
  /-- The evaluator reports successful termination. -/
  | finished
  deriving DecidableEq

/-- Local signature for each participant in the discovery exchange. -/
public abbrev localSig (Job : Type) : Cslib.Mech.LocalSig :=
  EndpointSteps.uniformLocalSig Variable Job

/-- Network signature for the discovery exchange. -/
public abbrev sig (Job : Type) : Cslib.Mech.Sig Role :=
  EndpointSteps.uniformSig Role Variable Job

/-- The `.job` variable in the discovery signature. -/
public abbrev jobVar {Job : Type} : (localSig Job).Var Job :=
  EndpointSteps.uniformVar .job

/-- A finite successful exchange for a job that is eligible on discovery.
The evaluator reports the job, the scheduler dispatches it, and evaluation finishes later.
The signal is independent of the worker's realization outcome.
-/
public def admitBeforeFinish (Job : Type) :
    Choreography Role (sig Job) Signal Empty :=
  .pre (.com .evaluator (.var jobVar) .scheduler jobVar)
    (.pre (.com .scheduler (.var jobVar) .worker jobVar)
      (.pre (.sel .evaluator .scheduler .finished) .nil))

end Hydra.Protocol.Discovery
