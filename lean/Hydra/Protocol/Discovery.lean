module

public import Cslib.Languages.Mech.Choreography.Basic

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

/-- The job value sent along the successful admission path. -/
public inductive Variable where
  /-- A job bound in participant-local state. -/
  | job

/-- The evaluation's terminal signal in the successful exchange. -/
public inductive Signal where
  /-- The evaluator reports successful termination. -/
  | finished

/-- A finite successful exchange for a job that is eligible on discovery.
The evaluator reports the job, the scheduler dispatches it, and evaluation finishes later.
The signal is independent of the worker's realization outcome.
-/
public def admitBeforeFinish (Job : Type) :
    Choreography Role Variable Job Empty Signal Empty :=
  .pre (.com .evaluator (.var .job) .scheduler .job)
    (.pre (.com .scheduler (.var .job) .worker .job)
      (.pre (.sel .evaluator .scheduler .finished) .nil))

end Hydra.Protocol.Discovery
