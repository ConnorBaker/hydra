module

public import HydraEvaluationApi.Remote

/-! Execution evidence for the scheduler's retained journal protocol.
Keep the existing declaration names across changes of producer and format. -/

namespace Hydra.Evaluator

namespace IetsJournal

/-- Evidence that the evaluator never started or a record of its exit. The outcome
supplies no coverage of job names. -/
public inductive TerminalOutcome where
  /-- The evaluator never started. Preparation failure and a successful
  prelaunch request can produce identical diagnostics. -/
  | prelaunchRejected (diagnostic : String)
  | completed
  | commandFailed (exitCode : UInt32) (stderr : String)
  deriving DecidableEq, Repr

public instance : BEq TerminalOutcome where
  beq
    | .prelaunchRejected a, .prelaunchRejected b => a == b
    | .completed, .completed => true
    | .commandFailed ac as, .commandFailed bc bs => ac == bc && as == bs
    | _, _ => false

/-- A terminal command outcome associated with the drained local evaluator
service. The reader constructs this fact only for the exact attempt and source. -/
public structure ExecutionJoin where
  unit : String
  deriving DecidableEq, Repr

/-- The logical command outcome and independent local execution evidence. -/
public structure ObservedTerminal where
  outcome : TerminalOutcome
  joined : Option ExecutionJoin
  deriving DecidableEq, Repr

end IetsJournal

/-- Choose a payload interpretation for the retained profile, attempt and
attributed source. The trusted decoder checks every physical row it receives,
marker counts and any embedded execution identity. It cannot replace the
reader or change the page's attribution, offsets, ordinals or count. -/
public abbrev ExecutionDecoder :=
  String → Journal.Attempt → ByteArray →
    Except String ((Event : Type) × Remote.PayloadDecoder ByteArray Event IetsJournal.ObservedTerminal)

end Hydra.Evaluator
