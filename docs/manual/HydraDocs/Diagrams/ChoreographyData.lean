module

public import Hydra.Protocol.CompletionRecovery
public import Hydra.Protocol.Discovery

/-! Communication arrows computed from the finite CSLib choreographies in the manual. -/

namespace HydraDocs.ChoreographyDiagramData

open Cslib.Languages.Mech

/-- The displayed sender, receiver, and message of a communication. -/
public abbrev Arrow := String × String × String

private def messages (role : Role → String) (expression : Expr Var Val Fun → String)
    (signal : Signal → String) :
    Choreography Role Var Val Fun Signal Proc → Except String (List Arrow)
  | .nil => pure []
  | .pre (.com sender value receiver _) rest => do
    return (role sender, role receiver, expression value) :: (← messages role expression signal rest)
  | .pre (.sel sender receiver label) rest => do
    return (role sender, role receiver, signal label) :: (← messages role expression signal rest)
  | _ => throw "The choreography diagram requires a straight-line exchange"

private def renderExpr (variableName : Var → String) (valueName : Val → String)
    (operationName : Fun → String) : Expr Var Val Fun → String
  | .var name => variableName name
  | .val value => valueName value
  | .call operation args =>
    let renderedArgs := args.map (renderExpr variableName valueName operationName)
    s!"{operationName operation}({String.intercalate ", " renderedArgs})"

/-- The exchanges of the eligible discovery path, in choreography order. -/
public def discovery : Except String (List Arrow) :=
  messages
    (fun | .evaluator => "Evaluator" | .scheduler => "Scheduler" | .worker => "Worker")
    (renderExpr (fun | .job => "job") (fun _ => "job value") Empty.elim)
    (fun | .finished => "finished")
    (Hydra.Protocol.Discovery.admitBeforeFinish Unit)

private def completion (wake : Bool) : Except String (List Arrow) :=
  messages
    (fun | .caller => "Caller" | .authority => "Authority" | .notifier => "Notifier")
    (renderExpr
      (fun | .key => "generation key" | .answer => "answer")
      (fun | .generation _ => "generation" | .observation _ => "observation")
      (fun | .read => "read"))
    (fun | .wake => "wake")
    (Hydra.Protocol.CompletionRecovery.exchange wake)

/-- The caller reads completion on demand. -/
public def completionOnDemand : Except String (List Arrow) := completion false

/-- The caller reads completion after an advisory wake-up. -/
public def completionAfterWake : Except String (List Arrow) := completion true

end HydraDocs.ChoreographyDiagramData
