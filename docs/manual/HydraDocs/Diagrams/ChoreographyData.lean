module

import HydraWorkerRecovery.WorkerInstance
import HydraDelivery.NamedDelivery
import all HydraDeliveryApi.NamedDelivery.Core
import HydraEvaluationApi.Prelaunch
public import HydraAuthoritySession.Execution.Protocol.CompletionRecovery
public import HydraSessions.Discovery
import HydraRegistryLaws.Protocol.EvaluationRecovery
import HydraDirectorySession.Protocol.ExecutorRegistration
import HydraJobsetSession.Protocol.JobsetGateway
import HydraRegistryLaws.Protocol.JobsetRegistration.Service
import HydraRegistryLaws.Protocol.JobsetRegistryRead
import HydraSessions.JointObservation
import HydraWorkerLaws.Protocol.NamedAuthority
import HydraPlacementSession.Protocol.Placement.Service
import HydraSessions.ReceiptHandoff
import HydraSessions.AuthorityCall
import HydraElasticitySession.Protocol.WarmPool
import HydraWorkerSession.Protocol.WorkerControl.Exchange
public import HydraDirectoryLaws.Protocol.ExecutorRegistration
public import HydraElasticityLaws.Protocol.WarmPool

/-! Communication arrows computed from the finite CSLib choreographies in the manual. -/

namespace HydraDocs.ChoreographyDiagramData

open Cslib.Mech Cslib.Languages.Mech

/-- The displayed sender, receiver, and message of a communication. -/
public abbrev Arrow := String × String × String

private def messages {Role : Type} {S : Sig Role} {Signal Proc : Type}
    (role : Role → String)
    (expression : ∀ {p q : Role} {α : Type}, (S p).Expr α → (S q).Var α → String)
    (signal : Signal → String) :
    Choreography Role S Signal Proc → Except String (List Arrow)
  | .nil => pure []
  | .pre (.com sender value receiver target) rest => do
    return (role sender, role receiver, expression value target) :: (← messages role expression signal rest)
  | .pre (.assign ..) rest => messages role expression signal rest
  | .pre (.sel sender receiver label) rest => do
    return (role sender, role receiver, signal label) :: (← messages role expression signal rest)
  | _ => throw "The choreography diagram requires a straight-line exchange"

private def renderNested {Var Val : Type} [DecidableEq Var]
    (variableName : Var → String) (operationName : String) :
    {α : Type} → (⟨Var, fun _ => Val⟩ : LocalSig).Expr α → String
  | _, .var x => variableName x.name
  | _, .val _ => ""
  | _, .pair left right =>
    s!"{renderNested variableName operationName left}, {renderNested variableName operationName right}"
  | _, .call _ arg =>
    s!"{operationName}({renderNested variableName operationName arg})"

private def renderExpr {Var Val : Type} [DecidableEq Var]
    (variableName : Var → String) (valueName : Val → String) (operationName : String)
    {α : Type} (expr : (⟨Var, fun _ => Val⟩ : LocalSig).Expr α)
    (target : (⟨Var, fun _ => Val⟩ : LocalSig).Var α) : String :=
  match expr with
  | .val v =>
    have eq : α = Val := target.has_type.symm
    valueName (eq ▸ v)
  | .var x => variableName x.name
  | .pair left right =>
    s!"{renderNested variableName operationName left}, {renderNested variableName operationName right}"
  | .call _ arg =>
    s!"{operationName}({renderNested variableName operationName arg})"

/-- The exchanges of the eligible discovery path, in choreography order. -/
public def discovery : Except String (List Arrow) :=
  messages
    (fun | .evaluator => "Evaluator" | .scheduler => "Scheduler" | .worker => "Worker")
    (renderExpr (fun | .job => "job") (fun _ => "job value") "")
    (fun | .finished => "finished")
    (Hydra.Protocol.Discovery.admitBeforeFinish Unit)

/-- Render the shared request and reply choreography at the caller's payload types. -/
private def requestReplyArrows {Request Reply : Type}
    (script : Choreography Hydra.Protocol.AuthorityCall.Role
      (Hydra.Protocol.AuthorityCall.sig Request Reply) Empty Empty)
    (caller service request operation : String) :
    Except String (List Arrow) :=
  messages
    (fun | .client => caller | .service => service)
    (renderExpr (fun _ => request)
      (fun | .request _ => request | .response .. => "response")
      operation)
    Empty.elim
    script

private def requestReply (Request Reply : Type) :=
  requestReplyArrows
    (Hydra.Protocol.AuthorityCall.exchange (Request := Request) (Reply := Reply) (fun _ _ => True))

/-- The exchange models a reply even if the receiving registry declines. -/
public def receiptHandoff : Except String (List Arrow) :=
  requestReplyArrows (Hydra.Protocol.ReceiptHandoff.exchange (S := Unit) (R := Unit) (T := Unit) (fun _ _ => True))
    "Caller" "Receiving registry" "subject, reference?" "attest"

section Delivery

open Hydra.Controller.NamedDelivery

private inductive DeliveryStep where
  | received (phase : Phase) (reply : Response Unit phase)
  | published

-- Replay the sender with one supplied probe reply and successful remaining
-- callbacks. The trace retains phases and outcomes but erases the receipt.
private def deliveryTrace (pinned : Bool) (probe : Response Unit .probe) :=
  let send : ∀ phase, StateM (List DeliveryStep) (Response Unit phase) := fun phase => do
    let reply : Response Unit phase := match phase with
      | .probe => probe
      | .observe => .confirmed ()
      | .install => .confirmed ()
    modify (DeliveryStep.received phase reply :: ·)
    pure reply
  let (result, steps) := (perform send (modify (DeliveryStep.published :: ·)) pinned).run []
  (result, steps.reverse)

example : deliveryTrace false .need =
    (some (), [.received .probe .need, .published, .received .install (.confirmed ())]) := rfl

example : deliveryTrace false (.confirmed ()) = (some (), [.received .probe (.confirmed ())]) := rfl
example : deliveryTrace false .refused = (none, [.received .probe .refused]) := rfl
example : deliveryTrace true .need = (some (), [.received .observe (.confirmed ())]) := rfl

private def deliveryArrows : DeliveryStep → Except String (List Arrow)
  | .published => requestReply Order Unit "Sender" "Publisher" "order" "returned"
  | .received phase reply =>
    let action := match phase with
      | .probe => "probe"
      | .install => "install"
      | .observe => "observe"
    let outcome := match reply with
      | .need => "need"
      | .confirmed _ => "confirmed"
      | .refused => "refused"
    requestReply Request Reply "Sender" "Receiver" action outcome

/-- One successful sender replay. Each callback has a separate exchange. -/
public def namedDelivery : Except String (List Arrow) := do
  return (← (deliveryTrace false .need).2.mapM deliveryArrows).flatten

end Delivery

/-- One delivered joint call. The two unit parameters erase the payloads
for display. The caller checks the full certificate in the session. -/
public def jointObservation : Except String (List Arrow) :=
  requestReplyArrows (Hydra.Protocol.JointObservation.exchange (Q := Unit) (R := Unit) (fun _ _ => True))
    "Caller" "Receiving service" "selection, destination" "certificate"

/-- One prelaunch exchange between caller and evaluator. -/
public def prelaunch : Except String (List Arrow) :=
  requestReply Hydra.Evaluator.Prelaunch.Request Hydra.Evaluator.Journal.PrelaunchResult
    "Caller" "Evaluator" "request" "reply"

/-- One successful planner invocation with the complete retained snapshot. -/
public def placement : Except String (List Arrow) :=
  requestReply Hydra.Scheduler.Snapshot Hydra.Scheduler.Snapshot.Plan
    "Client" "Planner" "snapshot" "checkedPlan"

/-- One directory comparison. The display hides the route representation. -/
public def executorRegistration : Except String (List Arrow) :=
  requestReply (Hydra.Protocol.ExecutorRegistration.Request Unit) Bool
    "Registrar" "Directory" "request" "applied?"

/-- The direct worker asks its configured reservation authority. -/
public def namedAuthority : Except String (List Arrow) :=
  requestReply Hydra.Protocol.NamedAuthority.Request Hydra.Agent.NamedAuthority.Reply
    "Worker" "Capacity service" "route, command" "reply"

/-- One successful request for the producer's latest sampled interval. -/
public def baselinePoll : Except String (List Arrow) :=
  requestReply ByteArray ByteArray "Relay" "Producer" "challenge" "latest"

private def poolMessages (turn : List Hydra.Protocol.WarmPool.Message) : Except String (List Arrow) :=
  messages
    (fun | .scaler => "Scaler" | .ledger => "Ledger" | .provider => "Provider")
    (renderExpr (fun _ => "cell") (fun
      | .demand key => s!"demand({key})"
      | .observedDemand d => s!"{if d.charged then "charged" else "idle"}, count {d.generation}"
      | .inspect key => s!"inspect({key})"
      | .inspected v => s!"{v.version}, want {if v.desired then 1 else 0}, {(v.serving.map (·.text)).getD "pending"}"
      | .close key gen => s!"close({key}, {gen})"
      | .closed ok => if ok then "closed" else "refused"
      | .set key version desired => s!"set({key}, {version}, {if desired then 1 else 0})"
      | .acknowledged => "accepted"
      | .reopen key i => s!"reopen({key}, {i.text})"
      | .reopened => "open") "")
    Empty.elim
    (Hydra.Protocol.WarmPool.exchange turn)

/-- A conditional request for zero replicas of worker 7. -/
public def contractWorker : Except String (List Arrow) := do
  let old ← Hydra.Agent.WorkerInstance.parse "A"
  poolMessages (Hydra.Protocol.WarmPool.contraction
    ⟨7, false⟩ ⟨false, some old, 3⟩ ⟨"v5", true, some old⟩ true)

/-- A later grant for worker 7 requires a new readiness observation. -/
public def activateWorker : Except String (List Arrow) := do
  let fresh ← Hydra.Agent.WorkerInstance.parse "B"
  poolMessages (Hydra.Protocol.WarmPool.activation
    ⟨7, false⟩ ⟨true, none, 4⟩ ⟨"v6", false, none⟩ ⟨"v9", true, some fresh⟩ fresh)

/-- Two jobset gateway calls in caller order. The caller takes one
epoch and run number from the first reply as inputs to the second. -/
public def jobsetHistory : Except String (List Arrow) := do
  let query := fun label => messages
    (fun | .caller => "Caller" | .gateway => "Gateway")
    (renderExpr (fun _ => label)
      (fun | .command _ => label | .result .. => "result") "reply")
    Empty.elim Hydra.Protocol.JobsetGateway.exchange
  let list ← query "history(p, n)"
  let read ← query "run(p, n, epoch, id)"
  return list ++ read

/-- Two independently projected calls shown in caller order. Use opaque
bytes for the scope, trigger, submission and input binding. -/
public def registry : Except String (List Arrow) := do
  let register ← requestReply
    (Hydra.Protocol.JobsetRegistration.Service.Command (ByteArray × ByteArray) ByteArray ByteArray)
    (Hydra.Controller.JobsetRunRegistry.Registration ByteArray ByteArray)
    "Caller" "Registry" "register(call, candidate)" "result"
  let read ← requestReply
    (Hydra.Protocol.JobsetRegistryRead.Command ByteArray ByteArray)
    (Σ q : Hydra.Protocol.JobsetRegistryRead.Command ByteArray ByteArray,
      Hydra.Protocol.JobsetRegistryRead.Reply ByteArray ByteArray q)
    "Caller" "Registry" "scoped query" "observation"
  return register ++ read

/-- Communications for a single matched Observe. The representative origin
is hidden in the labels. The worker's local assignment sends no message. -/
public def workerObserve : Except String (List Arrow) :=
  let origin : Hydra.Protocol.WorkerControl.Scoped.Origin :=
    ("ledger", ⟨⟨1, 1⟩, ⟨1, 1, 1, "work"⟩⟩)
  messages
    (fun | .controller => "Controller" | .worker => "Worker")
    (renderExpr (fun | .request => "request" | .state => "phase observation")
      (fun | .request _ .observe => "observe(origin)" | .request .. => "request" | .state .. => "state")
      "step")
    Empty.elim
    (Hydra.Protocol.WorkerControl.Exchange.exchange (fun _ => True) origin [.observe])

/-- The controller plays the planner in a single reservation and grant exchange. -/
public def reservationGrant : Except String (List Arrow) :=
  messages
    (fun | .planner => "Controller" | .authority => "Grant authority")
    (renderExpr (fun _ => "proposal")
      (fun | .proposal _ => "proposal" | .response _ => "result")
      "reserveGrant")
    Empty.elim
    (Hydra.Protocol.ReservationGrant.exchange (Input := Hydra.Controller.RemoteEvaluationWork.GrantCall)
      (fun _ _ => True))

/-- Concatenate the arrows of the grant and Start calls for an uninterrupted
replacement. The controller plays the planner and caller respectively. The
order across calls is supplied by the recovery session. -/
public def recovery : Except String (List Arrow) := do
  let grant ← reservationGrant
  let start ← messages
    (fun | .caller => "Controller" | .evaluator => "Evaluator")
    (renderExpr (fun _ => "request")
      (fun | .request _ => "request" | .reply _ => "reply")
      "begin")
    Empty.elim
    (Hydra.Protocol.EvaluationStart.exchange (Profile := Hydra.Protocol.EvaluationRecovery.Profile)
      (Binding := ByteArray) (fun _ _ => True))
  return grant ++ start

private def completion (wake : Bool) : Except String (List Arrow) :=
  messages
    (fun | .caller => "Caller" | .authority => "Authority" | .notifier => "Notifier")
    (renderExpr
      (fun | .key => "generation key" | .answer => "answer")
      (fun | .generation _ => "generation" | .observation _ => "observation")
      "read")
    (fun | .wake => "wake")
    (Hydra.Protocol.CompletionRecovery.exchange Hydra.Completion.History.empty wake)

/-- The caller reads completion on demand. -/
public def completionOnDemand : Except String (List Arrow) := completion false

/-- The caller reads completion after an advisory wake-up. -/
public def completionAfterWake : Except String (List Arrow) := completion true

end HydraDocs.ChoreographyDiagramData
