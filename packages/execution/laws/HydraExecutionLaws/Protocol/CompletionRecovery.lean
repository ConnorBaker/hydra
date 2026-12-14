module

public import Cslib.Languages.Mech.Choreography.Basic
public import Cslib.Languages.StatefulProcesses.Network
public import HydraCompletionApi.Completion
import all HydraCompletionApi.Completion

/-!
A finite synchronous completion read. The caller can initiate a read after a
wake-up or on its own. In both exchanges the authority evaluates the read using
the key received from the caller and the given authoritative history.
-/

namespace Hydra.Protocol.CompletionRecovery

open Cslib Cslib.StatefulProcesses Hydra.Completion

/-- Participants in an authoritative query with an optional advisory wake-up. -/
public inductive Role where
  | caller
  | authority
  | notifier
  deriving DecidableEq

/-- Local variables used to carry the request and reply. -/
public inductive Variable where
  | key
  | answer
  deriving DecidableEq

/-- The network exchanges a generation key and the history observation for it. -/
public inductive Value where
  | generation (key : Key)
  | observation (answer : Observation)

/-- The authority can read the specified generation. -/
public inductive Operation where
  | read

/-- A wake-up gives the caller an opportunity to query. -/
public inductive Signal where
  | wake

/-- The caller may start the read independently or following an advisory
wake-up. In both cases the request and reply exchange is the same. -/
public def exchange (wake : Bool) :
    Languages.Mech.Choreography Role Variable Value Operation Signal Empty :=
  let read := Languages.Mech.Choreography.pre (.com .caller (.var .key) .authority .key)
    (.pre (.com .authority (.call .read [.var .key]) .caller .answer) .nil)
  if wake then .pre (.sel .notifier .caller .wake) read else read

/-- A role's program in CSLib's synchronous process calculus. -/
public abbrev Endpoint := Process Role Variable Value Operation Signal Empty

private def projectExpr : Languages.Mech.Expr Variable Value Operation →
    Mech.Expr Variable Value Operation
  | .var x => .var x
  | .val value => .val value
  | .call op expressions => .call op (expressions.map projectExpr)

private def project (role : Role) :
    Languages.Mech.Choreography Role Variable Value Operation Signal Empty → Option Endpoint
  | .nil => some .nil
  | .pre (.com sender expr receiver target) tail => do
      if sender = receiver then none else
        let next ← project role tail
        if role = sender then some (.pre (.sendValue receiver (projectExpr expr)) next)
        else if role = receiver then some (.pre (.recvValue sender target) next)
        else some next
  | .pre (.sel sender receiver signal) tail => do
      if sender = receiver then none else
        let next ← project role tail
        if role = sender then some (.pre (.sendLabel receiver signal) next)
        else if role = receiver then some (.recvLabel sender [(signal, next)])
        else some next
  | _ => none

/-- Project the communication and selection prefixes of the two branches. -/
public def endpoints (wake : Bool) (role : Role) : Endpoint :=
  (project role (exchange wake)).get (by cases wake <;> cases role <;> rfl)

/-- Configuration of the three local programs and their stores. -/
public abbrev Configuration := Cfg Role Variable Value Operation Signal Empty

/-- The observed labels of the endpoint network. -/
public abbrev Label := Cfg.TrLabel Role Value Signal

/-- Interpret a read call with the key actually supplied to it. -/
private def eval (history : History) : Mech.FunCallEval Operation Value
  | .read, [.generation key], value => value = .observation (history.read key)
  | _, _, _ => False

/-- Run the synchronous network against one authoritative history. -/
public def endpointLts (history : History) : LTS Configuration Label :=
  Cfg.lts (fun _ => false) (eval history)

/-- Load the caller's key. Reply cells initially carry the unknown observation. -/
public def initial (wake : Bool) (key : Key) : Configuration where
  net := endpoints wake
  store := fun
    | .caller, .key => .generation key
    | _, _ => .observation .unknown

/-- The read and reply labels. A wake-up adds a selection before these. -/
public def readLabels (wake : Bool) (key : Key) (answer : Observation) : List Label :=
  let labels := [.com .caller .authority (.generation key),
    .com .authority .caller (.observation answer)]
  if wake then .sel .notifier .caller .wake :: labels else labels

private def afterRequest (key : Key) : Configuration where
  net := fun
    | .caller => .pre (.recvValue .authority .answer) .nil
    | .authority => .pre (.sendValue .caller (.call .read [.var .key])) .nil
    | .notifier => .nil
  store := (initial false key).store[(Role.authority, Variable.key) := Value.generation key]

private def afterReply (key : Key) (answer : Observation) : Configuration where
  net := fun _ => .nil
  store := (afterRequest key).store[(Role.caller, Variable.answer) := Value.observation answer]

private theorem requestStep (history : History) (key : Key) :
    (endpointLts history).Tr (initial false key) (.com .caller .authority (.generation key))
      (afterRequest key) := by
  refine .com (.com .pre .pre ?_) ?_ rfl
  · funext role
    cases role
    · rfl
    · change Process.pre (.sendValue Role.caller (.call Operation.read [.var Variable.key]))
          (.nil : Endpoint) =
        Process.pre (.sendValue Role.caller (projectExpr (.call .read [.var .key]))) .nil
      simp [projectExpr]
    · rfl
  · rw [projectExpr]
    exact .var

private theorem replyStep (history : History) (key : Key) :
    (endpointLts history).Tr (afterRequest key)
      (.com .authority .caller (.observation (history.read key)))
      (afterReply key (history.read key)) := by
  refine .com (.com .pre .pre (by funext role; cases role <;> rfl)) ?_ rfl
  exact .call (.cons .var .nil) rfl

private theorem wakeStep (history : History) (key : Key) :
    (endpointLts history).Tr (initial true key) (.sel .notifier .caller .wake)
      (initial false key) :=
  .sel (.sel .pre (.recvLabel (List.mem_cons_self ..)) (by funext role; cases role <;> rfl)) rfl

/-- Both variants admit a complete run. The caller receives the observation obtained
by evaluating the read on its actual key in the authoritative history. -/
public theorem readTrace (history : History) (key : Key) (wake : Bool) :
    ∃ final : Configuration,
      (endpointLts history).MTr (initial wake key) (readLabels wake key (history.read key)) final ∧
      final.store .caller .answer = .observation (history.read key) ∧
      ∀ role, final.net role = .nil := by
  have direct := LTS.MTr.stepL (requestStep history key) (.stepL (replyStep history key) .refl)
  refine ⟨afterReply key (history.read key), ?_, rfl, fun _ => rfl⟩
  cases wake
  · exact direct
  · exact .stepL (wakeStep history key) direct

/-- A read after an advisory wake-up and one after recovery admit traces that
return the same committed result if the authoritative history preserves the decision. -/
public theorem committedReadTracesAgree (before after : History) (key : Key) (outcome : Outcome)
    (recorded : before.read key = .terminal outcome)
    (preserved : before.decisions ⊆ after.decisions) :
    ∀ wake : Bool, ∃ early late : Configuration,
      (endpointLts before).MTr (initial wake key) (readLabels wake key (.terminal outcome)) early ∧
      (endpointLts after).MTr (initial false key) (readLabels false key (.terminal outcome)) late ∧
      early.store .caller .answer = late.store .caller .answer := by
  have recovered : after.read key = .terminal outcome := preserved (a := (key, outcome)) recorded
  intro wake
  obtain ⟨early, earlyTrace, earlyAnswer, _⟩ := readTrace before key wake
  obtain ⟨late, lateTrace, lateAnswer, _⟩ := readTrace after key false
  rw [recorded] at earlyTrace earlyAnswer
  rw [recovered] at lateTrace lateAnswer
  exact ⟨early, late, earlyTrace, lateTrace, earlyAnswer.trans lateAnswer.symm⟩

end Hydra.Protocol.CompletionRecovery
