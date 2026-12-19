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

/-- Local signature for each participant in `CompletionRecovery`. -/
public abbrev localSig : Mech.LocalSig.{0, 0} :=
  ⟨Variable, fun _ => Value⟩

/-- Network signature for `CompletionRecovery`. -/
public abbrev sig : Mech.Sig.{0, 0, 0} Role :=
  fun _ => localSig

/-- Key variable in the local signature. -/
public abbrev keyVar : localSig.Var Value := ⟨.key, rfl⟩

/-- Answer variable in the local signature. -/
public abbrev answerVar : localSig.Var Value := ⟨.answer, rfl⟩

/-- Authority read relation lifted to `Value`. -/
@[expose] public def readRel (history : History) : Value → Value → Prop
  | .generation key, value => value = .observation (history.read key)
  | _, _ => False

/-- The caller may start the read independently or following an advisory
wake-up. In both cases the request and reply exchange is the same. -/
public def exchange (history : History) (wake : Bool) :
    Languages.Mech.Choreography Role sig Signal Empty :=
  let read := Languages.Mech.Choreography.pre (.com .caller (.var keyVar) .authority keyVar)
    (.pre (.com .authority (.call (readRel history) (.var keyVar)) .caller answerVar) .nil)
  if wake then .pre (.sel .notifier .caller .wake) read else read

/-- A role's program in CSLib's synchronous process calculus. -/
public abbrev Endpoint := Process Role localSig Signal Empty

private def project (role : Role) :
    Languages.Mech.Choreography Role sig Signal Empty → Option Endpoint
  | .nil => some .nil
  | .pre (.com sender expr receiver target) tail => do
      if sender = receiver then none else
        let next ← project role tail
        if role = sender then some (.pre (.sendValue receiver expr) next)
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
public def endpoints (history : History) (wake : Bool) (role : Role) : Endpoint :=
  (project role (exchange history wake)).get (by cases wake <;> cases role <;> rfl)

/-- Configuration of the three local programs and their stores. -/
public abbrev Configuration := Cfg Role sig Signal Empty

/-- The observed labels of the endpoint network. -/
public abbrev Label := Cfg.TrLabel.{0} Role Signal

/-- Run the synchronous network against the embedded authoritative history. -/
public def endpointLts : LTS Configuration Label :=
  Cfg.lts

/-- Load the caller's key. Reply cells initially carry the unknown observation. -/
public def initial (history : History) (wake : Bool) (key : Key) : Configuration where
  net := endpoints history wake
  store := fun
    | .caller, .key => .generation key
    | _, _ => .observation .unknown

/-- The read and reply labels. A wake-up adds a selection before these. -/
public def readLabels (wake : Bool) (key : Key) (answer : Observation) : List Label :=
  let labels := [.com .caller .authority (.generation key : Value),
    .com .authority .caller (.observation answer : Value)]
  if wake then .sel .notifier .caller .wake :: labels else labels

private def afterRequest (history : History) (key : Key) : Configuration where
  net := fun
    | .caller => .pre (.recvValue .authority answerVar) .nil
    | .authority => .pre (.sendValue .caller (.call (readRel history) (.var keyVar))) .nil
    | .notifier => .nil
  store := (initial history false key).store[⟨Role.authority, keyVar⟩ := Value.generation key]

private def afterReply (history : History) (key : Key) (answer : Observation) : Configuration where
  net := fun _ => .nil
  store := (afterRequest history key).store[⟨Role.caller, answerVar⟩ := Value.observation answer]

private theorem requestStep (history : History) (key : Key) :
    endpointLts.Tr (initial history false key) (.com .caller .authority (.generation key : Value))
      (afterRequest history key) := by
  refine .com (.com .pre .pre ?_) (.var keyVar) rfl
  funext role
  cases role <;> rfl

private theorem replyStep (history : History) (key : Key) :
    endpointLts.Tr (afterRequest history key)
      (.com .authority .caller (.observation (history.read key) : Value))
      (afterReply history key (history.read key)) := by
  refine .com (.com .pre .pre (by funext role; cases role <;> rfl)) ?_ rfl
  exact .call (.var keyVar) rfl

private theorem wakeStep (history : History) (key : Key) :
    endpointLts.Tr (initial history true key) (.sel .notifier .caller .wake)
      (initial history false key) :=
  .sel (.sel .pre (.recvLabel (List.mem_cons_self ..)) (by funext role; cases role <;> rfl)) rfl

/-- Both variants admit a complete run. The caller receives the observation obtained
by evaluating the read on its actual key in the authoritative history. -/
public theorem readTrace (history : History) (key : Key) (wake : Bool) :
    ∃ final : Configuration,
      endpointLts.MTr (initial history wake key) (readLabels wake key (history.read key)) final ∧
      final.store .caller .answer = .observation (history.read key) ∧
      ∀ role, final.net role = .nil := by
  have direct := LTS.MTr.stepL (requestStep history key) (.stepL (replyStep history key) .refl)
  refine ⟨afterReply history key (history.read key), ?_, rfl, fun _ => rfl⟩
  cases wake
  · exact direct
  · exact .stepL (wakeStep history key) direct

/-- A read after an advisory wake-up and one after recovery admit traces that
return the same committed result if the authoritative history preserves the decision. -/
public theorem committedReadTracesAgree (before after : History) (key : Key) (outcome : Outcome)
    (recorded : before.read key = .terminal outcome)
    (preserved : before.decisions ⊆ after.decisions) :
    ∀ wake : Bool, ∃ early late : Configuration,
      endpointLts.MTr (initial before wake key) (readLabels wake key (.terminal outcome)) early ∧
      endpointLts.MTr (initial after false key) (readLabels false key (.terminal outcome)) late ∧
      early.store .caller .answer = late.store .caller .answer := by
  have recovered : after.read key = .terminal outcome := preserved (a := (key, outcome)) recorded
  intro wake
  obtain ⟨early, earlyTrace, earlyAnswer, _⟩ := readTrace before key wake
  obtain ⟨late, lateTrace, lateAnswer, _⟩ := readTrace after key false
  rw [recorded] at earlyTrace earlyAnswer
  rw [recovered] at lateTrace lateAnswer
  exact ⟨early, late, earlyTrace, lateTrace, earlyAnswer.trans lateAnswer.symm⟩

end Hydra.Protocol.CompletionRecovery
