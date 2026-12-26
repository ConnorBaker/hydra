module

public import HydraProtocolApi.AuthorityCall
public import HydraProtocolApi.RequestReply
public import HydraJobsetSession.Protocol.JobsetGateway
public import HydraEvaluationSession.Protocol.EvaluationStart
public import HydraEvaluationSession.Protocol.AsyncEvaluationStart
public import HydraEvaluationSession.Protocol.EvaluationPrelaunch
public import HydraRegistryLaws.Protocol.EvaluationRecovery
public import HydraEvaluationSession.Protocol.EvaluationShard
public import HydraEvaluationSession.Protocol.EvaluationPages
public import HydraRegistryLaws.Protocol.ReportMaterialization
public import HydraPlacementLaws.Protocol.PlacementUpload
public import HydraAuthoritySession.Protocol.ReservationGrant
public import HydraAuthoritySession.Protocol.CompletionSession
public import HydraAuthoritySession.Execution.Protocol.Reconciliation
import all HydraEvaluationSession.Protocol.EvaluationPages
import all HydraEvaluationSession.Protocol.AsyncEvaluationStart
import all HydraPlacementApi.Snapshot.Basic
import all HydraPlacement.Snapshot

/-! Kernel-verified finite transition tables for all 15 protocol session diagrams.
Every table is derived from typed witnesses of the actual Lean `Phase`/`State`
and `Message`/`Step`/`Move` inductives, accompanied by kernel-checked state and
transition coverage theorems proving that no constructor is omitted or misrouted. -/

namespace HydraDocs.SessionDiagramData

/-- Value-level finite transition table for parametric session diagrams. -/
public structure TransitionTable where
  states : Array String
  edges : Array (String × String × String)
  deriving Repr, DecidableEq

/-- Validate a value-level finite transition table before rendering. -/
public def fromTable (table : TransitionTable) : Except String (Array String × Array (String × Nat × Nat)) := do
  if table.states.isEmpty then throw "session diagram: empty state table"
  let mut seen : Array String := #[]
  for st in table.states do
    if st.isEmpty then throw "session diagram: empty state name"
    if seen.contains st then throw s!"session diagram: duplicate state '{st}'"
    seen := seen.push st
  let edges ← table.edges.mapM fun (src, dst, label) => do
    if label.isEmpty then throw "session diagram: empty edge label"
    let some s := table.states.idxOf? src
      | throw s!"session diagram: unknown source state '{src}'"
    let some t := table.states.idxOf? dst
      | throw s!"session diagram: unknown target state '{dst}'"
    pure (label, s, t)
  pure (table.states, edges)

/-- A table edge backed by a kernel-checked witness of the actual protocol relation. -/
private structure WitnessEdge {P S : Type} (ofState : P → S) (Rel : P → P → Prop) where
  source : S
  target : S
  label : String
  witness : ∃ s t, ofState s = source ∧ ofState t = target ∧ Rel s t

private def buildTable {P S : Type} {Rel : P → P → Prop} (ofState : P → S)
    (states : List S) (stateLabel : S → String) (rows : List (WitnessEdge ofState Rel)) :
    TransitionTable := {
  states := (states.map stateLabel).toArray
  edges := (rows.map fun r => (stateLabel r.source, stateLabel r.target, r.label)).toArray
}

private def covers {S : Type} [BEq S] (rows : List (S × S × String))
    (src dst : S) (lbl : String) : Bool :=
  rows.any fun (s, t, l) => s == src && t == dst && l == lbl

private abbrev edgeKey {P S : Type} {Rel : P → P → Prop} {ofState : P → S}
    (rows : List (WitnessEdge ofState Rel)) : List (S × S × String) :=
  rows.map fun r => (r.source, r.target, r.label)

/-! ## 1. AuthorityCall -/
section AuthorityCall
open Hydra.Protocol.AuthorityCall

private inductive ACState | ready | awaiting | uncertain | answered
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq
private def acLabel : ACState → String
  | .ready => "ready" | .awaiting => "awaiting"
  | .uncertain => "uncertain" | .answered => "answered"
private def acOf {R} : Phase R → ACState
  | .ready => .ready | .awaiting => .awaiting
  | .uncertain => .uncertain | .answered _ => .answered
private def acMsgLabel {req : Unit} {obs : Unit → Prop} {s t : Phase Unit} :
    Message req obs s t → String
  | .request => "request" | .retry => "retry"
  | .transportCut => "transportCut" | .response _ _ => "response"
private def acStates : List ACState := [.ready, .awaiting, .uncertain, .answered]
private abbrev ACRel (s t : Phase Unit) : Prop :=
  Nonempty (Message (Request := Unit) (Reply := Unit) () (fun _ => True) s t)
private def acEdges : List (WitnessEdge (acOf (R := Unit)) ACRel) := [
  ⟨.ready, .awaiting, "request", _, _, rfl, rfl, ⟨.request⟩⟩,
  ⟨.awaiting, .uncertain, "transportCut", _, _, rfl, rfl, ⟨.transportCut⟩⟩,
  ⟨.uncertain, .awaiting, "retry", _, _, rfl, rfl, ⟨.retry⟩⟩,
  ⟨.awaiting, .answered, "response", _, _, rfl, rfl, ⟨.response () trivial⟩⟩
]
private theorem ac_states_cover (p : Phase Unit) : acOf p ∈ acStates := by
  cases p <;> simp [acOf, acStates]
private theorem ac_transitions_cover {s t : Phase Unit}
    (m : Message (Request := Unit) (Reply := Unit) () (fun _ => True) s t) :
    covers (edgeKey acEdges) (acOf s) (acOf t) (acMsgLabel m) = true := by
  cases m <;> simp [covers, edgeKey, acEdges, acOf, acMsgLabel]

/-- Shared unary authority-call transition table (submit, cut, retry, reply). -/
public def authorityCallTable : TransitionTable :=
  buildTable acOf acStates acLabel acEdges
end AuthorityCall

/-! ## 2. RequestReply -/
section RequestReply
open Hydra.Protocol.RequestReply

private inductive RRState | ready | awaiting | cut | failed | accepted
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq
private def rrLabel : RRState → String
  | .ready => "ready" | .awaiting => "awaiting" | .cut => "cut"
  | .failed => "failed" | .accepted => "accepted"
private def rrOf {R} : Phase R → RRState
  | .ready => .ready | .awaiting => .awaiting | .cut => .cut
  | .failed _ => .failed | .accepted _ => .accepted
private def rrMsgLabel {s t : Phase Unit} :
    Message (Reply := Unit) (fun _ => True) s t → String
  | .request => "request" | .invalidRequest => "invalidRequest"
  | .transportCut => "transportCut" | .refused => "refused"
  | .invalidReply => "invalidReply" | .accept _ _ => "accept"
private def rrStates : List RRState := [.ready, .awaiting, .cut, .failed, .accepted]
private abbrev RRRel (s t : Phase Unit) : Prop :=
  Nonempty (Message (Reply := Unit) (fun _ => True) s t)
private def rrEdges : List (WitnessEdge (rrOf (R := Unit)) RRRel) := [
  ⟨.ready, .awaiting, "request", _, _, rfl, rfl, ⟨.request⟩⟩,
  ⟨.ready, .failed, "invalidRequest", _, _, rfl, rfl, ⟨.invalidRequest⟩⟩,
  ⟨.awaiting, .cut, "transportCut", _, _, rfl, rfl, ⟨.transportCut⟩⟩,
  ⟨.awaiting, .failed, "refused", _, _, rfl, rfl, ⟨.refused⟩⟩,
  ⟨.awaiting, .failed, "invalidReply", _, _, rfl, rfl, ⟨.invalidReply⟩⟩,
  ⟨.awaiting, .accepted, "accept", _, _, rfl, rfl, ⟨.accept () trivial⟩⟩
]
private theorem rr_states_cover (p : Phase Unit) : rrOf p ∈ rrStates := by
  cases p <;> simp [rrOf, rrStates]
private theorem rr_transitions_cover {s t : Phase Unit}
    (m : Message (Reply := Unit) (fun _ => True) s t) :
    covers (edgeKey rrEdges) (rrOf s) (rrOf t) (rrMsgLabel m) = true := by
  cases m <;> simp [covers, edgeKey, rrEdges, rrOf, rrMsgLabel]

/-- Shared request–reply transition table (placement advice or single range read). -/
public def requestReplyTable : TransitionTable :=
  buildTable rrOf rrStates rrLabel rrEdges
end RequestReply

/-! ## 3. JobsetGateway -/
section JobsetGateway
open Hydra.Protocol.JobsetGateway

private inductive JGState | ready | awaiting | answered | unavailable | cut
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq
private def jgLabel : JGState → String
  | .ready => "ready" | .awaiting => "awaiting" | .answered => "answered"
  | .unavailable => "unavailable" | .cut => "cut"
private def jgOf {cmd} : Phase cmd → JGState
  | .ready => .ready | .awaiting => .awaiting | .answered _ => .answered
  | .unavailable => .unavailable | .cut => .cut
private def jgMsgLabel {cmd} {s t : Phase cmd} : Message cmd s t → String
  | .request => "request" | .reply _ => "reply"
  | .unavailable => "unavailable" | .transportCut => "transportCut"
private def jgStates : List JGState := [.ready, .awaiting, .answered, .unavailable, .cut]
private abbrev JGRel (cmd : Hydra.Jobset.Command) (s t : Phase cmd) : Prop :=
  Nonempty (Message cmd s t)
private def jgEdges : List (WitnessEdge (jgOf (cmd := .list)) (JGRel .list)) := [
  ⟨.ready, .awaiting, "request", _, _, rfl, rfl, ⟨.request⟩⟩,
  ⟨.awaiting, .answered, "reply", _, _, rfl, rfl, ⟨.reply #[]⟩⟩,
  ⟨.awaiting, .unavailable, "unavailable", _, _, rfl, rfl, ⟨.unavailable⟩⟩,
  ⟨.awaiting, .cut, "transportCut", _, _, rfl, rfl, ⟨.transportCut⟩⟩
]
private theorem jg_states_cover {cmd} (p : Phase cmd) : jgOf p ∈ jgStates := by
  cases p <;> simp [jgOf, jgStates]
private theorem jg_transitions_cover {cmd} {s t : Phase cmd} (m : Message cmd s t) :
    covers (edgeKey jgEdges) (jgOf s) (jgOf t) (jgMsgLabel m) = true := by
  cases m <;> simp [covers, edgeKey, jgEdges, jgOf, jgMsgLabel]

/-- Jobset gateway command session table. -/
public def jobsetGatewayTable : TransitionTable :=
  buildTable jgOf jgStates jgLabel jgEdges
end JobsetGateway

/-! ## 4. EvaluationStart -/
section EvaluationStart
open Hydra.Protocol.EvaluationStart

private inductive ESState | ready | awaiting | uncertain | admitted | existing | refused
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq
private def esLabel : ESState → String
  | .ready => "ready" | .awaiting => "awaiting" | .uncertain => "uncertain"
  | .admitted => "admitted" | .existing => "existing" | .refused => "refused"
private def esOf {req : Request Unit Unit} : Phase req → ESState
  | .ready => .ready | .awaiting => .awaiting | .uncertain => .uncertain
  | .admitted => .admitted | .existing => .existing | .refused _ => .refused
private def esMsgLabel {req : Request Unit Unit} {obs} {s t : Phase req} :
    Message req obs s t → String
  | .request => "request" | .retry => "retry" | .cut => "cut"
  | .unavailable _ => "unavailable" | .admitted _ => "admitted"
  | .existing _ => "existing" | .refused _ _ => "refused"
private def esReq : Request Unit Unit := { attempt := ⟨0, 0⟩, profile := () }
private def esStates : List ESState := [.ready, .awaiting, .uncertain, .admitted, .existing, .refused]
private abbrev ESRel (s t : Phase esReq) : Prop :=
  Nonempty (Message esReq (fun _ _ => True) s t)
private def esEdges : List (WitnessEdge (esOf (req := esReq)) ESRel) := [
  ⟨.ready, .awaiting, "request", _, _, rfl, rfl, ⟨.request⟩⟩,
  ⟨.uncertain, .awaiting, "retry", _, _, rfl, rfl, ⟨.retry⟩⟩,
  ⟨.awaiting, .uncertain, "cut", _, _, rfl, rfl, ⟨.cut⟩⟩,
  ⟨.awaiting, .uncertain, "unavailable", _, _, rfl, rfl, ⟨.unavailable trivial⟩⟩,
  ⟨.awaiting, .admitted, "admitted", _, _, rfl, rfl, ⟨.admitted trivial⟩⟩,
  ⟨.awaiting, .existing, "existing", _, _, rfl, rfl, ⟨.existing trivial⟩⟩,
  ⟨.awaiting, .refused, "refused", _, _, rfl, rfl, ⟨.refused .unknownProfile trivial⟩⟩
]
private theorem es_states_cover (p : Phase esReq) : esOf p ∈ esStates := by
  cases p <;> simp [esOf, esStates]
private theorem es_transitions_cover {obs} {s t : Phase esReq} (m : Message esReq obs s t) :
    covers (edgeKey esEdges) (esOf s) (esOf t) (esMsgLabel m) = true := by
  cases m <;> simp [covers, edgeKey, esEdges, esOf, esMsgLabel]

/-- Synchronous evaluator Start session table. -/
public def evaluationStartTable : TransitionTable :=
  buildTable esOf esStates esLabel esEdges
end EvaluationStart

/-! ## 5. AsyncEvaluationStart -/
section AsyncEvaluationStart
open Hydra.Protocol.AsyncEvaluationStart

private inductive AESState | ready | pending | uncertain | complete | refused
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq
private def aesLabel : AESState → String
  | .ready => "ready" | .pending => "pending" | .uncertain => "uncertain"
  | .complete => "complete" | .refused => "refused"
private def aesOf : State → AESState
  | .ready => .ready | .pending _ => .pending | .uncertain _ => .uncertain
  | .complete _ _ => .complete | .refused _ _ => .refused
private def aesEventLabel {P} : TransportEvent P → String
  | .submit _ => "submit" | .cut _ => "cut" | .confirm _ => "confirm"
  | .refuse _ _ => "refuse" | .discard _ => "discard"
private def aesReq : Hydra.Protocol.EvaluationStart.Request Unit Unit :=
  { attempt := ⟨0, 0⟩, profile := () }
private def aesEnv : Envelope Unit := Envelope.forStart aesReq 0 .admitted
private def aesBadEnv : Envelope Unit := { aesEnv with method := .readPage }
private def aesStates : List AESState := [.ready, .pending, .uncertain, .complete, .refused]
private abbrev AESRel (s t : State) : Prop :=
  ∃ ev, Step aesReq (fun _ _ _ => True) s ev t
private def aesEdges : List (WitnessEdge aesOf AESRel) := [
  ⟨.ready, .pending, "submit", _, _, rfl, rfl, ⟨_, .submit⟩⟩,
  ⟨.pending, .uncertain, "cut", _, _, rfl, rfl, ⟨_, .cut 0⟩⟩,
  ⟨.uncertain, .pending, "submit", _, _, rfl, rfl, ⟨_, .retry 0⟩⟩,
  ⟨.pending, .complete, "confirm", _, _, rfl, rfl,
    ⟨_, .confirm (envelope := aesEnv) ⟨rfl, rfl, rfl, rfl, rfl⟩ trivial⟩⟩,
  ⟨.pending, .refused, "refuse", _, _, rfl, rfl, ⟨_, .refuse 0 .unknownProfile trivial⟩⟩,
  ⟨.ready, .ready, "discard", .ready, .ready, rfl, rfl,
    ⟨_, .discard (envelope := aesBadEnv) (by simp [State.accepts])⟩⟩,
  ⟨.pending, .pending, "discard", .pending 0, .pending 0, rfl, rfl,
    ⟨_, .discard (envelope := aesBadEnv) (by simp [State.accepts, Envelope.matches, aesBadEnv, aesEnv, Envelope.forStart])⟩⟩,
  ⟨.uncertain, .uncertain, "discard", .uncertain 0, .uncertain 0, rfl, rfl,
    ⟨_, .discard (envelope := aesBadEnv) (by simp [State.accepts])⟩⟩,
  ⟨.complete, .complete, "discard", .complete 0 .admitted, .complete 0 .admitted, rfl, rfl,
    ⟨_, .discard (envelope := aesBadEnv) (by simp [State.accepts])⟩⟩,
  ⟨.refused, .refused, "discard", .refused 0 .unknownProfile, .refused 0 .unknownProfile, rfl, rfl,
    ⟨_, .discard (envelope := aesBadEnv) (by simp [State.accepts])⟩⟩
]
private theorem aes_states_cover (p : State) : aesOf p ∈ aesStates := by
  cases p <;> simp [aesOf, aesStates]
private theorem aes_transitions_cover {req : Hydra.Protocol.EvaluationStart.Request Unit Unit} {obs}
    {s t : State} {ev : TransportEvent Unit} (step : Step req obs s ev t) :
    covers (edgeKey aesEdges) (aesOf s) (aesOf t) (aesEventLabel ev) = true := by
  cases step with
  | discard _ => cases s <;> simp [covers, edgeKey, aesEdges, aesOf, aesEventLabel]
  | _ => simp [covers, edgeKey, aesEdges, aesOf, aesEventLabel]

/-- Asynchronous correlated evaluator Start transport table. -/
public def asyncEvaluationStartTable : TransitionTable :=
  buildTable aesOf aesStates aesLabel aesEdges
end AsyncEvaluationStart

/-! ## 6. EvaluationPrelaunch -/
section EvaluationPrelaunch
open Hydra.Protocol.EvaluationPrelaunch

private inductive EPState | ready | awaiting | uncertain | excluded | occupied | conflict
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq
private def epLabel : EPState → String
  | .ready => "ready" | .awaiting => "awaiting" | .uncertain => "uncertain"
  | .excluded => "excluded" | .occupied => "occupied" | .conflict => "conflict"
private def epOf : Phase → EPState
  | .ready => .ready | .awaiting => .awaiting | .uncertain => .uncertain
  | .excluded => .excluded | .occupied => .occupied | .conflict => .conflict
private def epMsgLabel {s t : Phase} : Message s t → String
  | .submit => "submit" | .cut => "cut" | .retry => "retry"
  | .created => "created" | .replayed => "replayed"
  | .occupied => "occupied" | .conflict => "conflict"
private def epStates : List EPState := [.ready, .awaiting, .uncertain, .excluded, .occupied, .conflict]
private abbrev EPRel (s t : Phase) : Prop := Nonempty (Message s t)
private def epEdges : List (WitnessEdge epOf EPRel) := [
  ⟨.ready, .awaiting, "submit", _, _, rfl, rfl, ⟨.submit⟩⟩,
  ⟨.awaiting, .uncertain, "cut", _, _, rfl, rfl, ⟨.cut⟩⟩,
  ⟨.uncertain, .awaiting, "retry", _, _, rfl, rfl, ⟨.retry⟩⟩,
  ⟨.awaiting, .excluded, "created", _, _, rfl, rfl, ⟨.created⟩⟩,
  ⟨.awaiting, .excluded, "replayed", _, _, rfl, rfl, ⟨.replayed⟩⟩,
  ⟨.awaiting, .occupied, "occupied", _, _, rfl, rfl, ⟨.occupied⟩⟩,
  ⟨.awaiting, .conflict, "conflict", _, _, rfl, rfl, ⟨.conflict⟩⟩
]
private theorem ep_states_cover (p : Phase) : epOf p ∈ epStates := by
  cases p <;> simp [epOf, epStates]
private theorem ep_transitions_cover {s t : Phase} (m : Message s t) :
    covers (edgeKey epEdges) (epOf s) (epOf t) (epMsgLabel m) = true := by
  cases m <;> simp [covers, edgeKey, epEdges, epOf, epMsgLabel]

/-- Evaluator prelaunch bind-and-seal caller session table. -/
public def evaluationPrelaunchTable : TransitionTable :=
  buildTable epOf epStates epLabel epEdges
end EvaluationPrelaunch

/-! ## 7. EvaluationRecovery -/
section EvaluationRecovery
open Hydra.Protocol.EvaluationRecovery

private inductive ERState | ready | awaiting | uncertain | granted | pending | retrying | confirmed
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq
private def erLabel : ERState → String
  | .ready => "ready" | .awaiting => "awaiting" | .uncertain => "uncertain"
  | .granted => "granted" | .pending => "pending" | .retrying => "retrying"
  | .confirmed => "confirmed"
private def erOf : Phase → ERState
  | .ready => .ready | .awaiting => .awaiting | .uncertain => .uncertain
  | .granted => .granted | .pending _ => .pending | .retrying _ => .retrying
  | .confirmed _ _ => .confirmed
private def erMsgLabel {p : Plan} {o : Observation} {s t : Phase} :
    Message p o s t → String
  | .submit => "submit" | .grantCut => "grantCut" | .retryGrant => "retryGrant"
  | .granted _ => "granted" | .start _ => "start" | .cut _ => "cut"
  | .retry _ _ => "retry" | .discard _ _ _ => "discard" | .confirm _ _ _ _ => "confirm"
private def erStates : List ERState :=
  [.ready, .awaiting, .uncertain, .granted, .pending, .retrying, .confirmed]
private def erTrueObs : Observation :=
  { grant := fun _ _ => True, current := fun _ _ _ => True, begin := fun _ _ _ => True }
private abbrev ERRel (s t : Phase) : Prop :=
  ∀ p : Plan, Nonempty (Message p erTrueObs s t)
private def erEdges : List (WitnessEdge erOf ERRel) := [
  ⟨.ready, .awaiting, "submit", .ready, .awaiting, rfl, rfl, fun _ => ⟨.submit⟩⟩,
  ⟨.awaiting, .uncertain, "grantCut", .awaiting, .uncertain, rfl, rfl, fun _ => ⟨.grantCut⟩⟩,
  ⟨.uncertain, .awaiting, "retryGrant", .uncertain, .awaiting, rfl, rfl, fun _ => ⟨.retryGrant⟩⟩,
  ⟨.awaiting, .granted, "granted", .awaiting, .granted, rfl, rfl, fun _ => ⟨.granted trivial⟩⟩,
  ⟨.granted, .pending, "start", .granted, .pending 0, rfl, rfl, fun _ => ⟨.start trivial⟩⟩,
  ⟨.pending, .retrying, "cut", .pending 0, .retrying 0, rfl, rfl, fun _ => ⟨.cut 0⟩⟩,
  ⟨.retrying, .pending, "retry", .retrying 0, .pending 1, rfl, rfl, fun _ => ⟨.retry 0 trivial⟩⟩,
  ⟨.pending, .pending, "discard", .pending 0, .pending 0, rfl, rfl, fun p =>
    ⟨.discard 0 { Hydra.Protocol.AsyncEvaluationStart.Envelope.forStart (request p.next) 0 .admitted with method := .readPage }
      (by simp [Hydra.Protocol.AsyncEvaluationStart.Envelope.matches, Hydra.Protocol.AsyncEvaluationStart.Envelope.forStart])⟩⟩,
  ⟨.pending, .confirmed, "confirm", .pending 0, .confirmed 0 .admitted, rfl, rfl, fun p =>
    ⟨.confirm 0 (Hydra.Protocol.AsyncEvaluationStart.Envelope.forStart (request p.next) 0 .admitted)
      ⟨rfl, rfl, rfl, rfl, rfl⟩ trivial⟩⟩
]
private theorem er_states_cover (p : Phase) : erOf p ∈ erStates := by
  cases p <;> simp [erOf, erStates]
private theorem er_transitions_cover {p : Plan} {o : Observation} {s t : Phase}
    (m : Message p o s t) :
    covers (edgeKey erEdges) (erOf s) (erOf t) (erMsgLabel m) = true := by
  cases m <;> simp [covers, edgeKey, erEdges, erOf, erMsgLabel]

/-- Evaluator recovery session table. -/
public def evaluationRecoveryTable : TransitionTable :=
  buildTable erOf erStates erLabel erEdges
end EvaluationRecovery

/-! ## 8. EvaluationShard -/
section EvaluationShard
open Hydra.Protocol.EvaluationShard

private inductive EShState | starting | reading | published
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq
private def eshLabel : EShState → String
  | .starting => "starting" | .reading => "reading" | .published => "published"
private def eshOf {a : Assignment Unit Unit Unit} : Phase a Unit Unit → EShState
  | .starting _ => .starting | .reading _ => .reading | .published _ _ => .published
private def eshMsgLabel {a : Assignment Unit Unit Unit}
    {pol : Policy a Unit Unit Unit} {s t : Phase a Unit Unit} :
    Message a pol s t → String
  | .start _ => "start" | .readNew => "readNew" | .readReplay => "readReplay"
  | .page _ _ => "page" | .publish _ => "publish"
private def eshAssign : Assignment Unit Unit Unit :=
  { child := ⟨0, 0⟩, profile := (), binding := { parent := ⟨0, 0⟩, scope := Set.univ, source := () } }
private def eshPolicy : Policy eshAssign Unit Unit Unit :=
  { observedBegin := fun _ _ => True
    reportNames := fun _ => ∅
    successful := fun _ => True
    certifies := fun _ => True }
private def eshStates : List EShState := [.starting, .reading, .published]
private abbrev EShRel (s t : Phase eshAssign Unit Unit) : Prop :=
  Nonempty (Message eshAssign eshPolicy s t)
private def eshCur : Hydra.Protocol.EvaluationPages.Cursor (Binding Unit Unit) Unit :=
  { Hydra.Protocol.EvaluationShard.Assignment.cursor (Outcome := Unit) eshAssign with
    terminal := some ⟨0, ()⟩ }
private def eshEdges : List (WitnessEdge (eshOf (a := eshAssign)) EShRel) := [
  ⟨.starting, .starting, "start", _, _, rfl, rfl, ⟨.start .request⟩⟩,
  ⟨.starting, .reading, "readNew", _, _, rfl, rfl, ⟨.readNew⟩⟩,
  ⟨.starting, .reading, "readReplay", _, _, rfl, rfl, ⟨.readReplay⟩⟩,
  ⟨.reading, .reading, "page", _, _, rfl, rfl,
    ⟨.page (.pull eshAssign.cursor 1 Nat.zero_lt_one) (by simp [scopedMessage])⟩⟩,
  ⟨.reading, .published, "publish",
    .reading (.ended eshCur),
    .published eshCur ⟨∅, ⟨0, ()⟩, ()⟩,
    rfl, rfl, ⟨.publish {
      sameTerminal := rfl
      success := trivial
      subset := fun _ h => False.elim h
      certificate := trivial
    }⟩⟩
]
private theorem esh_states_cover (p : Phase eshAssign Unit Unit) : eshOf p ∈ eshStates := by
  cases p <;> simp [eshOf, eshStates]
private theorem esh_transitions_cover {pol : Policy eshAssign Unit Unit Unit}
    {s t : Phase eshAssign Unit Unit} (m : Message eshAssign pol s t) :
    covers (edgeKey eshEdges) (eshOf s) (eshOf t) (eshMsgLabel m) = true := by
  cases m <;> simp [covers, edgeKey, eshEdges, eshOf, eshMsgLabel]

/-- Evaluation shard session table. -/
public def evaluationShardTable : TransitionTable :=
  buildTable eshOf eshStates eshLabel eshEdges
end EvaluationShard

/-! ## 9. EvaluationPages -/
section EvaluationPages
open Hydra.Protocol.EvaluationPages

private inductive EPgState | ready | awaiting | retry | unavailable | ended
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq
private def epgLabel : EPgState → String
  | .ready => "ready" | .awaiting => "awaiting" | .retry => "retry"
  | .unavailable => "unavailable" | .ended => "ended"
private def epgOf : Phase Unit Unit → EPgState
  | .ready _ => .ready | .awaiting _ _ => .awaiting | .retry _ => .retry
  | .unavailable _ _ => .unavailable | .ended _ => .ended
private def epgMsgLabel {s t : Phase Unit Unit} : Message Unit s t → String
  | .pull .. => "pull" | .retryPull .. => "retryPull" | .more .. => "more"
  | .finish .. => "finish" | .transportFailure .. => "transportFailure"
  | .unknownAttempt .. => "unknownAttempt" | .offsetAhead .. => "offsetAhead"
  | .expired .. => "expired"
private def epgCur0 : Cursor Unit Unit := Cursor.initial ⟨0, 0⟩ ()
private def epgCur1 : Cursor Unit Unit := { epgCur0 with ordinal := 1 }
private def epgOpenPage : Hydra.Evaluator.Journal.Page Unit Unit Unit :=
  { attempt := ⟨0, 0⟩, source := (), start := 0, reports := #[], terminal := none }
private def epgEndPage : Hydra.Evaluator.Journal.Page Unit Unit Unit :=
  { attempt := ⟨0, 0⟩, source := (), start := 0, reports := #[], terminal := some ⟨0, ()⟩ }
private def epgStates : List EPgState := [.ready, .awaiting, .retry, .unavailable, .ended]
private abbrev EPgRel (s t : Phase Unit Unit) : Prop := Nonempty (Message Unit s t)
private def epgEdges : List (WitnessEdge epgOf EPgRel) := [
  ⟨.ready, .awaiting, "pull", _, _, rfl, rfl, ⟨.pull epgCur0 1 (by decide)⟩⟩,
  ⟨.retry, .awaiting, "retryPull", _, _, rfl, rfl, ⟨.retryPull epgCur0 1 (by decide)⟩⟩,
  ⟨.awaiting, .ready, "more", _, _, rfl, rfl,
    ⟨.more epgCur0 1 epgOpenPage
      { sameAttempt := rfl, sameSource := rfl, sameStart := rfl
        withinLimit := by decide
        contiguous := fun i => nomatch i
        sameTerminal := by simp [epgCur0, Cursor.initial]
        withinTerminal := by simp [Cursor.advance, epgCur0, Cursor.initial, epgOpenPage]
        includesUnread := by simp [Cursor.advance, epgCur0, Cursor.initial, epgOpenPage] }
      (by simp [Cursor.Drained, Cursor.advance, epgCur0, Cursor.initial, epgOpenPage])⟩⟩,
  ⟨.awaiting, .ended, "finish", _, _, rfl, rfl,
    ⟨.finish epgCur0 1 epgEndPage
      { sameAttempt := rfl, sameSource := rfl, sameStart := rfl
        withinLimit := by decide
        contiguous := fun i => nomatch i
        sameTerminal := by simp [epgCur0, Cursor.initial]
        withinTerminal := by simp [Cursor.advance, epgCur0, Cursor.initial, epgEndPage]
        includesUnread := by simp [Cursor.advance, epgCur0, Cursor.initial, epgEndPage] }
      ⟨⟨0, ()⟩, by simp [Cursor.advance, epgCur0, Cursor.initial, epgEndPage],
        by simp [Cursor.advance, epgCur0, Cursor.initial, epgEndPage]⟩⟩⟩,
  ⟨.awaiting, .retry, "transportFailure", _, _, rfl, rfl, ⟨.transportFailure epgCur0 1⟩⟩,
  ⟨.awaiting, .unavailable, "unknownAttempt", _, _, rfl, rfl, ⟨.unknownAttempt epgCur0 1⟩⟩,
  ⟨.awaiting, .unavailable, "offsetAhead", _, _, rfl, rfl, ⟨.offsetAhead epgCur1 1 0 (by decide)⟩⟩,
  ⟨.awaiting, .unavailable, "expired", _, _, rfl, rfl, ⟨.expired epgCur0 1 1 (Nat.zero_lt_one)⟩⟩
]
private theorem epg_states_cover (p : Phase Unit Unit) : epgOf p ∈ epgStates := by
  cases p <;> simp [epgOf, epgStates]
private theorem epg_transitions_cover {s t : Phase Unit Unit} (m : Message Unit s t) :
    covers (edgeKey epgEdges) (epgOf s) (epgOf t) (epgMsgLabel m) = true := by
  cases m <;> simp [covers, edgeKey, epgEdges, epgOf, epgMsgLabel]

/-- Remote report-page reader session table. -/
public def evaluationPagesTable : TransitionTable :=
  buildTable epgOf epgStates epgLabel epgEdges
end EvaluationPages

/-! ## 10. ReportMaterialization -/
section ReportMaterialization
open Hydra.Protocol.ReportMaterialization

private inductive RMState | ready | working | checkpointed
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq
private def rmLabel : RMState → String
  | .ready => "ready" | .working => "working" | .checkpointed => "checkpointed"
private def rmOf : Phase Unit → RMState
  | .ready => .ready | .working _ _ => .working | .checkpointed _ => .checkpointed
private def rmMsgLabel {sel rec ret} {s t : Phase Unit} :
    Message sel rec ret s t → String
  | .receivePage => "receivePage" | .request .. => "request" | .replyLost .. => "replyLost"
  | .registered .. => "registered" | .retained .. => "retained" | .checkpoint .. => "checkpoint"
private def rmStates : List RMState := [.ready, .working, .checkpointed]
private abbrev RMRel (s t : Phase Unit) : Prop :=
  Nonempty (Message (Item := Unit) Set.univ (fun _ _ => True) (fun _ => True) s t)
private def rmEdges : List (WitnessEdge rmOf RMRel) := [
  ⟨.ready, .working, "receivePage", _, _, rfl, rfl, ⟨.receivePage⟩⟩,
  ⟨.working, .working, "request", _, _, rfl, rfl, ⟨.request (requested := ∅) (secured := ∅) () trivial⟩⟩,
  ⟨.working, .working, "replyLost", _, _, rfl, rfl, ⟨.replyLost (requested := Set.univ) (secured := ∅) () trivial⟩⟩,
  ⟨.working, .working, "registered", _, _, rfl, rfl,
    ⟨.registered (requested := Set.univ) (secured := ∅) () ⟨0, 0⟩ trivial trivial⟩⟩,
  ⟨.working, .working, "retained", _, _, rfl, rfl, ⟨.retained (requested := ∅) (secured := ∅) () trivial trivial⟩⟩,
  ⟨.working, .checkpointed, "checkpoint", _, _, rfl, rfl,
    ⟨.checkpoint (requested := Set.univ) (secured := Set.univ) (fun _ h => h)⟩⟩
]
private theorem rm_states_cover (p : Phase Unit) : rmOf p ∈ rmStates := by
  cases p <;> simp [rmOf, rmStates]
private theorem rm_transitions_cover {sel rec ret} {s t : Phase Unit}
    (m : Message sel rec ret s t) :
    covers (edgeKey rmEdges) (rmOf s) (rmOf t) (rmMsgLabel m) = true := by
  cases m <;> simp [covers, edgeKey, rmEdges, rmOf, rmMsgLabel]

/-- Report registration session table. -/
public def reportMaterializationTable : TransitionTable :=
  buildTable rmOf rmStates rmLabel rmEdges
end ReportMaterialization

/-! ## 11. ReportMaterialization.Ordered -/
section ReportMaterializationOrdered
open Hydra.Protocol.ReportMaterialization.Ordered

private inductive RMOState | ready | working | waiting | callback | guarded | stopped | checkpointed
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq
private def rmoLabel : RMOState → String
  | .ready => "ready" | .working => "working" | .waiting => "waiting"
  | .callback => "callback" | .guarded => "guarded" | .stopped => "stopped"
  | .checkpointed => "checkpointed"
private def rmoOf {items : List Unit} : State items → RMOState
  | .ready => .ready | .working _ => .working | .waiting _ => .waiting
  | .callback _ _ => .callback | .guarded _ => .guarded | .stopped _ _ => .stopped
  | .checkpointed _ => .checkpointed
private def rmoEventLabel {I} : Event I → String
  | .page => "page" | .request _ => "request" | .receipt _ _ => "receipt"
  | .lost _ => "lost" | .refused _ => "refused" | .returned _ _ => "returned"
  | .callbackFailed => "callbackFailed" | .notified => "notified"
  | .pageFailed => "pageFailed" | .checkpoint => "checkpoint"
private def rmoStates : List RMOState :=
  [.ready, .working, .waiting, .callback, .guarded, .stopped, .checkpointed]
private def rmoP1Full : Prefix [()] [] := ⟨[((), ⟨0, 0⟩)], rfl⟩
private def rmoP1Open : Prefix [()] [()] := ⟨[], rfl⟩
private def rmoP0Full : Prefix ([] : List Unit) [] := ⟨[], rfl⟩
private structure RMOEdge where
  source : RMOState
  target : RMOState
  label : String
  witness : ∃ (items : List Unit) (a b : State items) (ev : Event Unit),
    rmoOf a = source ∧ rmoOf b = target ∧ Move (fun _ _ => True) True a ev b
private def rmoEdges : List RMOEdge := [
  ⟨.ready, .working, "page", ⟨[()], _, _, _, rfl, rfl, .receive⟩⟩,
  ⟨.working, .waiting, "request", ⟨[()], _, _, _, rfl, rfl, .request rmoP1Open⟩⟩,
  ⟨.waiting, .stopped, "lost", ⟨[()], _, _, _, rfl, rfl, .lost rmoP1Open⟩⟩,
  ⟨.waiting, .stopped, "refused", ⟨[()], _, _, _, rfl, rfl, .refused rmoP1Open⟩⟩,
  ⟨.waiting, .callback, "receipt", ⟨[()], _, _, _, rfl, rfl, .receipt rmoP1Open (k := ⟨0, 0⟩) trivial⟩⟩,
  ⟨.callback, .working, "returned", ⟨[()], _, _, _, rfl, rfl, .returned rmoP1Open ⟨0, 0⟩⟩⟩,
  ⟨.callback, .stopped, "callbackFailed", ⟨[()], _, _, _, rfl, rfl, .callbackFailed rmoP1Open ⟨0, 0⟩⟩⟩,
  ⟨.working, .guarded, "notified", ⟨[()], _, _, _, rfl, rfl, .notified rmoP1Full (by decide)⟩⟩,
  ⟨.working, .stopped, "pageFailed", ⟨[()], _, _, _, rfl, rfl, .pageFailed rmoP1Full (by decide)⟩⟩,
  ⟨.working, .checkpointed, "checkpoint", ⟨[], _, _, _, rfl, rfl, .empty rmoP0Full rfl trivial⟩⟩,
  ⟨.guarded, .checkpointed, "checkpoint", ⟨[()], _, _, _, rfl, rfl, .checkpoint rmoP1Full (by decide) trivial⟩⟩
]
private theorem rmo_states_cover {items} (p : State items) : rmoOf p ∈ rmoStates := by
  cases p <;> simp [rmoOf, rmoStates]
private theorem rmo_transitions_cover {items} {rec guard} {s t : State items} {ev}
    (m : Move rec guard s ev t) :
    covers (rmoEdges.map fun r => (r.source, r.target, r.label)) (rmoOf s) (rmoOf t) (rmoEventLabel ev) = true := by
  cases m <;> simp [covers, rmoEdges, rmoOf, rmoEventLabel]

/-- Ordered report-registration pass table. -/
public def reportMaterializationOrderedTable : TransitionTable := {
  states := (rmoStates.map rmoLabel).toArray
  edges := (rmoEdges.map fun r => (rmoLabel r.source, rmoLabel r.target, r.label)).toArray
}
end ReportMaterializationOrdered

/-! ## 12. PlacementUpload -/
section PlacementUpload
open Hydra.Protocol.Placement.Upload.Session

private inductive PUState | ready | sending | reading | done
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq
private def puLabel : PUState → String
  | .ready => "ready" | .sending => "sending" | .reading => "reading" | .done => "done"
private def puOf : Phase → PUState
  | .ready => .ready | .sending _ _ => .sending | .reading _ _ _ => .reading | .done _ => .done
private def puMsgLabel {snap} {s t : Phase} : Message snap s t → String
  | .begin _ => "begin" | .append .. => "append" | .finish .. => "finish"
  | .read .. => "read" | .release .. => "release"
private def puReq0 : Hydra.Scheduler.Snapshot.Request := { id := "r", kind := .evaluation, alternatives := #[] }
private def puSnap : Hydra.Scheduler.Snapshot := { id := "s", resources := #[], requests := #[puReq0] }
private def puPlan : Hydra.Scheduler.Snapshot.Plan := { snapshotId := "s", selected := #[] }
private def puStates : List PUState := [.ready, .sending, .reading, .done]
private structure PUEdge where
  source : PUState
  target : PUState
  label : String
  witness : puSnap.validate puPlan = .ok () →
    ∃ a b, puOf a = source ∧ puOf b = target ∧ Nonempty (Message puSnap a b)
private def puEdges : List PUEdge := [
  ⟨.ready, .sending, "begin", fun _ => ⟨_, _, rfl, rfl, ⟨.begin "t"⟩⟩⟩,
  ⟨.sending, .sending, "append", fun _ =>
    ⟨_, _, rfl, rfl, ⟨.append "t" [] [puReq0] (by decide) (by simp [puSnap])⟩⟩⟩,
  ⟨.sending, .reading, "finish", fun _ => ⟨_, _, rfl, rfl, ⟨.finish "t" 0 (by decide)⟩⟩⟩,
  ⟨.reading, .reading, "read", fun _ =>
    ⟨_, _, rfl, rfl, ⟨.read "t" 1 [] [⟨"r", .evaluation, ⟨"a", "m", #[]⟩⟩] (by decide) (by decide)⟩⟩⟩,
  ⟨.reading, .done, "release", fun h =>
    ⟨_, _, rfl, rfl, ⟨.release "t" puPlan rfl h⟩⟩⟩
]
private theorem pu_states_cover (p : Phase) : puOf p ∈ puStates := by
  cases p <;> simp [puOf, puStates]
private theorem pu_transitions_cover {snap} {s t : Phase} (m : Message snap s t) :
    covers (puEdges.map fun r => (r.source, r.target, r.label)) (puOf s) (puOf t) (puMsgLabel m) = true := by
  cases m <;> simp [covers, puEdges, puOf, puMsgLabel]

/-- Placement snapshot upload session table. -/
public def placementUploadTable : TransitionTable := {
  states := (puStates.map puLabel).toArray
  edges := (puEdges.map fun r => (puLabel r.source, puLabel r.target, r.label)).toArray
}
end PlacementUpload

/-! ## 13. ReservationGrant -/
section ReservationGrant
open Hydra.Protocol.ReservationGrant

private inductive RGState | ready | awaiting | uncertain | reservationRefused | answered
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq
private def rgLabel : RGState → String
  | .ready => "ready" | .awaiting => "awaiting" | .uncertain => "uncertain"
  | .reservationRefused => "reservationRefused" | .answered => "answered"
private def rgOf {I} : Phase I → RGState
  | .ready _ => .ready | .awaiting _ => .awaiting | .uncertain _ => .uncertain
  | .reservationRefused _ => .reservationRefused | .answered _ _ => .answered
private def rgMsgLabel {obs} {s t : Phase Unit} : Message obs s t → String
  | .request _ => "request" | .retryUncertain _ => "retryUncertain"
  | .retryReservation _ => "retryReservation" | .transportCut _ => "transportCut"
  | .refused _ _ => "refused" | .reply _ _ _ => "reply"
private def rgStates : List RGState :=
  [.ready, .awaiting, .uncertain, .reservationRefused, .answered]
private abbrev RGRel (s t : Phase Unit) : Prop :=
  Nonempty (Message (Input := Unit) (fun _ _ => True) s t)
private def rgEdges : List (WitnessEdge (rgOf (I := Unit)) RGRel) := [
  ⟨.ready, .awaiting, "request", _, _, rfl, rfl, ⟨.request ()⟩⟩,
  ⟨.awaiting, .uncertain, "transportCut", _, _, rfl, rfl, ⟨.transportCut ()⟩⟩,
  ⟨.uncertain, .awaiting, "retryUncertain", _, _, rfl, rfl, ⟨.retryUncertain ()⟩⟩,
  ⟨.awaiting, .reservationRefused, "refused", _, _, rfl, rfl, ⟨.refused () trivial⟩⟩,
  ⟨.reservationRefused, .awaiting, "retryReservation", _, _, rfl, rfl, ⟨.retryReservation ()⟩⟩,
  ⟨.awaiting, .answered, "reply", _, _, rfl, rfl, ⟨.reply () .conflict trivial⟩⟩
]
private theorem rg_states_cover (p : Phase Unit) : rgOf p ∈ rgStates := by
  cases p <;> simp [rgOf, rgStates]
private theorem rg_transitions_cover {obs} {s t : Phase Unit} (m : Message obs s t) :
    covers (edgeKey rgEdges) (rgOf s) (rgOf t) (rgMsgLabel m) = true := by
  cases m <;> simp [covers, edgeKey, rgEdges, rgOf, rgMsgLabel]

/-- Planner reservation and grant session table. -/
public def reservationGrantTable : TransitionTable :=
  buildTable rgOf rgStates rgLabel rgEdges
end ReservationGrant

/-! ## 14. CompletionSession -/
section CompletionSession
open Hydra.Protocol.CompletionSession

private inductive CSState | ready | assigned | completed
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq
private def csLabel : CSState → String
  | .ready => "ready" | .assigned => "assigned" | .completed => "completed"
private def csOf {I O} : Phase I O → CSState
  | .ready => .ready | .assigned _ => .assigned | .completed _ _ => .completed
private def csMsgLabel {I O} {s t : Phase I O} : Message s t → String
  | .assign _ => "assign" | .complete _ _ => "complete"
private def csStates : List CSState := [.ready, .assigned, .completed]
private abbrev CSRel (s t : Phase Unit Unit) : Prop := Nonempty (Message s t)
private def csEdges : List (WitnessEdge (csOf (I := Unit) (O := Unit)) CSRel) := [
  ⟨.ready, .assigned, "assign", _, _, rfl, rfl, ⟨.assign ()⟩⟩,
  ⟨.assigned, .completed, "complete", _, _, rfl, rfl, ⟨.complete () ()⟩⟩
]
private theorem cs_states_cover (p : Phase Unit Unit) : csOf p ∈ csStates := by
  cases p <;> simp [csOf, csStates]
private theorem cs_transitions_cover {s t : Phase Unit Unit} (m : Message s t) :
    covers (edgeKey csEdges) (csOf s) (csOf t) (csMsgLabel m) = true := by
  cases m <;> simp [covers, edgeKey, csEdges, csOf, csMsgLabel]

/-- Worker completion session table. -/
public def completionSessionTable : TransitionTable :=
  buildTable csOf csStates csLabel csEdges
end CompletionSession

/-! ## 15. Reconciliation -/
section Reconciliation
open Hydra.Protocol.Reconciliation

private inductive RCState
  | ready | awaitingKeys | listed | awaitingDispatch | noDispatch | dispatchFound
  | assigned | reported | resolving | resolved | readFailed | resolutionUncertain
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq
private def rcLabel : RCState → String
  | .ready => "ready" | .awaitingKeys => "awaitingKeys" | .listed => "listed"
  | .awaitingDispatch => "awaitingDispatch" | .noDispatch => "noDispatch"
  | .dispatchFound => "dispatchFound" | .assigned => "assigned" | .reported => "reported"
  | .resolving => "resolving" | .resolved => "resolved" | .readFailed => "readFailed"
  | .resolutionUncertain => "resolutionUncertain"
private def rcOf : Phase Unit Unit Unit → RCState
  | .ready => .ready | .awaitingKeys => .awaitingKeys | .listed _ => .listed
  | .awaitingDispatch _ => .awaitingDispatch | .noDispatch _ => .noDispatch
  | .dispatchFound _ _ => .dispatchFound | .assigned _ _ => .assigned
  | .reported _ _ _ => .reported | .resolving _ _ _ => .resolving
  | .resolved _ _ _ _ => .resolved | .readFailed => .readFailed
  | .resolutionUncertain _ _ _ => .resolutionUncertain
private def rcMsgLabel {s t : Phase Unit Unit Unit} : Message s t → String
  | .requestKeys => "requestKeys" | .keys _ => "keys" | .chooseKey _ _ => "chooseKey"
  | .noDispatch _ => "noDispatch" | .dispatch _ _ => "dispatch"
  | .scopeReadFailed => "scopeReadFailed" | .dispatchReadFailed _ => "dispatchReadFailed"
  | .assignWork _ _ _ => "assignWork" | .workerReport _ _ _ _ => "workerReport"
  | .resolutionRequested _ _ _ => "resolutionRequested"
  | .resolutionReply _ _ _ _ => "resolutionReply"
  | .resolutionFailed _ _ _ => "resolutionFailed"
private def rcKey : Hydra.Completion.Key := ⟨0, 0⟩
private def rcDisp : Hydra.Completion.GrantRecovery.Dispatch Unit Unit Unit := ⟨(), (), 0, ()⟩
private def rcStates : List RCState := [
  .ready, .awaitingKeys, .listed, .awaitingDispatch, .noDispatch, .dispatchFound,
  .assigned, .reported, .resolving, .resolved, .readFailed, .resolutionUncertain
]
private abbrev RCRel (s t : Phase Unit Unit Unit) : Prop := Nonempty (Message s t)
private def rcEdges : List (WitnessEdge rcOf RCRel) := [
  ⟨.ready, .awaitingKeys, "requestKeys", _, _, rfl, rfl, ⟨.requestKeys⟩⟩,
  ⟨.awaitingKeys, .listed, "keys", _, _, rfl, rfl, ⟨.keys [rcKey]⟩⟩,
  ⟨.listed, .awaitingDispatch, "chooseKey", .listed [rcKey], .awaitingDispatch rcKey, rfl, rfl,
    ⟨.chooseKey (keys := [rcKey]) rcKey List.mem_cons_self⟩⟩,
  ⟨.awaitingDispatch, .noDispatch, "noDispatch", _, _, rfl, rfl, ⟨.noDispatch rcKey⟩⟩,
  ⟨.awaitingDispatch, .dispatchFound, "dispatch", _, _, rfl, rfl, ⟨.dispatch rcKey rcDisp⟩⟩,
  ⟨.awaitingKeys, .readFailed, "scopeReadFailed", _, _, rfl, rfl, ⟨.scopeReadFailed⟩⟩,
  ⟨.awaitingDispatch, .readFailed, "dispatchReadFailed", _, _, rfl, rfl, ⟨.dispatchReadFailed rcKey⟩⟩,
  ⟨.dispatchFound, .assigned, "assignWork", _, _, rfl, rfl, ⟨.assignWork rcKey rcDisp (.assign _)⟩⟩,
  ⟨.assigned, .reported, "workerReport", _, _, rfl, rfl, ⟨.workerReport rcKey rcDisp .succeeded (.complete _ _)⟩⟩,
  ⟨.reported, .resolving, "resolutionRequested", _, _, rfl, rfl, ⟨.resolutionRequested rcKey rcDisp .succeeded⟩⟩,
  ⟨.resolving, .resolved, "resolutionReply", _, _, rfl, rfl, ⟨.resolutionReply rcKey rcDisp .succeeded .committed⟩⟩,
  ⟨.resolving, .resolutionUncertain, "resolutionFailed", _, _, rfl, rfl, ⟨.resolutionFailed rcKey rcDisp .succeeded⟩⟩
]
private theorem rc_states_cover (p : Phase Unit Unit Unit) : rcOf p ∈ rcStates := by
  cases p <;> simp [rcOf, rcStates]
private theorem rc_transitions_cover {s t : Phase Unit Unit Unit} (m : Message s t) :
    covers (edgeKey rcEdges) (rcOf s) (rcOf t) (rcMsgLabel m) = true := by
  cases m <;> simp [covers, edgeKey, rcEdges, rcOf, rcMsgLabel]

/-- Dispatch reconciliation cycle table. -/
public def reconciliationTable : TransitionTable :=
  buildTable rcOf rcStates rcLabel rcEdges
end Reconciliation

end HydraDocs.SessionDiagramData
