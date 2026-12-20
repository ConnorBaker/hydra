module

public import Cslib.Languages.Mech.Choreography.Basic
public import Cslib.Languages.StatefulProcesses.Network
public import HydraSessions.Transcript

/-! Literal two-party communications. Projection determines all synchronous
prefixes for two projections of the same message list. Receivers do not
compare values. Application rules determine which lists are legal. -/

open Hydra.Sessions

namespace Hydra.Protocol.Dialogue

open Cslib Cslib.StatefulProcesses

/-- The two participants of a dialogue. -/
public inductive Role where
  /-- The initiating caller role. -/
  | client
  /-- The responding service role. -/
  | service
  deriving DecidableEq

/-- The other participant receives the value. -/
@[expose] public def Role.other : Role → Role
  | .client => .service
  | .service => .client

/-- Private stores for both participants in a dialogue. -/
public abbrev Store (Val : Type) := (Transcript.sig Role Val).Store
/-- Global choreography type for a dialogue. -/
public abbrev Global (Val : Type) := Languages.Mech.Choreography Role (Transcript.sig Role Val) Empty Empty
/-- Projected local process type for a dialogue participant. -/
public abbrev Endpoint (Val : Type) := Process Role (Transcript.localSig Val) Empty Empty
/-- Synchronous configuration of a dialogue network. -/
public abbrev Configuration (Val : Type) := Cfg Role (Transcript.sig Role Val) Empty Empty
/-- Synchronous transition label for a dialogue. -/
public abbrev Label (_Val : Type) := Cfg.TrLabel.{0} Role Empty

/-- Transcript specification for literal two-party dialogues mediated by `.client`. -/
@[expose] public def spec {Val : Type} (sender : Val → Role) : Transcript.Spec Role Val where
  roles v := (sender v, (sender v).other)
  distinct v := by cases sender v <;> decide
  hub := .client
  viaHub v := by cases h : sender v <;> simp [Role.other]

variable {Val : Type}

/-- Each value has a fixed sender. -/
@[expose] public def exchange (sender : Val → Role) (messages : List Val) : Global Val :=
  (spec sender).exchange messages

/-- Project one endpoint in the fragment of literal two-party exchanges. -/
public abbrev project (role : Role) : Global Val → Option (Endpoint Val) :=
  StraightLine.project role

/-- The local program for this role. -/
@[expose] public def endpoint (sender : Val → Role) (messages : List Val) (role : Role) : Endpoint Val :=
  (spec sender).endpoint messages role

/-- Local sends and receives are obtained by projecting the same choreography. -/
public theorem endpoint_projection (sender : Val → Role) (messages : List Val) (role : Role) :
    project role (exchange sender messages) = some (endpoint sender messages role) :=
  (spec sender).endpoint_projection messages role

/-- Synchronous CSLib semantics on the projected processes. -/
@[expose] public def network (Val : Type) : LTS (Configuration Val) (Label Val) :=
  Cfg.lts

/-- The communication corresponding to a single delivered message. -/
@[expose] public def label (sender : Val → Role) (v : Val) : Label Val :=
  .com (sender v) (sender v).other v

variable {sender : Val → Role} {messages : List Val} {store : Store Val}
  {final : Configuration Val} {events : List (Label Val)}

/-- Every supplied list can be exchanged from any initial local stores. -/
public theorem trace (sender : Val → Role) (messages : List Val) (store : Store Val) :
    ∃ final, (network Val).MTr ⟨endpoint sender messages, store⟩
      (messages.map (label sender)) final ∧ ∀ role, final.net role = .nil :=
  let ⟨final, run, _, done⟩ := (spec sender).trace messages store
  ⟨final, run, done⟩

/-- Every finite run consumes a prefix and leaves exactly the projected
suffix, even if execution stops between a request and its reply. -/
public theorem residual (run : (network Val).MTr ⟨endpoint sender messages, store⟩ events final) :
    ∃ prior rest, messages = prior ++ rest ∧ events = prior.map (label sender) ∧
      final.net = endpoint sender rest :=
  (spec sender).residual run

/-- No completed network can omit, reorder or invent a communication. -/
public theorem completed_trace
    (run : (network Val).MTr ⟨endpoint sender messages, store⟩ events final)
    (done : ∀ role, final.net role = .nil) : events = messages.map (label sender) :=
  (spec sender).completed_trace run done

end Hydra.Protocol.Dialogue
