module

public import Cslib.Languages.Mech.Choreography.Basic
public import Cslib.Languages.StatefulProcesses.Network
public import HydraSessions.EndpointSteps
public import HydraSessions.Transcript

/-! Literal two-party communications. Projection determines all synchronous
prefixes for two projections of the same message list. Receivers do not
compare values. Application rules determine which lists are legal. -/

open Hydra.Sessions

namespace Hydra.Protocol.Dialogue

open Cslib Cslib.StatefulProcesses EndpointSteps

/-- The two participants of a dialogue. -/
public inductive Role where
  | client
  | service
  deriving DecidableEq

/-- The other participant receives the value. -/
@[expose] public def Role.other : Role → Role
  | .client => .service
  | .service => .client

/-- Local signature for each participant in a dialogue. -/
public abbrev localSig (Val : Type) : Mech.LocalSig :=
  Transcript.localSig Val

/-- Network signature for a dialogue. -/
public abbrev sig (Val : Type) : Mech.Sig Role :=
  Transcript.sig Role Val

/-- The single local state variable of each participant. -/
public abbrev cell {Val : Type} : (localSig Val).Var Val :=
  Transcript.cell

public abbrev Store (Val : Type) := (sig Val).Store
public abbrev Global (Val : Type) := Languages.Mech.Choreography Role (sig Val) Empty Empty
public abbrev Endpoint (Val : Type) := Process Role (localSig Val) Empty Empty
public abbrev Configuration (Val : Type) := Cfg Role (sig Val) Empty Empty
public abbrev Label (_Val : Type) := Cfg.TrLabel.{0} Role Empty

variable {Val : Type}

public theorem roles_distinct (sender : Val → Role) (v : Val) :
    (sender v, (sender v).other).1 ≠ (sender v, (sender v).other).2 := by
  cases sender v <;> decide

private theorem via_client (sender : Val → Role) (v : Val) :
    (sender v, (sender v).other).1 = .client ∨ (sender v, (sender v).other).2 = .client := by
  cases h : sender v <;> simp [Role.other]

/-- Each value has a fixed sender. -/
@[expose] public def exchange (sender : Val → Role) (messages : List Val) : Global Val :=
  Transcript.exchange (fun v => (sender v, (sender v).other)) (roles_distinct sender) messages

/-- Project one endpoint in the fragment of literal two-party exchanges. -/
@[expose] public def project (role : Role) : Global Val → Option (Endpoint Val) :=
  StraightLine.project role

/-- The local program for this role. -/
@[expose] public def endpoint (sender : Val → Role) (messages : List Val) (role : Role) : Endpoint Val :=
  Transcript.endpoint (fun v => (sender v, (sender v).other)) (roles_distinct sender) messages role

/-- Local sends and receives are obtained by projecting the same choreography. -/
public theorem endpoint_projection (sender : Val → Role) (messages : List Val) (role : Role) :
    project role (exchange sender messages) = some (endpoint sender messages role) :=
  Transcript.endpoint_projection (fun v => (sender v, (sender v).other)) (roles_distinct sender) messages role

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
  let ⟨final, run, _, done⟩ :=
    Transcript.trace (fun v => (sender v, (sender v).other)) (roles_distinct sender) messages store
  ⟨final, run, done⟩

/-- Every finite run consumes a prefix and leaves exactly the projected
suffix, even if execution stops between a request and its reply. -/
public theorem residual (run : (network Val).MTr ⟨endpoint sender messages, store⟩ events final) :
    ∃ prior rest, messages = prior ++ rest ∧ events = prior.map (label sender) ∧
      final.net = endpoint sender rest :=
  Transcript.residual (fun v => (sender v, (sender v).other)) (roles_distinct sender)
    .client (via_client sender) run

/-- No completed network can omit, reorder or invent a communication. -/
public theorem completed_trace
    (run : (network Val).MTr ⟨endpoint sender messages, store⟩ events final)
    (done : ∀ role, final.net role = .nil) : events = messages.map (label sender) :=
  Transcript.completed_trace (fun v => (sender v, (sender v).other)) (roles_distinct sender)
    .client (via_client sender) run done

end Hydra.Protocol.Dialogue
