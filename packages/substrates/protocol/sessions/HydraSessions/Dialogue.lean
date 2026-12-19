module

public import Cslib.Languages.Mech.Choreography.Basic
public import Cslib.Languages.StatefulProcesses.Network
public import HydraSessions.EndpointSteps

/-! Literal two-party communications. Projection determines all synchronous
prefixes for two projections of the same message list. Receivers do not
compare values. Application rules determine which lists are legal. -/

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
  uniformLocalSig Unit Val

/-- Network signature for a dialogue. -/
public abbrev sig (Val : Type) : Mech.Sig Role :=
  uniformSig Role Unit Val

/-- The single local state variable of each participant. -/
public abbrev cell {Val : Type} : (localSig Val).Var Val :=
  uniformVar ()

public abbrev Store (Val : Type) := (sig Val).Store
public abbrev Global (Val : Type) := Languages.Mech.Choreography Role (sig Val) Empty Empty
public abbrev Endpoint (Val : Type) := Process Role (localSig Val) Empty Empty
public abbrev Configuration (Val : Type) := Cfg Role (sig Val) Empty Empty
public abbrev Label (_Val : Type) := Cfg.TrLabel.{0} Role Empty

variable {Val : Type}

/-- Each value has a fixed sender. -/
@[expose] public def exchange (sender : Val → Role) (messages : List Val) : Global Val :=
  messages.foldr (fun v next => .pre (.com (sender v) (.val v) (sender v).other cell) next) .nil

/-- Project one endpoint in the fragment of literal two-party exchanges. -/
@[expose] public def project (role : Role) : Global Val → Option (Endpoint Val)
  | .nil => some .nil
  | .pre (.com s (.val v) r ⟨_, rfl⟩) rest =>
    if s = r then none else
      (project role rest).map fun next =>
        if role = s then .pre (.sendValue r (.val v)) next else .pre (.recvValue s cell) next
  | _ => none

/-- The local program for this role. -/
@[expose] public def endpoint (sender : Val → Role) (messages : List Val) (role : Role) : Endpoint Val :=
  messages.foldr (fun v next => if role = sender v then
    .pre (.sendValue (sender v).other (.val v)) next else .pre (.recvValue (sender v) cell) next) .nil

/-- Local sends and receives are obtained by projecting the same choreography. -/
public theorem endpoint_projection (sender : Val → Role) (messages : List Val) (role : Role) :
    project role (exchange sender messages) = some (endpoint sender messages role) := by
  induction messages with
  | nil => rfl
  | cons v rest ih =>
    change project role (.pre (.com (sender v) (.val v) (sender v).other cell)
      (exchange sender rest)) = _
    cases h : sender v <;> simp [project, ih, endpoint, h, Role.other]

/-- Synchronous CSLib semantics on the projected processes. -/
@[expose] public def network (Val : Type) : LTS (Configuration Val) (Label Val) :=
  Cfg.lts

/-- The communication corresponding to a single delivered message. -/
@[expose] public def label (sender : Val → Role) (v : Val) : Label Val :=
  .com (sender v) (sender v).other v

variable {sender : Val → Role} {messages : List Val} {store : Store Val} {v : Val}
  {final : Configuration Val} {l : Label Val} {events : List (Label Val)}

private def update (sender : Val → Role) (store : Store Val) (v : Val) : Store Val :=
  store[⟨(sender v).other, cell⟩ := v]

private theorem head :
    (network Val).Tr ⟨endpoint sender (v :: messages), store⟩ (label sender v)
      ⟨endpoint sender messages, update sender store v⟩ := by
  refine .com (Network.Tr.com (prP := endpoint sender messages (sender v))
    (prQ := endpoint sender messages (sender v).other) ?_ ?_ ?_) (.val v) rfl
  · simp only [endpoint, List.foldr_cons, ite_true]; exact .pre
  · have ne : (sender v).other ≠ sender v := by cases sender v <;> decide
    simp only [endpoint, List.foldr_cons, ite_eq_right ne]; exact .pre
  · funext role
    cases h : sender v <;> cases role <;> rfl

/-- Every supplied list can be exchanged from any initial local stores. -/
public theorem trace (sender : Val → Role) (messages : List Val) (store : Store Val) :
    ∃ final, (network Val).MTr ⟨endpoint sender messages, store⟩
      (messages.map (label sender)) final ∧ ∀ role, final.net role = .nil := by
  induction messages generalizing store with
  | nil => exact ⟨_, .refl, fun _ => rfl⟩
  | cons v rest ih =>
    obtain ⟨last, run, done⟩ := ih (update sender store v)
    exact ⟨last, .stepL head run, done⟩

private theorem only (step : (network Val).Tr ⟨endpoint sender (v :: messages), store⟩ l final) :
    l = label sender v ∧ final = ⟨endpoint sender messages, update sender store v⟩ := by
  change Cfg.Tr _ _ _ at step
  cases l with
  | «local» =>
    refine (no_local ?_ step).elim
    intro r _ _ act
    simp only [endpoint, List.foldr_cons] at act
    split at act <;> cases act <;> rfl
  | sel _ _ x => cases x
  | com r _ _ =>
    cases step with
    | com net ev write =>
      cases net with
      | com send recv hn =>
        simp only [endpoint, List.foldr_cons] at send recv
        unfold label update
        cases h : sender v <;> cases r <;>
          simp [h, Role.other] at send recv <;> cases send <;> cases recv <;> cases ev <;>
          exact ⟨rfl, cfg_eq (hn.trans (by funext role; cases role <;> rfl)) write⟩

/-- Every finite run consumes a prefix and leaves exactly the projected
suffix, even if execution stops between a request and its reply. -/
public theorem residual (run : (network Val).MTr ⟨endpoint sender messages, store⟩ events final) :
    ∃ prior rest, messages = prior ++ rest ∧ events = prior.map (label sender) ∧
      final.net = endpoint sender rest := by
  induction messages generalizing store events with
  | nil =>
    cases run with
    | refl => exact ⟨[], [], rfl, rfl, rfl⟩
    | stepL first _ => exact (no_step (fun _ => rfl) first).elim
  | cons v rest ih =>
    cases run with
    | refl => exact ⟨[], _, rfl, rfl, rfl⟩
    | stepL first more =>
      obtain ⟨rfl, rfl⟩ := only first
      obtain ⟨used, remaining, eq, traceEq, programs⟩ := ih more
      exact ⟨v :: used, remaining, by simp [eq], by simp [traceEq], programs⟩

/-- No completed network can omit, reorder or invent a communication. -/
public theorem completed_trace
    (run : (network Val).MTr ⟨endpoint sender messages, store⟩ events final)
    (done : ∀ role, final.net role = .nil) : events = messages.map (label sender) := by
  obtain ⟨used, rest, eq, labels, programs⟩ := residual run
  cases rest with
  | nil => simpa [eq] using labels
  | cons v tail =>
    have stop := done (sender v)
    simp [programs, endpoint] at stop

end Hydra.Protocol.Dialogue
