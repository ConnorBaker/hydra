module

public import HydraSessions.StraightLine

/-! Literal messages over a uniform cell signature. Delivery in list order needs
only distinct peers. With a shared hub, every run respects that order. -/

namespace Hydra.Sessions.Transcript

open Cslib Cslib.StatefulProcesses Hydra.Protocol.EndpointSteps

/-- One message cell per participant. -/
public abbrev sig (Role Val : Type) : Mech.Sig Role := uniformSig Role Unit Val

/-- The recipient's cell. -/
public abbrev cell {Val : Type} : (uniformLocalSig Unit Val).Var Val := uniformVar ()

/-- Each literal value determines its two peers. -/
public structure Routing (Role Val : Type) where
  /-- Sender and receiver, in that order. -/
  roles : Val → Role × Role
  /-- A communication is never local. -/
  distinct : ∀ m, (roles m).1 ≠ (roles m).2

/-- A common participant orders all communications in a transcript. -/
public structure Spec (Role Val : Type) extends Routing Role Val where
  /-- Mediating participant. -/
  hub : Role
  /-- No pair can communicate independently of the hub. -/
  viaHub : ∀ m, (roles m).1 = hub ∨ (roles m).2 = hub

variable {Role Val : Type}

namespace Routing

variable (r : Routing Role Val)

/-- One literal send overwrites the receiving cell. -/
@[expose] public def toStep (m : Val) : StraightLine.Step Role (sig Role Val) Empty :=
  let peers := r.roles m
  .com peers.1 (.val m) peers.2 cell (r.distinct m)

/-- The concrete communication observed for one literal message. -/
@[expose] public def label (m : Val) : Cfg.TrLabel.{0} Role Empty :=
  let peers := r.roles m
  .com peers.1 peers.2 m

/-- Build the global syntax without an intermediate list of steps. -/
@[expose] public def exchange (messages : List Val) :
    Languages.Mech.Choreography Role (sig Role Val) Empty Empty :=
  messages.foldr (fun m rest => .pre (r.toStep m).toPrefix rest) .nil

/-- Folding directly gives the same syntax as compiling every literal to a step first. -/
public theorem exchange_eq (messages : List Val) :
    r.exchange messages = StraightLine.toChoreo (messages.map r.toStep) := by
  rw [StraightLine.toChoreo, List.foldr_map]
  rfl

variable [DecidableEq Role]

/-- Project directly from the same messages, skipping unrelated roles. -/
@[expose] public def endpoint (messages : List Val) (role : Role) :
    Process Role (sig Role Val role) Empty Empty :=
  messages.foldr (fun m rest => (r.toStep m).project role rest) .nil

/-- Direct projection gives exactly the programs of the corresponding step list. -/
public theorem endpoint_eq (messages : List Val) :
    r.endpoint messages = StraightLine.endpoint (messages.map r.toStep) := by
  funext role
  exact List.foldr_map.symm

/-- Every participant projects from one choreography. -/
public theorem endpoint_projection (messages : List Val) (role : Role) :
    StraightLine.project role (r.exchange messages) = some (r.endpoint messages role) := by
  rw [r.exchange_eq, r.endpoint_eq, StraightLine.project_toChoreo]

/-- All messages are delivered, each receiver keeps its last write, and all roles stop. -/
@[expose] public def Delivered (messages : List Val) (store : (sig Role Val).Store) : Prop :=
  ∃ final, Cfg.lts.MTr ⟨r.endpoint messages, store⟩ (messages.map r.label) final ∧
    final.store = messages.foldl (fun s m => s[⟨(r.roles m).2, cell⟩ := m]) store ∧
    ∀ role, final.net role = .nil

/-- Delivery is possible from any stores, even without mediation or application checks. -/
public theorem trace (messages : List Val) (store : (sig Role Val).Store) :
    r.Delivered messages store := by
  unfold Delivered
  rw [r.endpoint_eq]
  refine ⟨⟨StraightLine.endpoint [], _⟩, StraightLine.trace_sound ?_, rfl, fun _ => rfl⟩
  induction messages generalizing store with
  | nil => exact .nil store
  | cons m tail ih => exact .cons (.com (r.distinct m) (.val m) rfl rfl) (ih _)

/-- The given global exchange projects to these programs and they can deliver
this entire script. This says nothing about the admissibility of the script. -/
@[expose] public def Projects (messages : List Val)
    (choreo : Languages.Mech.Choreography Role (sig Role Val) Empty Empty) : Prop :=
  (∀ role, StraightLine.project role choreo = some (r.endpoint messages role)) ∧
  ∀ store, r.Delivered messages store

/-- Projection and delivery for the same concrete choreography. -/
public theorem projects (messages : List Val) : r.Projects messages (r.exchange messages) :=
  ⟨r.endpoint_projection messages, r.trace messages⟩

private theorem globalTrace_labels {messages : List Val} {store finalStore : (sig Role Val).Store}
    {events : List (Cfg.TrLabel.{0} Role Empty)}
    (gt : StraightLine.GlobalTrace (messages.map r.toStep) store events finalStore) :
    events = messages.map r.label := by
  induction messages generalizing store events with
  | nil => cases gt; rfl
  | cons m tail ih =>
    cases gt with
    | cons enabled rest =>
      cases enabled with
      | com _ eval hl _ =>
        cases hl
        cases eval
        exact congrArg (_ :: ·) (ih rest)

end Routing

namespace Spec

variable (spec : Spec Role Val) {messages : List Val}

private theorem touches (s) (hs : s ∈ messages.map spec.toStep) : s.Touches spec.hub := by
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp hs
  exact (spec.viaHub m).imp Eq.symm Eq.symm

variable [DecidableEq Role] {store : (sig Role Val).Store}
  {events : List (Cfg.TrLabel.{0} Role Empty)} {final : Cfg Role (sig Role Val) Empty Empty}

/-- A finite run consumes a prefix and leaves the projected suffix. -/
public theorem residual (run : Cfg.lts.MTr ⟨spec.endpoint messages, store⟩ events final) :
    ∃ prior rest, messages = prior ++ rest ∧ events = prior.map spec.label ∧
      final.net = spec.endpoint rest := by
  rw [spec.endpoint_eq] at run
  obtain ⟨_, _, eq, gt, net⟩ := StraightLine.trace_residual (spec.touches (messages := messages)) run
  obtain ⟨prior, rest, split, rfl, rfl⟩ := List.map_eq_append_iff.mp eq
  exact ⟨prior, rest, split, spec.globalTrace_labels gt, net.trans (spec.endpoint_eq rest).symm⟩

/-- Joint termination cannot omit, reorder or invent a communication. -/
public theorem completed_trace (run : Cfg.lts.MTr ⟨spec.endpoint messages, store⟩ events final)
    (done : ∀ role, final.net role = .nil) : events = messages.map spec.label := by
  rw [spec.endpoint_eq] at run
  exact spec.globalTrace_labels (StraightLine.trace_complete spec.touches run done)

end Spec

end Hydra.Sessions.Transcript
