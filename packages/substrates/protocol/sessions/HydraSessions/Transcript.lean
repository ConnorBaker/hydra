module

public import HydraSessions.StraightLine

/-! Literal message transcripts over a uniform cell signature, instantiated
from `Hydra.Sessions.StraightLine`. -/

namespace Hydra.Sessions.Transcript

open Cslib Cslib.StatefulProcesses Hydra.Protocol.EndpointSteps

/-- Local signature for each participant in a literal transcript. -/
public abbrev localSig (Val : Type) : Mech.LocalSig :=
  uniformLocalSig Unit Val

/-- Network signature for a literal transcript. -/
public abbrev sig (Role Val : Type) : Mech.Sig Role :=
  uniformSig Role Unit Val

/-- The single local state variable of each participant. -/
public abbrev cell {Val : Type} : (localSig Val).Var Val :=
  uniformVar ()

/-- Convert one literal transcript message into a straight-line step. -/
@[expose] public def toStep {Role Val : Type} (roles : Val → Role × Role)
    (distinct : ∀ m, (roles m).1 ≠ (roles m).2) (m : Val) :
    StraightLine.Step Role (sig Role Val) Empty :=
  .com (roles m).1 (.val m) (roles m).2 cell (distinct m)

/-- Convert a list of literal transcript messages into straight-line steps. -/
@[expose] public def steps {Role Val : Type} (roles : Val → Role × Role)
    (distinct : ∀ m, (roles m).1 ≠ (roles m).2) (messages : List Val) :
    List (StraightLine.Step Role (sig Role Val) Empty) :=
  messages.map (toStep roles distinct)

/-- The literal choreography selected by a transcript. -/
@[expose] public def exchange {Role Val : Type} (roles : Val → Role × Role)
    (distinct : ∀ m, (roles m).1 ≠ (roles m).2) (messages : List Val) :
    Languages.Mech.Choreography Role (sig Role Val) Empty Empty :=
  StraightLine.toChoreo (steps roles distinct messages)

/-- The projected local program for `role` in a literal transcript. -/
@[expose] public def endpoint {Role Val : Type} [DecidableEq Role]
    (roles : Val → Role × Role) (distinct : ∀ m, (roles m).1 ≠ (roles m).2)
    (messages : List Val) (role : Role) :
    Process Role (localSig Val) Empty Empty :=
  StraightLine.endpoint (steps roles distinct messages) role

/-- The concrete communication label for one literal transcript message. -/
@[expose] public def label {Role Val : Type} (roles : Val → Role × Role) (m : Val) :
    Cfg.TrLabel.{0} Role Empty :=
  .com (roles m).1 (roles m).2 m

/-- Each local program is obtained by projecting the same transcript choreography. -/
public theorem endpoint_projection {Role Val : Type} [DecidableEq Role]
    (roles : Val → Role × Role) (distinct : ∀ m, (roles m).1 ≠ (roles m).2)
    (messages : List Val) (role : Role) :
    StraightLine.project role (exchange roles distinct messages) =
      some (endpoint roles distinct messages role) :=
  StraightLine.project_toChoreo (steps roles distinct messages) role

private theorem globalTrace_build {Role Val : Type} [DecidableEq Role]
    (roles : Val → Role × Role) (distinct : ∀ m, (roles m).1 ≠ (roles m).2)
    (messages : List Val) (store : (sig Role Val).Store) :
    StraightLine.GlobalTrace (steps roles distinct messages) store
      (messages.map (label roles))
      (messages.foldl (fun s m => s[⟨(roles m).2, cell⟩ := m]) store) := by
  induction messages generalizing store with
  | nil => exact .nil store
  | cons m tail ih =>
    exact .cons (.com (distinct m) (.val m) rfl rfl) (ih _)

/-- Single communication step from the head of a literal transcript. -/
public theorem step_head {Role Val : Type} [DecidableEq Role]
    (roles : Val → Role × Role) (distinct : ∀ m, (roles m).1 ≠ (roles m).2)
    {m : Val} {tail : List Val} {store : (sig Role Val).Store} :
    (Cfg.lts : LTS (Cfg Role (sig Role Val) Empty Empty) (Cfg.TrLabel.{0} Role Empty)).Tr
      ⟨endpoint roles distinct (m :: tail), store⟩ (label roles m)
      ⟨endpoint roles distinct tail, store[⟨(roles m).2, cell⟩ := m]⟩ :=
  StraightLine.head_step (.com (distinct m) (.val m) rfl rfl)

/-- Every supplied transcript can be exchanged from any initial local stores. -/
public theorem trace {Role Val : Type} [DecidableEq Role]
    (roles : Val → Role × Role) (distinct : ∀ m, (roles m).1 ≠ (roles m).2)
    (messages : List Val) (store : (sig Role Val).Store) :
    ∃ final : Cfg Role (sig Role Val) Empty Empty,
      (Cfg.lts : LTS (Cfg Role (sig Role Val) Empty Empty) (Cfg.TrLabel.{0} Role Empty)).MTr
        ⟨endpoint roles distinct messages, store⟩
        (messages.map (label roles)) final ∧
      final.store = messages.foldl (fun s m => s[⟨(roles m).2, cell⟩ := m]) store ∧
      ∀ role, final.net role = .nil :=
  ⟨_, StraightLine.trace_sound (globalTrace_build roles distinct messages store), rfl, fun _ => rfl⟩

private theorem globalTrace_labels {Role Val : Type} [DecidableEq Role]
    {roles : Val → Role × Role} {distinct : ∀ m, (roles m).1 ≠ (roles m).2}
    {messages : List Val} {store finalStore : (sig Role Val).Store}
    {events : List (Cfg.TrLabel.{0} Role Empty)}
    (gt : StraightLine.GlobalTrace (steps roles distinct messages) store events finalStore) :
    events = messages.map (label roles) := by
  induction messages generalizing store events with
  | nil => cases gt; rfl
  | cons m tail ih =>
    cases gt with
    | cons enabled rest =>
      cases enabled with
      | com _ eval hl hstore =>
        cases hl
        cases eval
        simp [label, ih rest]

private theorem steps_append_iff {Role Val : Type}
    (roles : Val → Role × Role) (distinct : ∀ m, (roles m).1 ≠ (roles m).2)
    {messages : List Val}
    {stepPrior stepRest : List (StraightLine.Step Role (sig Role Val) Empty)}
    (h : steps roles distinct messages = stepPrior ++ stepRest) :
    ∃ prior rest, messages = prior ++ rest ∧
      stepPrior = steps roles distinct prior ∧ stepRest = steps roles distinct rest := by
  induction messages generalizing stepPrior stepRest with
  | nil =>
    cases stepPrior <;> cases stepRest <;> simp [steps] at h
    exact ⟨[], [], rfl, rfl, rfl⟩
  | cons m tail ih =>
    cases stepPrior with
    | nil =>
      simp only [List.nil_append] at h
      exact ⟨[], m :: tail, rfl, rfl, h.symm⟩
    | cons s sp =>
      simp only [steps, List.map_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, htail⟩ := h
      obtain ⟨prior, rest, eq, hp, hr⟩ := ih htail
      exact ⟨m :: prior, rest, by simp [eq], by simp [steps, hp], hr⟩

/-- Under hub mediation, every finite run consumes a prefix of the transcript
and leaves the projected suffix. -/
public theorem residual {Role Val : Type} [DecidableEq Role]
    (roles : Val → Role × Role) (distinct : ∀ m, (roles m).1 ≠ (roles m).2)
    (hub : Role) (viaHub : ∀ m, (roles m).1 = hub ∨ (roles m).2 = hub)
    {messages : List Val} {store : (sig Role Val).Store}
    {events : List (Cfg.TrLabel.{0} Role Empty)}
    {final : Cfg Role (sig Role Val) Empty Empty}
    (run : (Cfg.lts : LTS (Cfg Role (sig Role Val) Empty Empty) (Cfg.TrLabel.{0} Role Empty)).MTr
      ⟨endpoint roles distinct messages, store⟩ events final) :
    ∃ prior rest, messages = prior ++ rest ∧ events = prior.map (label roles) ∧
      final.net = endpoint roles distinct rest := by
  have touches : ∀ s ∈ steps roles distinct messages, s.Touches hub := by
    intro s hs
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hs
    exact (viaHub m).imp Eq.symm Eq.symm
  obtain ⟨stepPrior, stepRest, eq, gt, finalNet⟩ := StraightLine.trace_residual touches run
  obtain ⟨prior, rest, msgEq, hp, hr⟩ := steps_append_iff roles distinct eq
  rw [hp] at gt
  rw [hr] at finalNet
  exact ⟨prior, rest, msgEq, globalTrace_labels gt, finalNet⟩

/-- Under hub mediation, a terminating run cannot omit, reorder, or invent a communication. -/
public theorem completed_trace {Role Val : Type} [DecidableEq Role]
    (roles : Val → Role × Role) (distinct : ∀ m, (roles m).1 ≠ (roles m).2)
    (hub : Role) (viaHub : ∀ m, (roles m).1 = hub ∨ (roles m).2 = hub)
    {messages : List Val} {store : (sig Role Val).Store}
    {events : List (Cfg.TrLabel.{0} Role Empty)}
    {final : Cfg Role (sig Role Val) Empty Empty}
    (run : (Cfg.lts : LTS (Cfg Role (sig Role Val) Empty Empty) (Cfg.TrLabel.{0} Role Empty)).MTr
      ⟨endpoint roles distinct messages, store⟩ events final)
    (done : ∀ role, final.net role = .nil) :
    events = messages.map (label roles) := by
  have touches : ∀ s ∈ steps roles distinct messages, s.Touches hub := by
    intro s hs
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hs
    exact (viaHub m).imp Eq.symm Eq.symm
  exact globalTrace_labels (StraightLine.trace_complete touches run done)

/-- Specification of a hub-mediated literal message transcript: each message has
distinct sender and receiver roles, at least one of which is the mediating hub. -/
public structure Spec (Role Val : Type) [DecidableEq Role] where
  /-- Sender and receiver pair for each message. -/
  roles : Val → Role × Role
  /-- Every message connects two distinct roles. -/
  distinct : ∀ m, (roles m).1 ≠ (roles m).2
  /-- Mediating hub role participating in every message. -/
  hub : Role
  /-- Every message has the hub as either its sender or its receiver. -/
  viaHub : ∀ m, (roles m).1 = hub ∨ (roles m).2 = hub

namespace Spec

variable {Role Val : Type} [DecidableEq Role]

/-- The literal choreography selected by a transcript. -/
@[expose] public def exchange (spec : Spec Role Val) (messages : List Val) :
    Languages.Mech.Choreography Role (sig Role Val) Empty Empty :=
  Transcript.exchange spec.roles spec.distinct messages

/-- The projected local program for `role` in a literal transcript. -/
@[expose] public def endpoint (spec : Spec Role Val) (messages : List Val) (role : Role) :
    Process Role (localSig Val) Empty Empty :=
  Transcript.endpoint spec.roles spec.distinct messages role

/-- The concrete communication label for one literal transcript message. -/
@[expose] public def label (spec : Spec Role Val) (m : Val) :
    Cfg.TrLabel.{0} Role Empty :=
  Transcript.label spec.roles m

/-- Each local program is obtained by projecting the same transcript choreography. -/
public theorem endpoint_projection (spec : Spec Role Val) (messages : List Val) (role : Role) :
    StraightLine.project role (spec.exchange messages) =
      some (spec.endpoint messages role) :=
  Transcript.endpoint_projection spec.roles spec.distinct messages role

/-- Every supplied transcript can be exchanged from any initial local stores. -/
public theorem trace (spec : Spec Role Val) (messages : List Val) (store : (sig Role Val).Store) :
    ∃ final : Cfg Role (sig Role Val) Empty Empty,
      (Cfg.lts : LTS (Cfg Role (sig Role Val) Empty Empty) (Cfg.TrLabel.{0} Role Empty)).MTr
        ⟨spec.endpoint messages, store⟩
        (messages.map spec.label) final ∧
      final.store = messages.foldl (fun s m => s[⟨(spec.roles m).2, cell⟩ := m]) store ∧
      ∀ role, final.net role = .nil :=
  Transcript.trace spec.roles spec.distinct messages store

/-- Under hub mediation, every finite run consumes a prefix of the transcript
and leaves the projected suffix. -/
public theorem residual (spec : Spec Role Val)
    {messages : List Val} {store : (sig Role Val).Store}
    {events : List (Cfg.TrLabel.{0} Role Empty)}
    {final : Cfg Role (sig Role Val) Empty Empty}
    (run : (Cfg.lts : LTS (Cfg Role (sig Role Val) Empty Empty) (Cfg.TrLabel.{0} Role Empty)).MTr
      ⟨spec.endpoint messages, store⟩ events final) :
    ∃ prior rest, messages = prior ++ rest ∧ events = prior.map spec.label ∧
      final.net = spec.endpoint rest :=
  Transcript.residual spec.roles spec.distinct spec.hub spec.viaHub run

/-- Under hub mediation, a terminating run cannot omit, reorder, or invent a communication. -/
public theorem completed_trace (spec : Spec Role Val)
    {messages : List Val} {store : (sig Role Val).Store}
    {events : List (Cfg.TrLabel.{0} Role Empty)}
    {final : Cfg Role (sig Role Val) Empty Empty}
    (run : (Cfg.lts : LTS (Cfg Role (sig Role Val) Empty Empty) (Cfg.TrLabel.{0} Role Empty)).MTr
      ⟨spec.endpoint messages, store⟩ events final)
    (done : ∀ role, final.net role = .nil) :
    events = messages.map spec.label :=
  Transcript.completed_trace spec.roles spec.distinct spec.hub spec.viaHub run done

end Spec

end Hydra.Sessions.Transcript
