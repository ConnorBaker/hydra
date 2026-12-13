module

public import Cslib.Foundations.Semantics.LTS.TraceEq
public import Hydra.Denotation.CompletionFailover
public import Mathlib.Data.Set.Image
import all Hydra.Denotation.Completion

/-! Finite observations of a client using a replaceable backend.

Both sides may take private steps. An interface action uses one common label,
including any request and response values that the interface exposes. Other
visible actions belong to the client. The result concerns finite traces and
leaves progress and the simulation of concrete transports as separate claims. -/

namespace Hydra.BackendSubstitution

open Cslib

/-- The absent label denotes a private step. -/
@[expose, instance_reducible, scoped instance] public def optionHasTau {Label : Type*} : HasTau (Option Label) where
  τ := none

variable {Client Backend Interface Local : Type*}

/-- Shared interface actions synchronize on their exact payload. A client-local
action advances the client, and a private step can advance either side. -/
public def connect (client : LTS Client (Option (Interface ⊕ Local)))
    (backend : LTS Backend (Option Interface)) : LTS (Client × Backend) (Option (Interface ⊕ Local)) where
  Tr start event finish :=
    match event with
    | none =>
        (client.Tr start.1 none finish.1 ∧ start.2 = finish.2) ∨
        (start.1 = finish.1 ∧ backend.Tr start.2 none finish.2)
    | some (.inl action) => client.Tr start.1 event finish.1 ∧ backend.Tr start.2 (some action) finish.2
    | some (.inr _) => client.Tr start.1 event finish.1 ∧ start.2 = finish.2

/-- A finite run observed after omitting private actions, with its derivative
retained for composition. An empty visible trace may contain private steps. -/
public def Observes {State Label : Type*} (lts : LTS State (Option Label))
    (start : State) (events : List Label) (finish : State) : Prop :=
  lts.SMTr start (events.map some) finish

/-- Saturated observation agrees with erasing the internal labels of a concrete
finite run. Event multiplicity, order, and both endpoint states are preserved. -/
public theorem observes_iff_erases {State Label : Type*} (lts : LTS State (Option Label))
    (start : State) (events : List Label) (finish : State) :
    Observes lts start events finish ↔
      ∃ actions, actions.filterMap id = events ∧ lts.MTr start actions finish := by
  classical
  have visible : ∀ label ∈ events.map some, label ≠ HasTau.τ := by
    intro label included
    obtain ⟨action, _, rfl⟩ := List.mem_map.mp included
    exact Option.some_ne_none action
  have dropInternal (actions : List (Option Label)) :
      actions.filter (fun label => decide (label ≠ HasTau.τ)) =
        (actions.filterMap id).map some := by
    change actions.filter (fun label => decide (label ≠ (none : Option Label))) = _
    rw [List.map_filterMap, ← List.filterMap_eq_filter]
    apply congrArg (fun f => actions.filterMap f)
    funext label
    cases label <;> simp [Option.guard]
  unfold Observes
  rw [LTS.sMTr_iff_exists_mTr_filter visible]
  simp only [dropInternal, (List.map_injective_iff.mpr (Option.some_injective Label)).eq_iff]

/-- All finite visible histories from a given state. -/
public def observations {State Label : Type*} (lts : LTS State (Option Label))
    (start : State) : Set (List Label) :=
  {events | ∃ finish, Observes lts start events finish}

private theorem quiet_iff (client : LTS Client (Option (Interface ⊕ Local)))
    (backend : LTS Backend (Option Interface)) (s t : Client × Backend) :
    (connect client backend).τSTr s t ↔ client.τSTr s.1 t.1 ∧ backend.τSTr s.2 t.2 := by
  constructor
  · intro steps
    induction steps with
    | refl => exact ⟨.refl, .refl⟩
    | tail _ h ih =>
      change (client.Tr _ none _ ∧ _ = _) ∨ (_ = _ ∧ backend.Tr _ none _) at h
      rcases h with ⟨h, eq⟩ | ⟨eq, h⟩
      · exact ⟨ih.1.tail h, eq ▸ ih.2⟩
      · exact ⟨eq ▸ ih.1, ih.2.tail h⟩
  · rintro ⟨csteps, bsteps⟩
    have clientFirst {c d : Client} (steps : client.τSTr c d) (b : Backend) :
        (connect client backend).τSTr (c, b) (d, b) := by
      induction steps with
      | refl => exact .refl
      | tail _ h ih => exact ih.tail (.inl ⟨h, rfl⟩)
    have backendSecond {b d : Backend} (steps : backend.τSTr b d) (c : Client) :
        (connect client backend).τSTr (c, b) (c, d) := by
      induction steps with
      | refl => exact .refl
      | tail _ h ih => exact ih.tail (.inr ⟨rfl, h⟩)
    exact (clientFirst csteps s.2).trans (backendSecond bsteps t.1)

private theorem visible_step_iff {State Label : Type*} (lts : LTS State (Option Label))
    (s t : State) (label : Label) :
    lts.STr s (some label) t ↔
      ∃ first last, lts.τSTr s first ∧ lts.Tr first (some label) last ∧ lts.τSTr last t := by
  constructor
  · intro step
    cases step with
    | tr before step after => exact ⟨_, _, before, step, after⟩
  · rintro ⟨_, _, before, step, after⟩
    exact .tr before step after

private theorem interface_step_iff (client : LTS Client (Option (Interface ⊕ Local)))
    (backend : LTS Backend (Option Interface)) (s t : Client × Backend) (label : Interface) :
    (connect client backend).STr s (some (.inl label)) t ↔
      client.STr s.1 (some (.inl label)) t.1 ∧ backend.STr s.2 (some label) t.2 := by
  simp only [visible_step_iff]
  constructor
  · rintro ⟨before, after, quietBefore, step, quietAfter⟩
    obtain ⟨cb, bb⟩ := (quiet_iff client backend _ _).mp quietBefore
    obtain ⟨ca, ba⟩ := (quiet_iff client backend _ _).mp quietAfter
    exact ⟨⟨_, _, cb, step.1, ca⟩, ⟨_, _, bb, step.2, ba⟩⟩
  · rintro ⟨⟨c₁, c₂, cb, cs, ca⟩, b₁, b₂, bb, bs, ba⟩
    exact ⟨(c₁, b₁), (c₂, b₂), (quiet_iff client backend _ _).mpr ⟨cb, bb⟩,
      ⟨cs, bs⟩, (quiet_iff client backend _ _).mpr ⟨ca, ba⟩⟩

private theorem local_step_iff (client : LTS Client (Option (Interface ⊕ Local)))
    (backend : LTS Backend (Option Interface)) (s t : Client × Backend) (label : Local) :
    (connect client backend).STr s (some (.inr label)) t ↔
      client.STr s.1 (some (.inr label)) t.1 ∧ backend.τSTr s.2 t.2 := by
  simp only [visible_step_iff]
  constructor
  · rintro ⟨before, after, quietBefore, step, quietAfter⟩
    obtain ⟨cb, bb⟩ := (quiet_iff client backend _ _).mp quietBefore
    obtain ⟨ca, ba⟩ := (quiet_iff client backend _ _).mp quietAfter
    exact ⟨⟨_, _, cb, step.1, ca⟩, (step.2 ▸ bb).trans ba⟩
  · rintro ⟨⟨c₁, c₂, cb, cs, ca⟩, bs⟩
    exact ⟨(c₁, s.2), (c₂, s.2), (quiet_iff client backend _ _).mpr ⟨cb, .refl⟩,
      ⟨cs, rfl⟩, (quiet_iff client backend _ _).mpr ⟨ca, bs⟩⟩

private theorem observes_nil {State Label : Type*} (lts : LTS State (Option Label)) (s t : State) :
    Observes lts s [] t ↔ lts.τSTr s t :=
  LTS.sMTr_τSTr_iff.symm

private theorem observes_cons {State Label : Type*} (lts : LTS State (Option Label))
    (s t : State) (event : Label) (events : List Label) :
    Observes lts s (event :: events) t ↔
      ∃ next, lts.STr s (some event) next ∧ Observes lts next events t := by
  constructor
  · intro trace
    change lts.SMTr _ (some event :: events.map some) _ at trace
    cases trace with
    | stepL step rest => exact ⟨_, step, rest⟩
  · rintro ⟨_, step, rest⟩
    exact .stepL step rest

/-- A connected trace exists exactly when the client can perform that history
and the backend can perform its shared projection. Both retain their final
states. The same shared payload, order, and multiplicity matter on both sides. -/
public theorem observes_connect_iff (client : LTS Client (Option (Interface ⊕ Local)))
    (backend : LTS Backend (Option Interface)) (s t : Client × Backend) (events : List (Interface ⊕ Local)) :
    Observes (connect client backend) s events t ↔
      Observes client s.1 events t.1 ∧ Observes backend s.2 (events.filterMap Sum.getLeft?) t.2 := by
  induction events generalizing s with
  | nil => simpa only [List.filterMap_nil, observes_nil] using quiet_iff client backend s t
  | cons label events ih =>
    cases label with
    | inl label =>
      simp only [List.filterMap_cons, Sum.getLeft?_inl, observes_cons]
      constructor
      · rintro ⟨next, step, rest⟩
        obtain ⟨cs, bs⟩ := (interface_step_iff client backend _ _ _).mp step
        obtain ⟨cr, br⟩ := (ih next).mp rest
        exact ⟨⟨_, cs, cr⟩, _, bs, br⟩
      · rintro ⟨⟨c, cs, cr⟩, b, bs, br⟩
        exact ⟨(c, b), (interface_step_iff client backend _ _ _).mpr ⟨cs, bs⟩, (ih _).mpr ⟨cr, br⟩⟩
    | inr label =>
      simp only [List.filterMap_cons, Sum.getLeft?_inr, observes_cons]
      constructor
      · rintro ⟨next, step, rest⟩
        obtain ⟨cs, bs⟩ := (local_step_iff client backend _ _ _).mp step
        obtain ⟨cr, br⟩ := (ih next).mp rest
        exact ⟨⟨_, cs, cr⟩, ((observes_nil backend _ _).mpr bs).comp br⟩
      · rintro ⟨⟨c, cs, cr⟩, br⟩
        exact ⟨(c, s.2), (local_step_iff client backend _ _ _).mpr ⟨cs, .refl⟩, (ih _).mpr ⟨cr, br⟩⟩

/-- The language of a connected system is the client's language intersected
with the inverse image of the backend's language under interface projection. -/
public theorem observations_connect_eq (client : LTS Client (Option (Interface ⊕ Local)))
    (state : Client) (backend : LTS Backend (Option Interface)) (initial : Backend) :
    observations (connect client backend) (state, initial) =
      observations client state ∩ (List.filterMap Sum.getLeft?) ⁻¹' observations backend initial := by
  ext events
  constructor
  · rintro ⟨finish, actual⟩
    obtain ⟨clientTrace, backendTrace⟩ := (observes_connect_iff client backend _ _ _).mp actual
    exact ⟨⟨finish.1, clientTrace⟩, ⟨finish.2, backendTrace⟩⟩
  · rintro ⟨⟨clientEnd, clientTrace⟩, backendEnd, backendTrace⟩
    exact ⟨(clientEnd, backendEnd), (observes_connect_iff client backend _ _ _).mpr ⟨clientTrace, backendTrace⟩⟩

/-- Finite trace refinement is preserved by connection to a client that
synchronizes on the interface and may perform additional visible actions. -/
public theorem observations_connect_mono {Spec : Type*}
    (client : LTS Client (Option (Interface ⊕ Local))) (state : Client)
    (backend : LTS Backend (Option Interface)) (before : Backend)
    (spec : LTS Spec (Option Interface)) (initial : Spec)
    (refines : observations backend before ⊆ observations spec initial) :
    observations (connect client backend) (state, before) ⊆
      observations (connect client spec) (state, initial) := by
  rw [observations_connect_eq, observations_connect_eq]
  exact Set.inter_subset_inter (fun _ h => h) (Set.preimage_mono refines)

/-- A forward simulation on saturated steps suffices to refine the backend's
finite visible language. The empty prefix is present from either state. -/
public theorem observations_subset_of_simulation {Spec Label : Type*}
    {backend : LTS Backend (Option Label)} {spec : LTS Spec (Option Label)}
    {relates : Backend → Spec → Prop} {actual : Backend} {specified : Spec}
    (simulation : LTS.IsSimulation backend.saturate spec.saturate relates)
    (related : relates actual specified) :
    observations backend actual ⊆ observations spec specified := by
  rintro events ⟨finish, trace⟩
  cases events with
  | nil => exact ⟨specified, .refl _ _⟩
  | cons head tail =>
    have nonempty : (head :: tail).map some ≠ [] := by simp
    have raw := (LTS.saturate_mTr_sMTr_not_nil_iff nonempty).mpr trace
    obtain ⟨finish', observed, _⟩ := simulation.sim_trace related _ finish raw
    exact ⟨finish', (LTS.saturate_mTr_sMTr_not_nil_iff nonempty).mp observed⟩

/-- A further external projection may hide interface traffic after connection.
The client and backend must synchronize on the full payload before that hiding. -/
public theorem projected_observations_connect_mono {Spec Public : Type*}
    (client : LTS Client (Option (Interface ⊕ Local))) (state : Client)
    (backend : LTS Backend (Option Interface)) (actual : Backend)
    (spec : LTS Spec (Option Interface)) (specified : Spec)
    (observe : Interface ⊕ Local → Option Public)
    (refines : observations backend actual ⊆ observations spec specified) :
    (List.filterMap observe) '' observations (connect client backend) (state, actual) ⊆
      (List.filterMap observe) '' observations (connect client spec) (state, specified) :=
  Set.image_mono (observations_connect_mono client state backend actual spec specified refines)

/-- One finite specification trace explains the ordered public events.
Every public prefix comes from a cut of that trace shared by all callers.
Private steps can occur on either side of the cut. -/
public theorem joint_prefixes {Spec Public Caller : Type*}
    {View : Caller → Type*}
    (client : LTS Client (Option (Interface ⊕ Local))) (state : Client)
    (backend : LTS Backend (Option Interface)) (actual : Backend)
    (spec : LTS Spec (Option Interface)) (specified : Spec)
    (publish : Interface ⊕ Local → Option Public)
    (view : ∀ c, Public → Option (View c))
    (refines : observations backend actual ⊆ observations spec specified)
    {seen : List Public}
    (observed : seen ∈ List.filterMap publish '' observations (connect client backend) (state, actual)) :
    ∃ raw finish, (connect client spec).MTr (state, specified) raw finish ∧
      seen = raw.filterMap (fun e => e.bind publish) ∧
      ∀ p, p <+: seen → ∃ before after middle,
        raw = before ++ after ∧
        (connect client spec).MTr (state, specified) before middle ∧
        (connect client spec).MTr middle after finish ∧
        p = before.filterMap (fun e => e.bind publish) ∧
        ∀ c, p.filterMap (view c) = before.filterMap (fun e => (e.bind publish).bind (view c)) := by
  obtain ⟨events, ⟨finish, visible⟩, rfl⟩ :=
    projected_observations_connect_mono client state backend actual spec specified publish refines observed
  obtain ⟨raw, rfl, run⟩ := (observes_iff_erases _ _ _ _).mp visible
  rw [List.filterMap_filterMap]
  refine ⟨raw, finish, run, rfl, ?_⟩
  intro p shorter
  obtain ⟨before, ⟨after, rfl⟩, rfl⟩ := List.prefix_filterMap_iff.mp shorter
  obtain ⟨middle, left, right⟩ := (LTS.MTr.append_iff _).mp run
  exact ⟨before, after, middle, rfl, left, right, rfl, fun _ => List.filterMap_filterMap⟩

section Completion

open Hydra.Completion (History Key Observation)

/-- One atomic authoritative read observes its exact generation and answer.
This backend allows reads in the caller's scope at a fixed snapshot. -/
public def completionReads (history : History) (scope : Set Key) :
    LTS Unit (Option (Key × Observation)) where
  Tr _ action _ :=
    match action with
    | none => False
    | some (key, answer) => key ∈ scope ∧ answer = history.read key

private theorem completionReads_eq (before after : History) (scope : Set Key)
    (agree : ∀ key ∈ scope, before.read key = after.read key) :
    completionReads before scope = completionReads after scope := by
  apply LTS.ext
  funext _ action _
  cases action with
  | none => rfl
  | some action =>
    change (action.1 ∈ scope ∧ action.2 = before.read action.1) =
      (action.1 ∈ scope ∧ action.2 = after.read action.1)
    apply propext
    constructor
    · rintro ⟨owned, answer⟩
      exact ⟨owned, answer.trans (agree _ owned)⟩
    · rintro ⟨owned, answer⟩
      exact ⟨owned, answer.trans (agree _ owned).symm⟩

/-- Across covered journal promotion, any client that rereads only already
terminal decisions has the same finite read-context traces. The client may
make arbitrary private steps, retry the read, or publish its observations.
The promotion premises concern the protected log and the actually serving
snapshot. The operation describes reads once those snapshots serve the client. -/
public theorem protected_completion_reads {OperationId Claimant Descriptor : Type*}
    [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    {acknowledged protectedLog promoted served : Hydra.Completion.Journal OperationId Claimant Descriptor}
    (protects : acknowledged <+: protectedLog) (promotion : protectedLog <+: promoted)
    (serving : promoted <+: served) (scope : Set Key)
    (terminal : ∀ key ∈ scope, ∃ outcome, acknowledged.recover.authority.history.read key = .terminal outcome)
    (client : LTS Client (Option ((Key × Observation) ⊕ Local))) (state : Client) :
    observations (connect client (completionReads acknowledged.recover.authority.history scope)) (state, ()) =
      observations (connect client (completionReads served.recover.authority.history scope)) (state, ()) := by
  have retained := (Hydra.Completion.Journal.Failover.acknowledged_observations_survive protects promotion serving).2
  suffices same : completionReads acknowledged.recover.authority.history scope =
      completionReads served.recover.authority.history scope by rw [same]
  apply completionReads_eq
  intro key owned
  obtain ⟨outcome, before⟩ := terminal key owned
  have after : served.recover.authority.history.read key = .terminal outcome :=
    retained (a := (key, outcome)) before
  exact before.trans after.symm

/-- An in-scope change of observed answer can be detected by one read. The
observed label retains the generation even when answers agree elsewhere. -/
public theorem changed_completion_read_distinguished (before after : History) (scope : Set Key)
    (key : Key) (owned : key ∈ scope) (changed : before.read key ≠ after.read key) :
    [(key, before.read key)] ∈ observations (completionReads before scope) () ∧
      [(key, before.read key)] ∉ observations (completionReads after scope) () := by
  refine ⟨⟨(), .stepL (.single ⟨owned, rfl⟩) (.refl _ _)⟩, ?_⟩
  rintro ⟨finish, trace⟩
  obtain ⟨next, step, _⟩ := (observes_cons _ () finish _ []).mp trace
  obtain ⟨_, _, _, read, _⟩ := (visible_step_iff _ () next _).mp step
  exact changed read.2

end Completion

end Hydra.BackendSubstitution
