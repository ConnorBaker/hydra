module

public import Hydra.Protocol.Placement
public import Hydra.Protocol.ShardDelegation
import all Hydra.Protocol.ShardDelegation
import all Hydra.Scheduler.Snapshot

/-!
# Delivered placement advice

Reuse the projected request and response of ShardDelegation. The worker role
is the planning client and the parent is the planner. The reply label cites
the entire request as a logical correlation premise. A snapshot identifier
alone does not establish this correspondence on a transport. The producer
can be nondeterministic or partial. Advice never authorizes dispatch.
-/

namespace Hydra.Protocol.Placement.Service

open Cslib Cslib.StatefulProcesses
open Hydra.Scheduler (Snapshot)
open ShardDelegation (Role)

/-- Possible successful proposals of one planner, before validation. -/
public abbrev Producer := Snapshot → Snapshot.Plan → Prop

/-- Messages in the projected client and planner cells. -/
public abbrev Value := ShardDelegation.Value Snapshot Snapshot.Plan

/-- State of the two projected endpoints. -/
public abbrev Configuration := ShardDelegation.Configuration Snapshot Snapshot.Plan

/-- Synchronous actions with the original observation attached to the response. -/
public abbrev Label := Cfg.TrLabel Role Value Empty

/-- Start with the client's complete snapshot and any old planner cell. -/
public abbrev initial := @ShardDelegation.initial Snapshot Snapshot.Plan

private def evaluate (produces : Producer) : Mech.FunCallEval Unit Value
  | (), [.request s], .response original p =>
    original = s ∧ produces s p ∧ s.validate p = .ok ()
  | _, _, _ => False

/-- The planner computes a checked proposal for the received snapshot. -/
public def network (produces : Producer) : LTS Configuration Label :=
  Cfg.lts (fun _ => false) (evaluate produces)

/-- Both messages of a successful invocation. -/
public def labels (s : Snapshot) (p : Snapshot.Plan) : List Label :=
  [.com .worker .parent (.request s), .com .parent .worker (.response s p)]

private def pending (s : Snapshot) : Configuration :=
  ⟨fun | .worker => .pre (.recvValue .parent ()) .nil
       | .parent => .pre (.sendValue .worker (.call () [.var ()])) .nil,
    fun _ _ => .request s⟩

private def start (s : Snapshot) (old : Value) : Configuration :=
  ⟨fun | .worker => .pre (.sendValue .parent (.var ())) ((pending s).net .worker)
       | .parent => .pre (.recvValue .worker ()) ((pending s).net .parent),
    (initial s old).store⟩

private theorem projection (s : Snapshot) (old : Value) : initial s old = start s old := by
  unfold start initial ShardDelegation.initial
  congr 1
  funext role
  cases role <;> simp [ShardDelegation.endpoints,
    ShardDelegation.exchange, ShardDelegation.project, ShardDelegation.projectExpr, pending]

private def finish (s : Snapshot) (p : Snapshot.Plan) : Configuration :=
  ⟨fun _ => .nil, (pending s).store[(Role.worker, ()) := ShardDelegation.Value.response s p]⟩

variable {produces : Producer} {s : Snapshot} {p : Snapshot.Plan} {old : Value}

private theorem realizes (proposal : produces s p) (valid : s.Valid p) (previous : Value) :
    (network produces).MTr (initial s previous) (labels s p) (finish s p) := by
  rw [projection]
  have first : (network produces).Tr (start s previous) (.com .worker .parent (.request s)) (pending s) := by
    refine .com (.com .pre .pre ?_) .var ?_
    · funext r; cases r <;> rfl
    · funext r x; cases r <;> cases x <;> rfl
  refine .stepL first (.stepL ?_ .refl)
  refine .com (.com .pre .pre ?_) (.call (.cons .var .nil) ?_) rfl
  · funext r; cases r <;> rfl
  · exact ⟨rfl, proposal, (s.validate_iff p).mpr valid⟩

private theorem cfg_eq {a b : Configuration} (hn : a.net = b.net) (hs : a.store = b.store) :
    a = b := by
  cases a; cases b; simp_all

private theorem noLocal {state next : Configuration} {r : Role}
    (external : ∀ role {a k}, Process.lts.Tr (state.net role) a k → a.isInternal = false)
    (step : (network produces).Tr state (.local r) next) : False := by
  change Cfg.Tr _ _ _ _ _ at step
  cases step with
  | assign net | condThen net | condElse net =>
    cases net with
    | «local» internal act _ =>
      rw [external r act] at internal
      contradiction

variable {l : Label} {next : Configuration}

private theorem only_request (h : (network produces).Tr (start s old) l next) :
    l = .com .worker .parent (.request s) ∧ next = pending s := by
  change Cfg.Tr _ _ _ _ _ at h
  cases l with
  | «local» => exact (noLocal (by intro r _ _ a; cases r <;> cases a <;> rfl) h).elim
  | sel _ _ v => cases v
  | com r _ _ =>
    cases h with
    | com net ev update =>
      cases net with
      | com send recv hn =>
        cases r <;> cases send
        cases recv
        cases ev
        exact ⟨rfl, cfg_eq (hn.trans (by funext r; cases r <;> rfl))
          (update.trans (by funext r x; cases r <;> cases x <;> rfl))⟩

private theorem only_response (h : (network produces).Tr (pending s) l next) :
    ∃ p, l = .com .parent .worker (.response s p) ∧ next = finish s p ∧
      produces s p ∧ s.Valid p := by
  change Cfg.Tr _ _ _ _ _ at h
  cases l with
  | «local» => exact (noLocal (by intro r _ _ a; cases r <;> cases a <;> rfl) h).elim
  | sel _ _ v => cases v
  | com r _ v =>
    cases h with
    | com net ev update =>
      cases net with
      | com send recv hn =>
        cases r <;> cases send
        cases recv
        cases ev with
        | call args result =>
          cases args with
          | cons a rest =>
            cases a
            cases rest
            cases v with
            | request => contradiction
            | response original p =>
              change original = s ∧ produces s p ∧ s.validate p = .ok () at result
              obtain ⟨rfl, produced, valid⟩ := result
              exact ⟨p, rfl, cfg_eq (hn.trans (by funext r; cases r <;> rfl)) update,
                produced, (Snapshot.validate_iff ..).mp valid⟩

private theorem no_step (step : (network produces).Tr (finish s p) l next) : False := by
  change Cfg.Tr _ _ _ _ _ at step
  cases step with
  | assign net | condThen net | condElse net =>
    cases net with
    | «local» _ act _ => cases act
  | com net => cases net with
    | com send _ _ => cases send
  | sel net => cases net with
    | sel send _ _ => cases send

/-- Invert any trace in which both endpoints have finished, without assuming
which plan was delivered, a trace length or a particular final store. -/
public theorem completed_trace {events : List Label} {final : Configuration}
    (run : (network produces).MTr (initial s old) events final)
    (done : ∀ role, final.net role = .nil) :
    ∃ p, events = labels s p ∧ final.store .worker () = .response s p ∧
      final.store .parent () = .request s ∧ produces s p ∧ s.Valid p := by
  rw [projection] at run
  cases run with
  | refl => cases done .worker
  | stepL first more =>
    obtain ⟨rfl, rfl⟩ := only_request first
    cases more with
    | refl => cases done .worker
    | stepL second tail =>
      obtain ⟨p, rfl, rfl, produced, valid⟩ := only_response second
      cases tail with
      | refl => exact ⟨p, rfl, rfl, rfl, produced, valid⟩
      | stepL step _ => exact (no_step step).elim

/-- The client can receive this answer in a completed exchange for every
initial planner cell. -/
public def Delivered (produces : Producer) (s : Snapshot) (p : Snapshot.Plan) : Prop :=
  ∀ previous : Value, ∃ events final, (network produces).MTr (initial s previous) events final ∧
    (∀ role, final.net role = .nil) ∧ final.store .worker () = .response s p

/-- Delivery requires both service production and placement admissibility. -/
public theorem exchange_iff (produces : Producer) (s : Snapshot) (p : Snapshot.Plan) :
    Delivered produces s p ↔ produces s p ∧ s.Valid p := by
  constructor
  · intro delivered
    obtain ⟨_, _, run, done, heard⟩ := delivered (.request s)
    obtain ⟨answer, _, stored, _, produced, valid⟩ := completed_trace run done
    cases stored.symm.trans heard
    exact ⟨produced, valid⟩
  · rintro ⟨produced, valid⟩ previous
    exact ⟨_, _, realizes produced valid previous, fun _ => rfl, rfl⟩

/-- The checked service exchange yields a legal caller observation. -/
public theorem caller_trace (delivered : Delivered produces s p) :
    (caller s).MTr .ready [.request s, .response p] (.accepted p) :=
  response_trace ((s.validate_iff p).mpr ((exchange_iff ..).mp delivered).2)

/-- The reference planner selects the first fitting offer in request order. -/
public def firstFit : Producer := fun s p => s.plan = .ok p

/-- The reference planner already guarantees admissibility on success. -/
public theorem firstFit_iff (s : Snapshot) (p : Snapshot.Plan) :
    Delivered firstFit s p ↔ s.plan = .ok p := by
  rw [exchange_iff]
  exact ⟨And.left, fun planned =>
    ⟨planned, (s.validate_iff p).mp (s.plan_valid p planned)⟩⟩

/-- Whenever the reference planner selects work, a service omitting all
work can still return admissible advice on the same snapshot. The client
can accept it, but the reference planner cannot have returned it. -/
public theorem admissible_omission (planned : s.plan = .ok p) (nonempty : p.selected ≠ #[]) :
    let empty : Snapshot.Plan := ⟨s.id, #[]⟩
    Delivered (fun _ candidate => candidate.selected = #[]) s empty ∧
      (caller s).MTr .ready [.request s, .response empty] (.accepted empty) ∧
      ¬ Delivered firstFit s empty := by
  intro empty
  have checked := (s.validate_iff p).mp (s.plan_valid p planned)
  have valid : s.Valid empty := by
    refine ⟨checked.1, rfl, _, .nil _, ?_, ?_⟩
    · exact List.nodup_nil
    · intro choice included
      cases included
  have delivered := (exchange_iff (fun _ candidate => candidate.selected = #[]) s empty).mpr ⟨rfl, valid⟩
  refine ⟨delivered, caller_trace delivered, fun same => nonempty ?_⟩
  exact congrArg Snapshot.Plan.selected (Except.ok.inj (planned.symm.trans ((firstFit_iff ..).mp same)))

end Hydra.Protocol.Placement.Service
