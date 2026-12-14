module

public import HydraPlacementSession.Protocol.Placement
public import HydraSessions.AuthorityCall
public import HydraForecast.PhaseAdvice
import all HydraPlacement.Snapshot

/-!
# Delivered placement advice

The planner supplies the service reply. The reply label cites
the entire request as a logical correlation premise. A snapshot identifier
alone does not establish this correspondence on a transport. The producer
can be nondeterministic or partial. Advice never authorizes dispatch.
-/

namespace Hydra.Protocol.Placement.Service

open Cslib Cslib.StatefulProcesses
open Hydra.Scheduler
open AuthorityCall (Role)

/-- Possible successful proposals of one planner, before validation. -/
public abbrev Producer := Snapshot → Snapshot.Plan → Prop

/-- Messages in the projected client and planner cells. -/
public abbrev Value := AuthorityCall.Value Snapshot Snapshot.Plan

/-- State of the two projected endpoints. -/
public abbrev Configuration := AuthorityCall.Configuration Snapshot Snapshot.Plan

/-- Synchronous actions with the original observation attached to the response. -/
public abbrev Label := Cfg.TrLabel Role Value Empty

/-- Start with the client's complete snapshot and any old planner cell. -/
public abbrev initial := @AuthorityCall.initial Snapshot Snapshot.Plan

private def answers (produces : Producer) (s : Snapshot) (p : Snapshot.Plan) : Prop :=
  produces s p ∧ s.validate p = .ok ()

/-- The planner computes a checked proposal for the received snapshot. -/
public def network (produces : Producer) : LTS Configuration Label :=
  AuthorityCall.serviceLts (answers produces)

/-- Both messages of a successful invocation. -/
public def labels (s : Snapshot) (p : Snapshot.Plan) : List Label :=
  [.com .client .service (.request s), .com .service .client (.response s p)]

variable {produces : Producer} {s : Snapshot} {p : Snapshot.Plan} {old : Value}

/-- Invert any trace in which both endpoints have finished, without assuming
which plan was delivered, a trace length or a particular final store. -/
public theorem completed_trace {events : List Label} {final : Configuration}
    (run : (network produces).MTr (initial s old) events final)
    (done : ∀ role, final.net role = .nil) :
    ∃ p, events = labels s p ∧ final.store .client () = .response s p ∧
      final.store .service () = .request s ∧ produces s p ∧ s.Valid p := by
  obtain ⟨p, events, heard, stored, produced, valid⟩ :=
    AuthorityCall.service_completed_trace (answers := answers produces) run done
  exact ⟨p, events, heard, stored, produced, (s.validate_iff p).mp valid⟩

/-- The client can receive this answer in a completed exchange for every
initial planner cell. -/
public def Delivered (produces : Producer) (s : Snapshot) (p : Snapshot.Plan) : Prop :=
  ∀ previous : Value, ∃ events final, (network produces).MTr (initial s previous) events final ∧
    (∀ role, final.net role = .nil) ∧ final.store .client () = .response s p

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
    obtain ⟨final, path, heard, done⟩ := AuthorityCall.service_trace
      (request := s) (reply := p) (answers := answers produces) ⟨produced, (s.validate_iff p).mpr valid⟩ previous
    exact ⟨_, final, path, done, heard⟩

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

/-- The proposed count bounds all admissible counts on this observation.
The exchange also requires feasibility and permits any tie. -/
public def maximumCardinality : Producer := fun snapshot plan =>
  ∀ other, snapshot.Valid other → other.selected.size ≤ plan.selected.size

/-- Refining placements preserves and reflects the count objective on the
original hard observation, even when a projected solve is partial. This
does not identify which planner produced the refined placement. -/
public theorem maximumCardinality_advice_iff (advice : PhaseAdvice.Advice s p)
    (valid : s.validate p = .ok ()) :
    Delivered maximumCardinality s advice.result.1 ↔ Delivered maximumCardinality s p := by
  obtain ⟨work, checked⟩ := advice.result_refines valid
  have count : advice.result.1.selected.size = p.selected.size := by
    simpa only [Array.size_map] using congrArg Array.size work
  rw [exchange_iff, exchange_iff, and_iff_left ((s.validate_iff _).mp checked),
    and_iff_left ((s.validate_iff _).mp valid)]
  simp only [maximumCardinality, count]

/-- A larger feasible alternative rules out a maximum-count exchange,
even if the accepted plan passes validation or carries an optimum label. -/
public theorem excludes_maximumCardinality {other : Snapshot.Plan}
    (valid : s.validate other = .ok ()) (larger : p.selected.size < other.selected.size) :
    ¬ Delivered maximumCardinality s p := fun exchange =>
  Nat.not_le_of_lt larger (((exchange_iff ..).mp exchange).1 other ((s.validate_iff _).mp valid))

end Hydra.Protocol.Placement.Service
