module

public import HydraWeb.Jobsets.IetsDurableEvaluator
import HydraFoundationProof.WP
public import HydraQueue.ReportMaterialization
public import HydraEvaluationRpc.Grpc.Endpoint
public import HydraEvaluation.Profiles.LaunchBinding
public import HydraEvaluation.IetsJournal.Reader
public import HydraWeb.Jobsets.DurableEvaluator
public import HydraWeb.Jobsets.EvaluationAdmission
import all HydraWeb.Jobsets.IetsDurableEvaluator
import all HydraWeb.Jobsets.DurableEvaluator

namespace Hydra.Web.Jobsets.IetsDurableEvaluator

open Lean Hydra.Controller Hydra.Evaluator

open Hydra.Evaluator.Journal (Reader)

/-- A receipt with no registered authority cannot select a direct route. -/
public theorem no_default (authority endpoint pool encode) (run : DurableReceipt)
    (reconstructionBytes : Nat := Grpc.maxReportBytes)
    (pending : run.binding.producer.authority = none) :
    (resolver authority endpoint pool encode reconstructionBytes).available run = false := by
  simp [resolver, journalResolver, accepts, pending]

/-- The scheduled reader requires the winning authority. For a roster
receipt the journal must be provisioned. An existing single-owner
registration instead requires the exact original name. -/
public theorem observer_available (authority endpoint winner encode) (run : DurableReceipt)
    (reconstructionBytes : Nat := Grpc.maxReportBytes) :
    (observer authority endpoint winner encode reconstructionBytes).available run ↔
      run.binding.producer.shards = none ∧ winner = authority ∧
      (run.binding.producer.authority = some authority ∨
        (run.binding.producer.authority = none ∧ JournalAuthority.valid authority)) ∧
      run.binding.producer.operation.isSome := by
  cases h : run.binding.producer.authority <;>
    simp [observer, journalResolver, accepts, h, and_assoc]

/-- An opened observer exposes the retained receipt and a journal reader
for the requested endpoint. The result says nothing about remote delivery. -/
public theorem observer_connected {authority endpoint winner encode reconstructionBytes}
    {run : DurableReceipt} {s t : ST.Internal.Void IO.RealWorld}
    {attached : DurableEvaluator.Session ByteArray}
    (ok : (observer authority endpoint winner encode reconstructionBytes).connect run s = .ok attached t) :
    ∃ provider route v, ∃ ev : DurableEvaluator (Iets.Report × String) Iets.Job Iets.Diagnostic Iets.Job ByteArray,
      EvaluationAdmission.endpointFor authority endpoint reconstructionBytes v = .ok route t ∧
      attached = DurableEvaluator.session run ev ∧ ev.source = run.binding.producer.reportSource ∧
      ev.reader = journal provider route.reader := by
  have step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u v : ST.Internal.Void IO.RealWorld}
      (hx : (x >>= f) u = .ok b v) : ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
    open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
  have throw_ok_false {α : Type} (e : IO.Error) (b : α) (u v : ST.Internal.Void IO.RealWorld) :
      (throw e : IO α) u = .ok b v → False := by
    intro h
    open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok h; vcgen
  simp only [observer, journalResolver] at ok
  split at ok
  case isFalse =>
    obtain ⟨_, _, hthrow, _⟩ := step ok
    exact (throw_ok_false _ _ _ _ hthrow).elim
  cases hop : run.binding.producer.operation with
  | none =>
    rw [hop] at ok
    exact (throw_ok_false _ _ _ _ ok).elim
  | some operation =>
    rw [hop] at ok
    obtain ⟨_, _, _, rest⟩ := step ok
    obtain ⟨_, _, _, last⟩ := step rest
    split at last
    case isFalse =>
      obtain ⟨_, _, hthrow, _⟩ := step last
      exact (throw_ok_false _ _ _ _ hthrow).elim
    obtain ⟨route, w, connected, done⟩ := step last
    simp only [Option.mapM] at done
    have hok : ∃ (provider : String)
        (ev : DurableEvaluator (Iets.Report × String) Iets.Job Iets.Diagnostic Iets.Job ByteArray),
        attached = DurableEvaluator.session run ev ∧ ev.source = run.binding.producer.reportSource ∧
        ev.reader = journal provider route.reader ∧ w = t := by
      open Hydra.WP Std.WP in set_option experimental.vcgen true in
      apply Triple.of_ok done; vcgen; subst_vars; exact ⟨_, _, rfl, rfl, rfl, rfl⟩
    obtain ⟨provider, ev, rfl, hsrc, hread, rfl⟩ := hok
    exact ⟨provider, route, _, ev, connected, rfl, hsrc, hread⟩

end Hydra.Web.Jobsets.IetsDurableEvaluator
