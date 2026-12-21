module

public import HydraWeb.Jobsets.ReadDetail
public import HydraRegistryLaws.Protocol.JobsetRegistryRead
import all HydraJobsetApi.Service.Types
import all HydraRegistryApi.JobsetRunRegistry
import all HydraRegistryLaws.Protocol.JobsetRegistryRead
public import HydraWebGatewayLaws.Jobsets.GatewayObservation
import all HydraWebGatewayLaws.Jobsets.GatewayObservation
import all HydraWeb.Jobsets.ReadDetail
import all HydraWeb.Jobsets.Durable

namespace Hydra.Web.Jobsets.DurableService

open Hydra.Controller.JobsetRunRegistry (Run)
open Hydra.WP Std.WP

variable {service : DurableService} {scope : Scope} {run : Run ByteArray ByteArray}
  {s t u : World} {reader : (r : DurableReceipt) → IO (Displayed r)}

section
set_option experimental.vcgen true

/-- A missing detail cannot be a successful read of a configured scope. -/
public theorem absent {jobs p n} (miss : service.readDetail jobs reader p n s = .ok none t) :
    jobs.find? (fun j => (j.project, j.name) == (p, n)) = none := by
  apply Triple.of_ok miss
  unfold readDetail
  cases jobs.find? (fun j => (j.project, j.name) == (p, n))
  · vcgen
  · simp only [Option.mapM, map_eq_pure_bind, bind_assoc, pure_bind]
    vcgen <;> grind

/-- A present detail uses the exact run returned by the scoped latest read.
Re-reading the same encoded row preserves its source across reconfiguration. -/
public theorem detail_origin {registry jobs trigger p n detail}
    (uses : service.Uses registry)
    (raw : registry.latest (scopeBytes (p,n)) s = .ok (some (trigger, run)) u)
    (shown : service.readDetail jobs reader p n s = .ok (some detail) t) :
    ∃ shownRun, detail.latest = some shownRun ∧
      shownRun.id = run.attempt.invocation.toNat ∧
      ∀ token original, trigger = String.toUTF8 token → Decodes (p,n) token run original →
        shownRun.source = original.binding.source := by
  cases uses
  apply Triple.of_ok shown
  unfold readDetail latest
  simp only [Option.mapM, map_eq_pure_bind, bind_assoc, pure_bind]
  vcgen <;> subst_vars
  · rename_i decoded
    unfold scopeBytes at raw
    rw [raw] at decoded
    cases decoded
  · have hlat := ‹service.registry.latest (encode (p, n)) s = EST.Out.ok (some (_, _)) _›
    unfold scopeBytes at raw
    rw [raw] at hlat
    cases EST.Out.ok.inj hlat
    cases ‹some (trigger, run) = some (_, _)›
    cases ‹u = _›
    have hhit := ‹readReceipt (p, n) (trigger, run) u = _›
    unfold readReceipt at hhit; dsimp only at hhit
    cases same : String.fromUTF8? trigger with
    | none => rw [same] at hhit; exact (EIO.throw_ok_absurd hhit).elim
    | some tok =>
      rw [same] at hhit
      have dec := (receipt_ok hhit).2
      let hr : { run : Jobset.Run // run.id = _ ∧ run.source = _ } := ‹_›
      cases ‹some _ = some detail›
      refine ⟨_, rfl, hr.property.1.trans (congrArg (·.invocation.toNat) dec.attempt), fun token original eq old => ?_⟩
      subst trigger
      obtain ⟨_, rfl⟩ := by simpa [String.fromUTF8?] using same
      cases (dec.2 u).symm.trans (old.2 u)
      exact hr.property.2
  · cases ‹none = some detail›

/-- Exact successful historical reads. The selected page, checked handle
and observation of the original receipt lead to one reply. The registry
still has to implement scoped pages and preserve its committed bindings. -/
public theorem history_iff {jobs p n epoch id detail} :
    service.readHistory jobs reader p n epoch id s = .ok (some detail) t ↔
      jobs.any (fun job => (job.project, job.name) == (p, n)) = true ∧
      0 < id ∧ id < UInt64.size ∧
      ∃ rows u receipt, ∃ (shown : Displayed receipt),
        service.inventoryPage (p, n) (id - 1).toUInt64 1 s = .ok rows u ∧
        rows[0]? = some receipt ∧ receipt.attempt.invocation.toNat = id ∧
        receipt.binding.producer.historyEpoch = some epoch ∧
        reader receipt u = .ok shown t ∧
        detail = ⟨p, n, epoch, receipt.binding.selections, shown.val, restartParent receipt⟩ := by
  unfold readHistory
  constructor
  · intro ok
    apply Triple.of_ok ok
    vcgen <;> simp_all [Bool.and_eq_true]; grind
  · rintro ⟨found, pos, bounded, rows, u, receipt, shown, page, first, number, handle, seen, rfl⟩
    simp only [found, pos, bounded, decide_true, Bool.and_self, ↓reduceIte]
    rw [EIO.bind_of_ok _ page]
    simp only [first, number, handle, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    rw [EIO.bind_of_ok _ seen, EIO.pure_eq]

open Hydra.Jobset Hydra.Protocol.JobsetRegistryRead

/-- Opening the gateway checks the route's declared ceiling. Every
accepted history request retains its full width on this registry. -/
public theorem history_width {jobsets registry resolve}
    (opened : openDurable jobsets registry resolve s = .ok service t)
    {limit : Nat} (width : limit ≤ maxHistoryPageSize) :
    registry.pageCeiling.elim limit (fun cap => min limit cap.val) = limit := by
  apply Triple.of_ok opened
  unfold openDurable
  vcgen
  cases declared : registry.pageCeiling <;> simp_all
  exact width.trans ‹_›

/-- At the effective width the registry model returns the exact prefix. -/
public theorem history_page_rows (view : Snapshot Scope String Bool LaunchBinding)
    (scope : Scope) (after : UInt64) (limit : Nat) :
    (observe view (.page scope after limit)).toList =
      ((view.rows scope).filter fun row => decide (after.toNat < invocation row)).take limit := by
  rw [observe, List.toList_toArray]
  rfl

/-- The durable projection preserves the ordinary history page and its
final state. No run or build status follows from these registrations. -/
public theorem job_history {jobs : Array Jobset} {p n job cursor limit page}
    (visible : service.jobPage jobs p n job cursor limit s = .ok (.page page) t) :
    service.historyPage jobs p n cursor limit s = .ok (.page page.history) t ∧
      ∀ row ∈ page.rows, row.observation = none := by
  apply Triple.of_ok visible
  unfold DurableService.jobPage
  vcgen <;> subst_vars <;> simp_all [DurableService.historyPage]
  · have member : jobs.any (fun j => (j.project, j.name) == (p, n)) = true := by
      rw [← Array.isSome_find?, ‹Array.find? (fun j => (j.project, j.name) == (p, n)) jobs = some _›]; rfl
    simp only [Array.any_iff_exists, beq_iff_eq, Prod.mk.injEq] at member
    rcases member with ⟨i, hi, _, _, hp, hn⟩
    rw [ite_eq_left ⟨i, hi, hp, hn⟩, map_eq_pure_bind,
      EIO.bind_of_ok _ ‹service.readPage _ _ _ _ _ = _›, EIO.pure_eq]
    cases ‹_ = page›; rfl
  · cases ‹_ = page›; rcases Array.mem_map.mp ‹_ ∈ rows› with ⟨_, _, rfl⟩; rfl

end

open Hydra.Jobset Hydra.Protocol.JobsetRegistryRead

/-- Given an exact page observation, resuming at a still observable upper
handle checks the same page as reading at the original cut. Later
registrations need only extend this jobset's history. The two registry
calls can see different states. -/
public theorem resume_at_cut {jobs : Array Jobset} {p n limit} (cursor : HistoryCursor)
    (before later : Snapshot Scope String Bool LaunchBinding)
    (cut : String × Run Bool LaunchBinding)
    (configured : jobs.any (fun job : Jobset => (job.project, job.name) == (p, n)) = true)
    (width : 0 < limit ∧ limit ≤ maxHistoryPageSize)
    (range : 0 < cursor.after ∧ cursor.after < cursor.through.id ∧ cursor.through.id < UInt64.size)
    (latest : observe before (.latest (p, n)) = some cut)
    (bound : cursor.through = ⟨cut.2.binding.producer.historyEpoch, invocation cut⟩)
    (extendsScope : before.rows (p, n) <+: later.rows (p, n))
    {anchor rows : Array DurableReceipt} {receipt}
    (recheck : service.inventoryPage (p, n) (cursor.through.id - 1).toUInt64 1 s = .ok anchor u)
    (first : anchor[0]? = some receipt) (same : handle receipt = cursor.through)
    (read : service.inventoryPage (p, n) cursor.after.toUInt64 limit u = .ok rows t)
    (exactPage : rows.toList.map (fun r => (r.triggerId, (⟨r.force, r.binding, r.attempt⟩ :
      Run Bool LaunchBinding))) =
        (observe later (.page (p, n) cursor.after.toUInt64 limit)).toList) :
    service.historyPage jobs p n (some cursor) limit s =
      historySlice p n (some cursor) limit cursor.through
        ((observe before (.page (p, n) cursor.after.toUInt64 limit)).toList.map
          (fun x => ⟨x.2.binding.producer.historyEpoch, invocation x⟩)).toArray t := by
  have cutPage := page_at_cut before later (p, n) cursor.after.toUInt64 limit cut latest extendsScope
  rw [← exactPage, List.takeWhile_map] at cutPage
  simp only [historyPage, readPage, width.1, width.2, configured, range.1, range.2.1, range.2.2,
    decide_true, Bool.and_self, ↓reduceIte]
  rw [bind_assoc, Hydra.WP.EIO.bind_of_ok _ recheck]
  have sameHandle : (cursor.through == cursor.through) = true := by
    rcases cursor.through with ⟨e,i⟩
    change ((e == e) && (i == i)) = true
    simp
  simp only [first, Option.map_some, same, Option.filter, sameHandle, ↓reduceIte, pure_bind, Option.elim]
  rw [bind_assoc, Hydra.WP.EIO.bind_of_ok _ read]
  have eqLhs :
      (List.map (fun x => ⟨x.2.binding.producer.historyEpoch, invocation x⟩)
        (observe before (.page (p, n) cursor.after.toUInt64 limit)).toList).toArray =
      ((rows.toList.takeWhile fun r => r.attempt.invocation.toNat ≤ invocation cut).map handle).toArray := by
    rw [← cutPage]
    unfold handle
    simp only [List.map_map, Function.comp_def, invocation]
    rfl
  rw [eqLhs, bound, bind_assoc]
  cases hs : historySlice p n (some cursor) limit
    ⟨cut.2.binding.producer.historyEpoch, invocation cut⟩
    ((rows.toList.takeWhile fun r => r.attempt.invocation.toNat ≤ invocation cut).map handle).toArray t <;>
    first | rw [EIO.bind_of_error _ hs] | (rw [EIO.bind_of_ok _ hs, pure_bind, EIO.pure_eq])

end Hydra.Web.Jobsets.DurableService
