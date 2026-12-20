module

public import HydraWeb.Jobsets.ReadDetail
public import HydraRegistryLaws.Protocol.JobsetRegistryRead
import all HydraJobsetApi.Service.Types
import all HydraRegistryApi.JobsetRunRegistry
import all HydraRegistryLaws.Protocol.JobsetRegistryRead
public import HydraWebGatewayLaws.Jobsets.GatewayObservation
public import HydraFoundationProof.WP
import all HydraWebGatewayLaws.Jobsets.GatewayObservation
import all HydraWeb.Jobsets.ReadDetail
import all HydraWeb.Jobsets.Durable

namespace Hydra.Web.Jobsets.DurableService

open Hydra.Controller.JobsetRunRegistry (Run)
open Hydra.WP

variable {service : DurableService} {scope : Scope} {run : Run ByteArray ByteArray}
  {s t u : World} {reader : (r : DurableReceipt) → IO (Displayed r)}

/-- A missing detail cannot be a successful read of a configured scope. -/
public theorem absent {jobs p n} (miss : service.readDetail jobs reader p n s = .ok none t) :
    jobs.find? (fun j => (j.project, j.name) == (p, n)) = none := by
  unfold readDetail at miss
  cases found : jobs.find? (fun j => (j.project, j.name) == (p, n)) with
  | none => rfl
  | some j =>
    rw [found] at miss
    obtain ⟨_, _, _, rest⟩ := EIO.bind_ok miss
    obtain ⟨_, _, _, done⟩ := EIO.bind_ok rest
    cases (EIO.pure_ok done).1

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
  unfold readDetail at shown
  cases found : jobs.find? (fun j => (j.project,j.name) == (p,n)) <;> rw [found] at shown
  · cases (EIO.pure_ok shown).1
  obtain ⟨latestRun, v, observed, rendered⟩ := EIO.bind_ok shown
  unfold latest at observed
  unfold scopeBytes at raw
  obtain ⟨_, _, hit, observed⟩ := EIO.bind_ok observed
  rw [raw] at hit
  obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj hit
  rw [Option.mapM, map_eq_pure_bind] at observed
  obtain ⟨receipt, w0, decoded, done⟩ := EIO.bind_ok observed
  obtain ⟨hl, rfl⟩ := EIO.pure_ok done
  rw [← hl] at rendered
  dsimp only [Option.mapM] at rendered
  rw [map_eq_pure_bind, bind_assoc, bind_assoc] at rendered
  obtain ⟨r, w1, read_r, rest_r⟩ := EIO.bind_ok rendered
  simp only [pure_bind] at rest_r
  obtain ⟨hdet, _⟩ := EIO.pure_ok rest_r
  simp only [readReceipt] at decoded
  cases same : String.fromUTF8? trigger with
  | none =>
    rw [same] at decoded
    exact (EIO.throw_ok_absurd decoded).elim
  | some tok =>
    rw [same] at decoded
    have dec := (receipt_ok decoded).2
    refine ⟨r.val, (Option.some.inj hdet) ▸ rfl, r.property.1.trans (congrArg (fun a => a.invocation.toNat) dec.attempt), ?_⟩
    intro token original eq old
    subst trigger
    simp [String.fromUTF8?] at same
    obtain ⟨_, rfl⟩ := same
    have eq := (dec.2 u).symm.trans (old.2 u)
    cases eq
    exact r.property.2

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
    split at ok
    case isFalse => cases (EIO.pure_ok ok).1
    rename_i found
    split at ok
    case isFalse => cases (EIO.pure_ok ok).1
    rename_i valid
    obtain ⟨rows, u, page, rest⟩ := EIO.bind_ok ok
    cases first : rows[0]? <;> simp only [first] at rest
    · cases (EIO.pure_ok rest).1
    rename_i receipt
    split at rest
    case isFalse => cases (EIO.pure_ok rest).1
    rename_i matched
    obtain ⟨shown, w', seen, done⟩ := EIO.bind_ok rest
    obtain ⟨hdet, rfl⟩ := EIO.pure_ok done
    cases hdet
    simp at valid matched
    exact ⟨found, valid.1, valid.2, rows, u, receipt, shown, page, first, matched.1, matched.2, seen, rfl⟩
  · rintro ⟨found, pos, bounded, rows, u, receipt, shown, page, first, number, handle, seen, rfl⟩
    simp only [found, pos, bounded, decide_true, Bool.and_self, ↓reduceIte]
    rw [EIO.bind_of_ok _ page]
    simp only [first, number, handle, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    rw [EIO.bind_of_ok _ seen]
    exact EIO.pure_eq _ _

open Hydra.Jobset Hydra.Protocol.JobsetRegistryRead

/-- Opening the gateway checks the route's declared ceiling. Every
accepted history request retains its full width on this registry. -/
public theorem history_width {jobsets registry resolve}
    (opened : openDurable jobsets registry resolve s = .ok service t)
    {limit : Nat} (width : limit ≤ maxHistoryPageSize) :
    registry.pageCeiling.elim limit (fun cap => min limit cap.val) = limit := by
  unfold openDurable at opened
  split at opened
  case isTrue => exact (EIO.throw_bind_ok_absurd opened).elim
  rename_i fits
  cases declared : registry.pageCeiling with
  | none => rfl
  | some cap =>
    simp [declared] at fits
    exact Nat.min_eq_left (width.trans fits)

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
  unfold DurableService.jobPage at visible
  split at visible
  case isFalse => exact (EIO.throw_bind_ok_absurd visible).elim
  dsimp only at visible
  split at visible
  case isFalse => exact (EIO.throw_bind_ok_absurd visible).elim
  rename_i valid width
  cases found : jobs.find? (fun j => (j.project, j.name) == (p, n)) <;> rw [found] at visible
  · cases (EIO.pure_ok visible).1
  have member : jobs.any (fun j => (j.project, j.name) == (p, n)) = true := by
    rw [← Array.isSome_find?]
    simp [found]
  unfold DurableService.historyPage
  simp only [width, member, ↓reduceIte]
  obtain ⟨⟨result, receipts⟩, u, read, rest⟩ := EIO.bind_ok visible
  cases result with
  | unknown | expired => cases (EIO.pure_ok rest).1
  | page hist =>
    obtain ⟨hpage, rfl⟩ := EIO.pure_ok rest
    cases hpage
    refine ⟨?_, fun row hmem => ?_⟩
    · rw [EIO.bind_of_ok _ read]
      exact EIO.pure_eq _ _
    · rcases Array.mem_map.mp hmem with ⟨_, _, rfl⟩
      rfl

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
    ((rows.toList.takeWhile fun r => r.attempt.invocation.toNat ≤ invocation cut).map handle).toArray t with
  | error e w => rw [EIO.bind_of_error _ hs]
  | ok r w => rw [EIO.bind_of_ok _ hs, pure_bind, EIO.pure_eq]

end Hydra.Web.Jobsets.DurableService
