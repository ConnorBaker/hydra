module

public import HydraWebGatewayLaws.Http.ReadRecovery
import HydraFoundationProof.WP
import all HydraWebGatewayLaws.Http.ReadRecovery
import all HydraWebGatewayLaws.Jobsets.GatewayObservation
import all HydraWeb.Jobsets.Gateway
import all HydraWeb.Jobsets.Durable

/-! Trace the checked trigger and historical run handlers across a
replacement. The caller supplies protection and a serving registry page
for this encoded scope. Reader identity, delivery and publication are
separate obligations. -/

namespace Hydra.Web.Jobsets.NativeAttribution

open Hydra.Controller.JobsetRunRegistry (Run Registry)
open Hydra.Protocol.JobsetRegistryRead (observe invocation Snapshot)
open Hydra.Protocol.JobsetRegistration
open Hydra.Evaluator.Journal (Attempt)
open DurableService
open Hydra.Web.Http.ReadRecovery
open Hydra.Web.Http.Observation (registration_iff run_iff)
open Hydra.Web.Http (dispatch)

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Raw" => Run ByteArray ByteArray
local notation "View" => Snapshot ByteArray ByteArray ByteArray ByteArray
local notation "Port" => Registry ByteArray ByteArray ByteArray ByteArray
local notation "Log" => Hydra.AuthorityPromotion.State (ByteArray × Raw)
local notation "Issued" => Service.Command (ByteArray × ByteArray) ByteArray ByteArray → Attempt → Prop

variable {issued : Issued} {before : Log} {view : View} {scope : ByteArray}
  {key : ByteArray} {run : Raw}

/-- A protected invocation can be sought by its numeric predecessor,
even when that predecessor was never registered in the queried scope. -/
public theorem protected_page (served : Serves issued before scope view)
    (saved : (key, run) ∈ before.protectedLog) :
    observe view (.page scope (run.attempt.invocation.toNat - 1).toUInt64 1) = #[(key, run)] := by
  have found := Hydra.Web.Http.ReadRecovery.member served saved
  have pos := view.positive scope _ found
  have ordered := view.ordered scope
  obtain ⟨prior, tail, split⟩ := List.mem_iff_append.mp found
  rw [split] at ordered
  have earlier := (List.pairwise_append.mp ordered).2.2
  have cursor : (run.attempt.invocation.toNat - 1).toUInt64.toNat = invocation (key, run) - 1 := by
    change (run.attempt.invocation.toNat - 1) % UInt64.size = run.attempt.invocation.toNat - 1
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le ..) run.attempt.invocation.toNat_lt_size)
  have skipped : (prior.filter fun row => decide (invocation (key, run) - 1 < invocation row)) = [] := by
    refine List.filter_eq_nil_iff.mpr fun row mem h => ?_
    have := earlier row mem (key, run) (by simp)
    have := of_decide_eq_true h
    omega
  have keep : invocation (key, run) - 1 < invocation (key, run) := by omega
  simp [observe, Controller.JobsetRunRegistry.Recovery.page,
    Controller.JobsetRunRegistry.Recovery.pending, split, List.filter_append, cursor, skipped, keep]

variable {service : DurableService} {registry : Port} {s t : Token}
  {p n token : String} {r : DurableReceipt}

private theorem singleton (uses : service.Uses registry)
    (decoded : Decodes (p, n) token run r) {after : UInt64}
    (raw : registry.page (scopeBytes (p, n)) after 1 s = .ok #[(token.toUTF8, run)] t) :
    service.inventoryPage (p, n) after 1 s = .ok #[r] t := by
  cases uses
  unfold inventoryPage
  erw [Hydra.WP.EIO.bind_of_ok _ raw]
  have utf : String.fromUTF8? token.toUTF8 = some token := by
    simp [String.fromUTF8?, token.isValidUTF8]
  have one : readReceipt (p, n) (token.toUTF8, run) t = .ok r t := by
    unfold readReceipt
    simp only [utf]
    exact decoded.2 t
  simp [Array.mapM, Array.mapM.map]
  open Hydra.WP Std.WP in
  set_option experimental.vcgen true in
  apply Triple.ok_of; vcgen <;>
    (first | (rename_i h; erw [one] at h; cases h; rfl) | (rename_i h; erw [one] at h; cases h))

/-- For the invocation returned by the trigger, a present historical
answer uses the exact receipt passed to reconciliation. The run handler
checks the epoch against that receipt. The trigger returns only the
invocation and replay flag. The registry page and the trigger may be
served by different adapters. -/
public theorem trigger_history {first front : Jobset.Service} {old current : Port}
    {initial replacement : DurableService} {wake jobs reader}
    {force replayed : Bool} {id : Nat} {a b c : Token} {epoch : String} {answer logs}
    (start : @Jobset.Service.trigger first = initial.trigger wake)
    (uses : initial.Uses old)
    (triggered : dispatch first (.trigger p n force (some token)) s =
      .ok (.observed (.registered id replayed)) t)
    (covered : Protects before initial old p n token force replayed s)
    (serving : Serves issued before (scopeBytes (p, n)) view)
    (opened : replacement.Uses current)
    (page : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
      .ok (observe view (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b)
    (route : front.run = replacement.readHistory jobs reader)
    (returned : dispatch front (.run p n epoch id) a = .ok (.observed (some (answer, logs))) c) :
    ∃ (r : Matched (p, n) token force) (run : Raw) (u : Token) (shown : Displayed r.val),
      initial.register (p, n) token force s = .ok (.accepted r.val replayed) u ∧
      initial.Recorded old (p, n) token force replayed run s u ∧
      Decodes (p, n) token run r.val ∧ (wake r.val u).state = t ∧
      r.val.attempt.invocation.toNat = id ∧
      current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a = .ok #[(token.toUTF8, run)] b ∧
      replacement.inventoryPage (p, n) (id - 1).toUInt64 1 a = .ok #[r.val] b ∧
      r.val.binding.producer.historyEpoch = some epoch ∧
      replacement.readHistory jobs reader p n epoch id a = .ok (some answer.val) c ∧
      reader r.val b = .ok shown c ∧
      answer.val = ⟨p, n, epoch, r.val.binding.selections, shown.val, restartParent r.val⟩ := by
  obtain ⟨valid, call⟩ := registration_iff.mp triggered
  rw [start] at call
  obtain ⟨r, u, registered, number, woke⟩ := (registered_iff valid).mp call
  obtain ⟨run, recorded, decoded⟩ := register_recorded uses registered
  have saved := covered _ _ recorded
  have hit := protected_page serving saved
  rw [← decoded.attempt, number] at hit
  rw [hit] at page
  have exactPage := singleton opened decoded page
  have read := ((run_iff _).mp returned).1
  rw [route] at read
  obtain ⟨_, _, _, rows, v, receipt, shown, lookup, found, _, issuedEpoch, display, detail⟩ :=
    history_iff.mp read
  rw [exactPage] at lookup
  cases lookup
  cases found
  exact ⟨r, run, u, shown, registered, recorded, decoded, woke, number, page, exactPage,
    issuedEpoch, read, display, detail⟩

end Hydra.Web.Jobsets.NativeAttribution
