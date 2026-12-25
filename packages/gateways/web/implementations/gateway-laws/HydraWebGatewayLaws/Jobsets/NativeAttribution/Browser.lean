module

public import HydraWebGatewayLaws.Http.Endpoint
public import HydraWebGatewayLaws.Http.Historical
public import HydraWebGatewayLaws.Jobsets.ScheduledRead
public import HydraWeb.Jobsets.IetsDurableEvaluator
import HydraWebGatewayLaws.Http.AsyncBridge
import all HydraWebGatewayLaws.Http.Endpoint
import all HydraWebGatewayLaws.Http.Historical
import all HydraWebGatewayLaws.Jobsets.ReadObservation
import all HydraWebGatewayLaws.Jobsets.ScheduledRead
import all HydraWebLocal.Http
import all HydraWeb.Jobsets.Durable
import all HydraWeb.Jobsets.IetsDurableEvaluator
import all HydraWeb.Jobsets.DurableEvaluator

/-! Trigger/historical attribution across replacement gateways, direct
evaluator Start after a registered HTTP trigger, and the ordinary browser POST
continuation. -/

namespace Hydra.Web.Jobsets.NativeAttribution

open Hydra.Controller.JobsetRunRegistry (Run Registry)
open Hydra.Protocol.JobsetRegistryRead (observe invocation Snapshot)
open Hydra.Protocol.JobsetRegistration
open Hydra.Evaluator.Journal (Attempt)
open DurableService Hydra.Web.Http.ReadRecovery
open Hydra.Web.Http.Observation (registration_iff run_iff submit_registered_iff)
open Hydra.Web.Http (dispatch)
open Hydra.WP

local notation "Raw" => Run ByteArray ByteArray
local notation "View" => Snapshot ByteArray ByteArray ByteArray ByteArray
local notation "Port" => Registry ByteArray ByteArray ByteArray ByteArray
local notation "Log" => Hydra.AuthorityPromotion.State (ByteArray × Raw)
local notation "Issued" => Service.Command (ByteArray × ByteArray) ByteArray ByteArray → Attempt → Prop

section History

variable {issued : Issued} {before : Log} {view : View} {scope : ByteArray} {key : ByteArray} {run : Raw}

/-- A protected invocation can be sought by its numeric predecessor,
even when that predecessor was never registered in the queried scope. -/
private theorem protected_page (served : Serves issued before scope view)
    (saved : (key, run) ∈ before.protectedLog) :
    observe view (.page scope (run.attempt.invocation.toNat - 1).toUInt64 1) = #[(key, run)] := by
  have found := Hydra.Web.Http.ReadRecovery.member served saved
  have ordered := view.ordered scope; obtain ⟨prior, _, split⟩ := List.mem_iff_append.mp found; rw [split] at ordered
  have cursor : (run.attempt.invocation.toNat - 1).toUInt64.toNat = invocation (key, run) - 1 :=
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le ..) run.attempt.invocation.toNat_lt_size)
  have skipped : (prior.filter fun row => decide (invocation (key, run) - 1 < invocation row)) = [] :=
    List.filter_eq_nil_iff.mpr fun row mem h => by
      have := (List.pairwise_append.mp ordered).2.2 row mem (key, run) (by simp)
      have := of_decide_eq_true h; have := view.positive scope _ found; omega
  have keep : invocation (key, run) - 1 < invocation (key, run) := by have := view.positive scope _ found; omega
  simp [observe, Hydra.Semantics.KeysetScan.page, Hydra.Semantics.KeysetScan.pending, split, List.filter_append, cursor, skipped, keep]

variable {service : DurableService} {registry : Port} {s t : World} {p n token : String} {r : DurableReceipt}

private theorem singleton (uses : service.Uses registry) (decoded : Decodes (p, n) token run r) {after : UInt64}
    (raw : registry.page (scopeBytes (p, n)) after 1 s = .ok #[(token.toUTF8, run)] t) :
    service.inventoryPage (p, n) after 1 s = .ok #[r] t := by
  cases uses; unfold inventoryPage readReceipt; erw [EIO.bind_of_ok _ raw]
  have utf : String.fromUTF8? token.toUTF8 = some token := by simp [String.fromUTF8?, token.isValidUTF8]
  have one : readReceipt (p, n) (token.toUTF8, run) t = .ok r t := by unfold readReceipt; simp only [utf]; exact decoded.2 t
  simp [Array.mapM, Array.mapM.map]; exact EIO.map_of_ok (fun a => #[a]) one

/-- For the invocation returned by the trigger, a present historical
answer uses the exact receipt passed to reconciliation. The run handler
checks the epoch against that receipt. The trigger returns only the
invocation and replay flag. The registry page and the trigger may be
served by different adapters. -/
public theorem trigger_history {first front : Jobset.Service} {old current : Port}
    {initial replacement : DurableService} {wake jobs reader}
    {force replayed : Bool} {id : Nat} {a b c : World} {epoch : String} {answer logs}
    (start : @Jobset.Service.trigger first = initial.trigger wake) (uses : initial.Uses old)
    (triggered : dispatch first (.trigger p n force (some token)) s = .ok (.observed (.registered id replayed)) t)
    (covered : Protects before initial old p n token force replayed s)
    (serving : Serves issued before (scopeBytes (p, n)) view) (opened : replacement.Uses current)
    (page : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
      .ok (observe view (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b)
    (route : front.run = replacement.readHistory jobs reader)
    (returned : dispatch front (.run p n epoch id) a = .ok (.observed (some (answer, logs))) c) :
    ∃ (r : Matched (p, n) token force) (run : Raw) (u : World) (shown : Displayed r.val),
      initial.register (p, n) token force s = .ok (.accepted r.val replayed) u ∧
      initial.Recorded old (p, n) token force replayed run s u ∧
      Decodes (p, n) token run r.val ∧ (wake r.val u).state = t ∧ r.val.attempt.invocation.toNat = id ∧
      current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a = .ok #[(token.toUTF8, run)] b ∧
      replacement.inventoryPage (p, n) (id - 1).toUInt64 1 a = .ok #[r.val] b ∧
      r.val.binding.producer.historyEpoch = some epoch ∧
      replacement.readHistory jobs reader p n epoch id a = .ok (some answer.val) c ∧
      reader r.val b = .ok shown c ∧
      answer.val = ⟨p, n, epoch, r.val.binding.selections, shown.val, restartParent r.val⟩ := by
  obtain ⟨valid, _, call⟩ := registration_iff.mp triggered; rw [start] at call
  obtain ⟨r, u, registered, number, _, woke⟩ := (registered_iff valid).mp call
  obtain ⟨run, recorded, decoded⟩ := register_recorded uses registered
  have hit := protected_page serving (covered _ _ recorded)
  rw [← decoded.attempt, number] at hit; rw [hit] at page
  have exactPage := singleton opened decoded page
  have read := ((run_iff _).mp returned).1; rw [route] at read
  obtain ⟨_, _, _, _, _, _, shown, lookup, found, _, issuedEpoch, display, detail⟩ := history_iff.mp read
  rw [exactPage] at lookup; cases lookup; cases found
  exact ⟨r, run, u, shown, registered, recorded, decoded, woke, number, page, exactPage, issuedEpoch, read, display, detail⟩

end History

end Hydra.Web.Jobsets.NativeAttribution

namespace Hydra.Web.Http.Observation

open Lean Std Async Std.Http Hydra.Protocol.JobsetGateway
open Hydra.Web.Http.AsyncBridge Hydra.Web.Jobsets
open Hydra.Controller Hydra.Evaluator DurableEvaluator
open IetsDurableEvaluator DurableService NativeAttribution Hydra.Web.Http.ReadRecovery

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Raw" => JobsetRunRegistry.Run ByteArray ByteArray
local notation "Port" => JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray
local notation "Log" => Hydra.AuthorityPromotion.State (ByteArray × Raw)
local notation "View" => Hydra.Protocol.JobsetRegistryRead.Snapshot ByteArray ByteArray ByteArray ByteArray
local notation "Issued" => Hydra.Protocol.JobsetRegistration.Service.Command (ByteArray × ByteArray)
  ByteArray ByteArray → Journal.Attempt → Prop

variable {front : Jobset.Service} {req : Request Body.Stream}
    {path : URI.Path} {query : Option URI.Query} {p n token : String} {s t : Token} {body : ByteArray} {payload : Json}

private theorem no_local_acceptance {initial : DurableService} {wake} {id reused}
    (start : @Jobset.Service.trigger front = initial.trigger wake)
    (called : dispatch front (.trigger p n false (some token)) s = .ok (.observed (.accepted id reused)) t) : False := by
  rw [dispatch_observed_iff] at called; obtain ⟨raw, call, checked⟩ := called
  simp only [operation, invoke, start] at call
  cases raw <;> simp only [checkReply, checkedTrigger] at checked <;> try cases checked
  · open Hydra.WP Std.WP in
    apply Triple.of_ok call; unfold DurableService.trigger
    set_option experimental.vcgen true in vcgen <;> subst_vars <;> simp_all
  · split at checked <;> cases checked

private theorem accepted_submission {initial : DurableService} {wake} {ctx : CancellationContext}
    (start : @Jobset.Service.trigger front = initial.trigger wake) (decoded : Trigger.decode body = .ok (false, some token))
    (taken : ((liftM (EAsync.lift (Trigger.submit front p n body)) : ContextAsync _) ctx s).val.get = .ok (.accepted, payload)) :
    ∃ id replayed epoch, payload = (Trigger.reply (.registered id replayed epoch)).2 ∧
      Trigger.submit front p n body s = .ok (Trigger.reply (.registered id replayed epoch))
        (((liftM (EAsync.lift (Trigger.submit front p n body)) : ContextAsync _) ctx s).state) := by
  rw [show (liftM (EAsync.lift (Trigger.submit front p n body)) : ContextAsync _) ctx s =
      _ from lift_easync_eq (Trigger.submit front p n body) s] at taken ⊢
  dsimp only [ST.Out.val, ST.Out.state] at taken ⊢; rw [maybeTask_pure_get] at taken
  cases submitted : Trigger.submit front p n body s with
  | error e w => rw [Hydra.WP.EIO.toBaseIO_eq_error.mpr submitted] at taken; cases taken
  | ok res w =>
    rw [Hydra.WP.EIO.toBaseIO_eq_ok.mpr submitted] at taken ⊢; cases taken
    open Hydra.WP Std.WP in
    apply Triple.of_ok submitted; simp only [Trigger.submit, decoded]
    set_option experimental.vcgen true in vcgen <;> subst_vars
    · cases ‹Jobset.TriggerResult› with
      | accepted => exact (no_local_acceptance start ‹_›).elim
      | registered id replayed epoch => cases ‹Trigger.reply _ = _›; exact ⟨_, _, _, rfl, rfl⟩
      | _ => simp [Trigger.reply] at *
    · cases (Prod.mk.inj ‹(_, _) = (Status.accepted, payload)›).1

end Hydra.Web.Http.Observation
