module

public import HydraWebGatewayLaws.Http.Observation
public import HydraWebGatewayLaws.Jobsets.ReadObservation
public import HydraRegistryLaws.Protocol.JobsetRegistration.Promotion
import all HydraJobsetApi.Protocol.JobsetGateway.Core
import all HydraRegistryLaws.Protocol.JobsetRegistration.Promotion
import all HydraRegistryLaws.Protocol.JobsetRegistryRead
import all HydraWeb.Jobsets.Gateway
import all HydraWebGatewayLaws.Http.Observation

/-!
# Retry and detail on replacement gateways

The protection point is shared by the retry and the detail read. Their
frontends and applied snapshots can differ. Available cuts, association of
the original call with its protected row and interpretation of registry IO
remain provider obligations.
-/

namespace Hydra.Web.Http.ReadRecovery

open Hydra.Controller.JobsetRunRegistry (Registry Run)
open Hydra.Web.Jobsets Hydra.Web.Jobsets.DurableService
open Hydra.Protocol.JobsetRegistration.Promotion (Cut Step)
open Hydra.Protocol.JobsetRegistryRead (invocation observe)
open Hydra.Web.Http.Observation (retry_registration detail_iff)
local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Row" => ByteArray × Run ByteArray ByteArray
local notation "Input" => Hydra.Protocol.JobsetRegistration.Service.Command
  (ByteArray × ByteArray) ByteArray ByteArray
local notation "Ledger" => Registry ByteArray ByteArray ByteArray ByteArray
local notation "View" => Hydra.Protocol.JobsetRegistryRead.Snapshot ByteArray ByteArray ByteArray ByteArray

variable {issued : Input → Evaluator.Journal.Attempt → Prop}
  {scope : ByteArray} {before : AuthorityPromotion.State Row} {row : Row}
  {view : View}

/-- A single queried scope of a registry snapshot is served by a
descendant of the protection point. Other scopes are unconstrained. -/
public def Serves (issued : Input → Evaluator.Journal.Attempt → Prop)
    (before : AuthorityPromotion.State Row) (scope : ByteArray) (view : View) : Prop :=
  ∃ cut : Cut issued scope, Relation.ReflTransGen (Step issued scope) before cut.active ∧
    view.rows scope = cut.rows

private theorem member (served : Serves issued before scope view)
    (saved : row ∈ before.protectedLog) : row ∈ view.rows scope := by
  obtain ⟨cut, steps, eq⟩ := served
  rw [eq]
  exact (AuthorityPromotion.State.served_prefix_of_steps
    (Protocol.JobsetRegistration.Promotion.history steps) cut.served).subset saved

/-- A later successful latest read names the protected row itself or
a strictly newer invocation. Every such row has an invocation witness. -/
public theorem latest (served : Serves issued before scope view) (saved : row ∈ before.protectedLog) :
    ∃ last : Row, observe view (.latest scope) = some last ∧
      issued ⟨⟨(scope,last.1),last.2.request⟩,last.2.binding⟩ last.2.attempt ∧
      (last = row ∨ invocation row < invocation last) := by
  have found := member served saved
  cases last : (view.rows scope).getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff.mp last] at found
    contradiction
  | some x =>
    refine ⟨x, last, ?_, ?_⟩
    · obtain ⟨cut, _, eq⟩ := served
      exact cut.origin (eq ▸ List.mem_of_getLast? last)
    · obtain ⟨xs, eq⟩ := List.getLast?_eq_some_iff.mp last
      have increasing := view.ordered scope
      rw [eq] at found increasing
      rcases List.mem_append.mp found with earlier | final
      · exact .inr ((List.pairwise_append.mp increasing).2.2 _ earlier x (by simp))
      · exact .inl (List.mem_singleton.mp final).symm

/-- Without protection a serving observation on the same authority can be
lost in a single permitted promotion. The new epoch can serve no rows. -/
public theorem unprotected (cut : Cut issued scope) (seen : row ∈ cut.rows)
    (empty : cut.active.protectedLog = []) :
    ∃ next : Cut issued scope, Step issued scope cut.active next.active ∧
      cut.epoch < next.epoch ∧ next.rows = [] ∧ ¬ cut.rows <+: next.rows := by
  let replica : Hydra.Semantics.FencedCell.Cell (List Row) := ⟨cut.active.writer.epoch + 1, []⟩
  have eligible : cut.active.CanPromote replica :=
    ⟨Nat.lt_succ_self _, empty ▸ List.prefix_rfl⟩
  have step : Step issued scope cut.active (cut.active.promote replica eligible) :=
    .promote eligible List.nil_prefix
  obtain ⟨first, initial, steps⟩ := cut.reached
  let next : Cut issued scope :=
    ⟨_, ⟨first, initial, steps.tail step⟩, [], replica.epoch, ⟨rfl, eligible.2, List.prefix_rfl⟩⟩
  refine ⟨next, step, ?_, rfl, ?_⟩
  · rw [cut.served.1]
    exact Nat.lt_succ_self _
  · intro h
    cases h.subset seen

variable {first : DurableService} {old : Ledger}
  {p n token : String} {force replayed : Bool} {id : Nat} {s t : Token}

private theorem lookup_saved {key : ByteArray} {run : Run ByteArray ByteArray}
    (served : Serves issued before scope view) (saved : (key, run) ∈ before.protectedLog) :
    observe view (.lookup scope key) = some run := by
  apply (Protocol.JobsetRegistryRead.lookup_iff ..).mpr
  rw [Protocol.JobsetRegistryRead.observe]
  simpa using (view.complete scope).mem_iff.mpr (member served saved)

/-- A protected row determines retries even after a lost registry response.
A byte mismatch suffices for conflict. Replay additionally needs the binding
to decode as a receipt for the requested scope, token and force flag. -/
public theorem protected_trigger {retry : DurableService} {current list read wake run}
    (valid : ¬ token.trimAscii.isEmpty = true) (uses : retry.Uses current)
    (served : Serves issued before (scopeBytes (p,n)) view)
    (saved : (token.toUTF8, run) ∈ before.protectedLog)
    (lookup : current.lookup (scopeBytes (p,n)) token.toUTF8 s =
      .ok (observe view (.lookup (scopeBytes (p,n)) token.toUTF8)) t) :
    (run.request.data ≠ (forceBytes force).data →
      dispatch (retry.gateway list read wake) (.trigger p n force (some token)) s =
        .ok (.observed .triggerConflict) t) ∧
    (run.request.data = (forceBytes force).data → ∀ r : Matched (p,n) token force,
      Decodes (p,n) token run r.val →
      dispatch (retry.gateway list read wake) (.trigger p n force (some token)) s =
        .ok (.observed (.registered run.attempt.invocation.toNat true)) (wake r.val t).state) := by
  rw [lookup_saved served saved] at lookup
  constructor
  · intro changed
    rw [Observation.dispatch_outcome]
    simp only [Observation.operation, Protocol.JobsetGateway.invoke, gateway,
      conflict_of_lookup uses valid lookup changed]
    rfl
  · intro same r decoded
    exact (Observation.replay_lookup (list := list) (read := read) (wake := wake) (r := r)
      uses valid lookup same decoded).2

/-- Protection associates every successful registration path, including
a lookup hit or a raced replay, with its exact raw row. -/
public def Protects (before : AuthorityPromotion.State Row) (first : DurableService) (old : Ledger)
    (p n token : String) (force replayed : Bool) (s : Token) : Prop :=
  ∀ run u, Recorded first old (p,n) token force replayed run s u →
    (token.toUTF8, run) ∈ before.protectedLog

open Protocol.JobsetGateway in
private theorem absent_read {gateway : Jobset.Service}
    (miss : dispatch gateway (.read p n) s = .ok (.observed none) t) :
    gateway.read p n s = .ok none t := by
  rw [Observation.dispatch_outcome] at miss
  simp only [Observation.operation, invoke] at miss
  cases h : gateway.read p n s with
  | error => rw [h] at miss; cases miss
  | ok raw =>
    rw [h] at miss
    cases raw with
    | none => cases miss; rfl
    | some value =>
      simp [checkReply, checkedRead] at miss
      split at miss <;> cases miss.1

/-- Retry delivers the same registration to the replacement wake callback.
Any returned detail from the protected history names that run with its
original source or an invoked, strictly newer run. -/
public theorem retry_and_detail {list read wake} (uses : first.Uses old)
    (returned : dispatch (first.gateway list read wake) (.trigger p n force (some token)) s =
      .ok (.observed (.registered id replayed)) t)
    (covered : Protects before first old p n token force replayed s)
    (issued : Input → Evaluator.Journal.Attempt → Prop) :
    ∃ (r : Matched (p,n) token force) (u : Token), r.val.attempt.invocation.toNat = id ∧
      (wake r.val u).state = t ∧
      (∀ {retry : DurableService} {current v} (list' read' wake') (a b : Token),
        Uses retry current → Serves issued before (scopeBytes (p,n)) v →
        current.lookup (scopeBytes (p,n)) token.toUTF8 a =
          .ok (observe v (.lookup (scopeBytes (p,n)) token.toUTF8)) b →
        retry.register (p,n) token force a = .ok (.accepted r.val true) b ∧
        dispatch (retry.gateway list' read' wake') (.trigger p n force (some token)) a =
          .ok (.observed (.registered id true)) (wake' r.val b).state) ∧
      (∀ {front : DurableService} {current v} (list') (jobs : Array Jobset) (reader wake') (a b c : Token)
          (reply : Protocol.JobsetGateway.Reply (.read p n)),
        jobs.find? (fun j => (j.project, j.name) == (p, n)) ≠ none →
        Uses front current → Serves issued before (scopeBytes (p,n)) v →
        current.latest (scopeBytes (p,n)) a = .ok (observe v (.latest (scopeBytes (p,n)))) b →
        dispatch (front.gateway list' (front.readDetail jobs reader) wake') (.read p n) a =
          .ok (.observed reply) c →
        ∃ detail shown, reply = some detail ∧ detail.1.val.latest = some shown ∧
          ((shown.id = id ∧ shown.source = r.val.binding.source) ∨
            (id < shown.id ∧ ∃ cmd attempt, issued cmd attempt ∧
              cmd.call.address.1 = scopeBytes (p,n) ∧ attempt.invocation.toNat = shown.id))) := by
  obtain ⟨r, run, u, recorded, decoded, woke, number, retry⟩ := retry_registration uses returned
  have saved := covered run u recorded
  refine ⟨r, u, ?_, woke, ?_, ?_⟩
  · rw [decoded.attempt, number]
  · intro next current v l read' wake' a b used served lookup
    rw [lookup_saved served saved] at lookup
    exact retry l read' wake' a b used lookup
  · intro front current v l jobs reader wake' a b c reply configured used served raw done
    obtain _ | detail := reply
    · exact (configured (absent (service := front) (reader := reader) (absent_read done))).elim
    obtain ⟨last, hit, sent, relation⟩ := latest served saved
    rw [hit] at raw
    obtain ⟨shown, present, sameId, sameSource⟩ :=
      detail_origin (reader := reader) (jobs := jobs) used raw ((detail_iff detail).mp done).1
    refine ⟨detail, shown, rfl, present, ?_⟩
    rcases relation with rfl | newer
    · exact .inl ⟨sameId.trans number, sameSource token r.val rfl decoded⟩
    · exact .inr ⟨number ▸ sameId.symm ▸ newer, _, _, sent, rfl, sameId.symm⟩

end Hydra.Web.Http.ReadRecovery
