module

import all HydraFoundationAlgebras.FencedCell
import all HydraAuthorityLaws.Execution.ConcurrentGrants
import all HydraAuthority.AuthorityPromotion
import all HydraSystemLaws.Execution.DeployedConformance
import all HydraSystemLaws.Execution.DatabaseFailover
import all HydraSystemLaws.Execution.Promotion.PartitionFence
import all HydraCompletionPromotion.Coordinator
import all HydraCompletionLaws.Execution.Persistence
import all HydraCompletionLaws.Execution.BackendSubstitution.Refinement
import all HydraAuthorityLaws.Execution.GrantAuthorization
import all HydraCompletionApi.Completion

/-!
Exercise the *joint* premises of `end_to_end_conformance`. The original
writer reserves a key. Its successor actually resolves and reads it. The
observer starts at the very state recovered by the handoff, not another
state satisfying just the route test. These are supplied model observations,
not evidence of a deployed supervisor or of fair scheduling.
-/

namespace Hydra.PromotedService

open Completion Persistence Persistence.Failover Execution.DeployedConformance
open Completion.Promotion (Request Fence Position VerifiedPromotion)
open Completion.Promotion.PartitionFence (Cut Acknowledgements Supervisor)

private def k : Key := ⟨3, 1⟩
private def request : Request := ⟨"handoff", "jobs", ⟨"left", 1⟩, ⟨"right", 2⟩, ⟨"db", 7⟩⟩
private def cut : Cut := ⟨request, ⟨"db", 8⟩⟩
private def fence : Fence := ⟨request, cut.watermark⟩
private def applied : Position := ⟨"db", 10⟩
private def restarted : Position := ⟨"db", 11⟩
private def receipt : Promotion.Receipt :=
  ⟨request, fence, ⟨request, .standby, cut.watermark⟩, ⟨request, .writer, applied⟩⟩
private def promoted := (Promotion.verify receipt).get (by decide)
private def old : Writer := ⟨request.scope, request.expected, "server-A"⟩
private def fresh : Writer := ⟨request.scope, request.candidate, "server-B"⟩
private def reserve : Transaction :=
  ⟨old, ⟨0, .reserve k, some (1, .reserved)⟩, .unknown, .reserved, .pending⟩
private def resolve : Transaction := ⟨fresh, ⟨3, .resolve k .succeeded, some (4, .resolved .committed)⟩,
  .pending, .resolved .committed, .terminal .succeeded⟩
private def observe : Transaction := ⟨fresh, ⟨5, .read k, some (6, .observed (.terminal .succeeded))⟩,
  .terminal .succeeded, .observed (.terminal .succeeded), .terminal .succeeded⟩
private def transfer : Transfer :=
  ⟨[reserve], ⟨old, cut.watermark, [(k, .pending)]⟩, ⟨fresh, applied, [(k, .pending)]⟩,
    [resolve, observe], ⟨fresh, restarted, [(k, .terminal .succeeded)]⟩⟩
private def serial : Serial := ⟨[reserve.invocation], [resolve.invocation, observe.invocation], id, 2⟩
private def draining : AuthorityHandoff.State Call :=
  ⟨⟨⟨1, [.reserve k]⟩, [.reserve k], List.prefix_rfl⟩, .draining⟩

private def topology : DeployedTopology where
  request := request
  cut := cut
  ackBefore := ⟨request.scope, request.expected, cut.watermark, none⟩
  ackNext := ⟨request.scope, request.expected, cut.watermark, some request⟩
  sup := ⟨request.expected, some request, true⟩
  fence := fence
  replayed := receipt.replayed
  activated := receipt.activated
  promotion := promoted
  oldWriter := old
  freshWriter := fresh
  protectedAt := restarted
  transfer := transfer
  ackClosed := by rfl
  supExcluded := by rfl
  fenceChecked := by rfl
  verified := (Option.some_get _).symm
  transferChecked := by decide

-- Keep every activation, transaction and image consistent with the pin.
-- Only reusing the original physical identity prevents this transfer.
private theorem sameIncarnation :
    let copied := {fresh with incarnation := old.incarnation}
    let changed := {transfer with
      activated.writer := copied
      reopened.writer := copied
      later := transfer.later.map fun (t : Transaction) => ({t with writer := copied} : Transaction)}
    changed.check promoted old copied restarted = false := by decide

-- Resolution changed the copied rows, so the position must also advance.
private theorem frozenWatermark :
    {transfer with reopened.position := applied}.check promoted old fresh applied = false := by decide

open Cslib BackendSubstitution.Refinement

-- One open read on the recovered data. The provider may stutter or
-- serve a protected observation through the new route. A read leaves
-- the log intact; the client stops waiting at the first public reply.
private abbrev State := AuthorityHandoff.State Call
private def seen (s : State) := (replay s.authority.protectedLog).read k
private abbrev Poll := Nat × Completion.Observation
private def reads : LTS State (Option Poll) :=
  ⟨fun s label t => t = s ∧ (label = none ∨
    s.route = some fresh.route.epoch ∧ ∃ id, label = some (id, seen s))⟩
private def watch : LTS Bool (Option Poll) :=
  ⟨fun waiting label next => label = none ∧ next = waiting ∨
    ∃ id, label = some (id, .terminal .succeeded) ∧ next = false⟩
private def related (s : State) (_ : Bool) :=
  s.route = some fresh.route.epoch ∧ seen s = .terminal .succeeded
private def matchesRead : Match reads watch related where
  advance := by
    rintro s b h l t ⟨rfl, step⟩
    refine ⟨b && l.isNone, ?_, h⟩
    rcases step with rfl | ⟨_, id, rfl⟩
    · exact .inl ⟨rfl, by simp⟩
    · exact .inr ⟨id, by rw [h.2], by simp⟩

private theorem response : Response reads watch related (· = true) (fun _ => 0)
    (fun _ label _ => label.isSome) (·.2 = .terminal .succeeded) where
  enabled := fun _ _ terminal => terminal none _ ⟨rfl, .inl rfl⟩
  miss := by
    rintro s b l t z _ pending _ (⟨rfl, rfl⟩ | ⟨_, rfl, _⟩) _ missed
    · exact ⟨pending, le_rfl, by simp⟩
    · exact (missed ⟨_, rfl, rfl⟩).elim

-- One private poll, then a distinct numbered read of the same protected data.
-- Establish recurrence without assuming (or using) the answer.
private def polls (s : State) : ωSequence (Option Poll) :=
  ⟨fun i => if i = 0 then none else some (i, seen s)⟩

private theorem handoff :
    ∃ after, transfer.Recovered draining old fresh (serial.earlier ++ serial.later) after ∧
      ¬ after.CanUse old.route.epoch ∧
      Sql.basic .postgres transfer.reopened.decode (.resolve k .failed) =
        (.resolved .conflict, transfer.reopened.decode) ∧
      ∃ i > 0, polls after i = some (i, .terminal .succeeded) := by
  obtain ⟨first, last, apart, earlier, later⟩ :=
    Serial.cuts (show serial.check transfer from by decide)
  let execution : DeployedExecution topology :=
    ⟨draining, serial.earlier, serial.later, serial.boundary, first, last, apart, earlier, later,
      rfl, rfl, rfl⟩
  obtain ⟨_, _, _, _, _, _, _, ⟨after, h⟩, _⟩ := end_to_end_conformance topology execution
  have history : transfer.Recovered draining old fresh (serial.earlier ++ serial.later) after := h
  have ⟨fixed, _, retry⟩ := history.resolutions.1
    (i := resolve.invocation) (by simp [serial]) rfl (Exposes.commit k .succeeded)
  have aligned : related after true := ⟨history.route, by rw [seen, ← history.reopened, fixed]⟩
  have ⟨_, fenced, progress⟩ := Controller.Replicated.progress_under_failover
    history matchesRead response (show true = true from rfl)
  refine ⟨after, history, fenced _ .refl, retry .failed, ?_⟩
  let snapshots : ωSequence State := ⟨fun _ => after⟩
  have run : reads.OmegaExecution snapshots (polls after) := by
    intro i
    exact ⟨rfl, if h : i = 0 then .inl (ite_eq_left h) else .inr ⟨history.route, i, ite_eq_right h⟩⟩
  have freshPoll (n : Nat) : polls after (n + 1) = some (n + 1, seen after) :=
    by simp [polls]
  have recurring (n : Nat) : ∃ i ≥ n, (polls after i).isSome :=
    ⟨n + 1, Nat.le_succ _, by rw [freshPoll]; rfl⟩
  obtain ⟨_, i, a, label, result⟩ := progress snapshots (polls after) rfl aligned run (fun _ => recurring)
  cases i with
  | zero => cases label
  | succ n =>
    rw [freshPoll] at label
    cases label
    exact ⟨n + 1, Nat.succ_pos n, (freshPoll n).trans (congrArg (fun x => some (n + 1, x)) result)⟩

end Hydra.PromotedService
