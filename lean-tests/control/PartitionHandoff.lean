module

import all HydraSystemLaws.Execution.Promotion.PartitionFence
import all HydraFoundationAlgebras.FencedCell

/-! Model witness for `partition-promotion-provider-refinement`. A cached route
protects a grant after reservation. The standby sees its replacement, then the
writer sees resolution. Stop and applied positions model external observations. -/

open Hydra.Completion
open Hydra.Completion.Promotion Hydra.Completion.Promotion.PartitionFence

private def pos (n : Nat) : Position := ⟨"main", n⟩
private def q : Request := ⟨"move", "jobs", ⟨"old", 5⟩, ⟨"new", 9⟩, pos 1⟩
private def reserved := ((PromotionRoute.State.initial q.scope q.expected q.watermark).begin q).2
private def cut : Cut := ⟨q, pos 2⟩
private def receipt : Receipt :=
  ⟨q, ⟨q, cut.watermark⟩, ⟨q, .standby, pos 3⟩, ⟨q, .writer, pos 4⟩⟩

-- A fork can have a different first grant even at the same offset.
private def key : Key := ⟨8, 2⟩
private def journal (p : Position) : Journal Nat Nat String :=
  [.reserve key, .grant key 12 ⟨7, none, p.lineage⟩, .grant key 13 ⟨8, some 0, "retry"⟩,
   .resolve key 8 1 .succeeded].take p.pos

private theorem prefixAt {a b : Position} (h : a.Covers b) : journal b <+: journal a := by
  unfold journal
  rw [h.1]
  exact List.take_prefix_take_left h.2

private def draining : Hydra.AuthorityHandoff.State (Journal.Command Nat Nat String) :=
  ⟨⟨⟨q.expected.epoch, journal (pos 4)⟩, journal q.watermark, prefixAt (by decide)⟩, .draining⟩
private def gate : Acknowledgements := ⟨q.scope, q.expected, q.watermark, none⟩
private def advanced := { gate with watermark := cut.watermark }
private def shut := { advanced with closedBy := some q }
private def live : Supervisor := ⟨q.expected, none, false⟩
private def held := { live with heldBy := some q }
private def stopped := { held with stopped := true }

private theorem partitionHandoff :
    Relation.ReflTransGen Acknowledgements.Step gate shut ∧
    Relation.ReflTransGen Supervisor.Step live stopped ∧
    (∃ p closed next, ∃ snapshot : Journal Nat Nat String,
      verify receipt = some p ∧ (reserved.install p).1 = .published receipt ∧
      (reserved.install p).2.view = .active q.candidate (pos 2) ∧
      Relation.ReflTransGen Hydra.AuthorityHandoff.State.Step draining closed ∧
      closed.admission = .fenced ∧ closed.authority.protectedLog = journal cut.watermark ∧
      (Journal.recover closed.authority.protectedLog).pendingDispatch key =
        some ⟨12, 7, 0, "main"⟩ ∧
      closed.Step next ∧ next.route = some 9 ∧ ¬ next.CanUse 5 ∧ next.CanAuthorize 9 snapshot ∧
      closed.authority.protectedLog <+: snapshot ∧
      closed.authority.protectedLog.length < snapshot.length ∧
      snapshot.recover.read key = .terminal Outcome.succeeded) ∧
    (∀ later, Relation.ReflTransGen Acknowledgements.Step shut later →
      later.watermark = pos 2 ∧ ∀ s w p, later.authorize s w p = (false, later)) ∧
    (∀ later, Relation.ReflTransGen Supervisor.Step stopped later →
      later.heldBy = some q ∧ later.stopped = true ∧ later.confirm q = some ⟨q⟩) := by
  have ack : gate.authorize q.scope q.expected (pos 2) = (true, advanced) := rfl
  have close : advanced.close q = (some cut, shut) := rfl
  have checked : check q cut (stopped.confirm q) = some receipt.fence := rfl
  obtain ⟨_, confirmed, joined, covered⟩ := check_sound checked
  obtain ⟨p, verified⟩ := Option.isSome_iff_exists.mp (show (verify receipt).isSome by decide)
  -- Protect the very snapshot whose off-writer authorization advanced the cut.
  have allowed : draining.CanAuthorize 5 (journal cut.watermark) :=
    ⟨⟨by decide, rfl⟩, rfl, prefixAt covered, prefixAt (by decide)⟩
  let protectedState := draining.authorize _ _ allowed
  have applied : protectedState.authority.CanServe 5 (journal cut.watermark) :=
    ⟨rfl, List.prefix_rfl, allowed.2.2.2⟩
  let closed := protectedState.close _ applied
  have fenced : protectedState.Step closed := .close _ rfl _ applied
  obtain ⟨req, fence, ⟨next, step, route, serves, excluded⟩, denied, stays⟩ :=
    provider_promotion_refines (closed := closed) close confirmed checked verified rfl rfl
      journal rfl prefixAt
  obtain ⟨published, view, _⟩ := PromotionRoute.State.install_publishes
    (state := reserved) (promotion := p) (by rw [req]; rfl) (by rw [req]; rfl)
    (by rw [req]; exact ⟨rfl, rfl, rfl⟩)
  rw [receipt_of_verify verified] at published
  rw [req, fence, joined] at view
  have preserved := Hydra.AuthorityHandoff.State.authorized_reply_survives allowed
    (.tail (.single fenced) step) serves
  -- A last in-flight commit is still possible between hold and stop.
  refine ⟨.tail (.single (.authorize _ _ _ ack)) (.close _ _ close),
    .tail (.tail (.single (.hold q rfl rfl)) (.commit rfl)) (.stop held),
    ⟨p, closed, next, _, verified, published, view,
      .tail (.single (.authorize _ _ _ allowed)) fenced, rfl, rfl, rfl, step, route, excluded, serves,
      preserved, show 2 < 4 by decide, rfl⟩,
    denied, ?_⟩
  intro later path
  obtain ⟨locked, stoppedWriter⟩ := stays later path
  exact ⟨locked, stoppedWriter, (Supervisor.confirm_excludes_commits confirmed later path).2.2.1⟩

-- Change one observation at a time: missing stop, crossed incarnation,
-- stale replay, activation as standby, behind replay or on a fork.
private theorem refusesDrift :
    let prior := { q with expected.epoch := 4 }
    let other := { stopped with writer := prior.expected, heldBy := some prior }
    held.confirm q = none ∧ check q cut (held.confirm q) = none ∧
    check q cut ({ stopped with writer := prior.expected }.confirm q) = none ∧
    check q cut ({ stopped with heldBy := some prior }.confirm q) = none ∧
    other.confirm prior = some ⟨prior⟩ ∧ check q cut (other.confirm prior) = none ∧
    check q { cut with request := prior } (stopped.confirm q) = none ∧
    verify { receipt with replayed.applied := q.watermark } = none ∧
    verify { receipt with replayed.request := prior } = none ∧
    verify { receipt with activated.request := prior } = none ∧
    verify { receipt with activated.role := .standby } = none ∧
    verify { receipt with activated.applied := cut.watermark } = none ∧
    verify { receipt with activated.applied.lineage := "fork" } = none := by
  repeat' apply And.intro
  all_goals rfl
