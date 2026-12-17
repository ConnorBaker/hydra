module

public import HydraDeliveryPostgres.NamedDelivery.Journal.Handoff
public import HydraStoreLaws.NamedReceipt.Guard
public import HydraStoreLaws.PublicationRefinement.Joint.Retention
import all HydraDeliveryPostgres.NamedDelivery.Journal.Handoff
import all HydraDelivery.NamedDelivery
import all HydraStore.NamedReceipt.Handoff
import all HydraStore.NamedReceipt.Report
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

namespace Hydra.Controller.NamedDelivery.Postgres.Journal

open Lean Store Store.NamedReceipt Store.Retention Store.PublicationRefinement.Joint
local notation "World" => ST.Internal.Void IO.RealWorld

/-- A successful handoff loads the exact protected issue and first report,
verifies its receiving closure afresh, and requests release of just the
authorized source under the receiving operation's shared use lock.
The release can finish or repeat an earlier retirement. -/
public theorem releaseSource_checked {j : Journal} {scope : Scope} {pin : ReleasePin}
    {receiver : Registry} {authority : ReleaseAuthority} {s t : World}
    (ok : j.releaseSource scope pin receiver authority s = .ok () t) :
    ∃ (state : State scope) (first : Json) (claim : Claim) (result : Confirmed claim) (a b c : World),
      j.load scope s = .ok (some state) a ∧
      (toJson state.event).compress = (toJson pin.issue).compress ∧
      state.first = some first ∧ state.event.order.check = .ok claim ∧
      claim.root = scope.artifact ∧ claim.source = pin.source ∧
      claim.source.directory ≠ receiver.directory.toString ∧
      state.event.order.checkReport first = .ok pin.reference ∧
      Handoff.recheck claim receiver first a = .ok result b ∧
      (Handoff.answer result).reference = pin.reference.toUTF8 ∧
      result.retained.observation.roots = #[scope.artifact] ∧
      (∀ path : String, claim.table[path]? = result.retained.observation.table[path]?) ∧
      VerifiedRead receiver (Handoff.answer result).tag result.retained c ∧
      UsedBy receiver claim.key result.retained (RecordedRelease authority pin.source) b t := by
  unfold releaseSource at ok
  obtain ⟨_ | state, a, loaded, ok⟩ := EST.bind_ok.mp ok
  · contradiction
  dsimp only at ok
  cases prior : state.first <;> rw [prior] at ok
  · contradiction
  rename_i first
  dsimp only at ok
  cases selected : state.event.order.check <;> rw [selected] at ok
  · contradiction
  rename_i claim
  dsimp only at ok
  split at ok
  case isFalse => contradiction
  rename_i same
  cases reported : state.event.order.checkReport first <;> rw [reported] at ok
  · contradiction
  rename_i ref
  dsimp only at ok
  split at ok
  case isFalse => contradiction
  rename_i accepted
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at same
  obtain ⟨⟨⟨⟨issue, handle⟩, dir⟩, dest⟩, distinct⟩ := same
  obtain ⟨live, b, seen, held⟩ := EST.bind_ok.mp ok
  obtain ⟨saved, checked, _, _, linked⟩ := Handoff.recheck_returns seen
  have report : state.event.order.checkReport first = .ok saved.reference := by
    unfold Handoff.checkSaved at checked
    simp only [Order.checkReport, selected, bind, Except.bind, Receiver.checkReport, pure, Except.pure]
    rw [← dir, ← dest, checked]
  have refEq := (Except.ok.inj (report.symm.trans reported)).trans (beq_iff_eq.mp accepted)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, old, valid, root⟩ := state.bound
  have eq := Except.ok.inj (valid.symm.trans selected)
  subst old
  have active := seen
  unfold Handoff.recheck at active
  rw [checked] at active
  obtain ⟨_, _, _, _, _, observed, tag⟩ := Handoff.observe_active active
  obtain ⟨_, _, c, captured⟩ := Handoff.active_capture observed
  refine ⟨state, first, claim, live, a, b, c, loaded, issue, prior, selected, root,
    handle, by rwa [dir], by rw [← refEq]; exact report, seen, ?_, by rw [live.roots, root],
    live.metadata_eq, by rw [tag]; exact retained_read captured, ?_⟩
  · rw [linked, ← refEq]
    exact saved.canonical
  apply (Registry.withUse_checked held).2.map
  intro x y ran
  obtain ⟨released, _, call, done⟩ := EST.bind_ok.mp ran
  cases released <;> cases done
  exact ReleaseAuthority.release_recorded call

end Hydra.Controller.NamedDelivery.Postgres.Journal
