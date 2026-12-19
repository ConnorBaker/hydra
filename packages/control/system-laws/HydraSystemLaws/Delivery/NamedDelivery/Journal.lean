module

public import HydraDeliveryPostgres.NamedDelivery.Journal.Handoff
public import HydraSystemLaws.Store.NamedReceipt.Guard
public import HydraSystemLaws.Store.PublicationRefinement.Joint.Retention
import all HydraDeliveryPostgres.NamedDelivery.Journal.Handoff
import all HydraDelivery.NamedDelivery
import all HydraStoreNixLaws.Runtime.NamedReceipt.Handoff
import all HydraStoreApi.NamedReceipt.Report
import HydraFoundationProof.WP
public import HydraDeliveryPostgresLaws.NamedDelivery.Journal
import HydraDeliveryPostgresLaws.NamedDelivery.Journal.Read

namespace Hydra.Controller.NamedDelivery.Postgres.Journal

open Lean Store Store.NamedReceipt Store.Retention Store.PublicationRefinement.Joint
open Hydra.WP Std.WP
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
  have ⟨state, a, loaded, first, claim, live, b, prior, selected, same, ref, reported, accepted, seen, held⟩ :
      ∃ (state : State scope) (a : World),
        j.load scope s = .ok (some state) a ∧
        ∃ first claim live b,
          state.first = some first ∧
          state.event.order.check = .ok claim ∧
          (((toJson state.event).compress == (toJson pin.issue).compress &&
            claim.source == pin.source &&
            receiver.directory.toString == state.event.order.directory &&
            receiver.destination == claim.destination &&
            claim.source.directory != state.event.order.directory) = true) ∧
          ∃ ref, state.event.order.checkReport first = .ok ref ∧
          (ref == pin.reference) = true ∧
          Handoff.recheck claim receiver first a = .ok live b ∧
          receiver.withUse claim.key live.retained (do
            let __do_lift ← authority.release pin.source
            if __do_lift = true then pure () else throw (IO.userError "unknown publication source"))
            b = .ok () t := by
    apply Triple.of_ok ok
    unfold releaseSource
    set_option experimental.vcgen true in vcgen
    rename_i _ a hload st hst first hfirst claim hclaim same ref hrep accepted b hrecheck res u held hres hu
    subst hst hres hu
    exact ⟨st, a, hload, first, claim, result, b, hfirst, hclaim, same, ref, hrep, accepted, hrecheck, held⟩
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at same
  obtain ⟨⟨⟨⟨issue, handle⟩, dirEq⟩, dest⟩, dir⟩ := same
  obtain ⟨saved, checked, _, _, linked⟩ := Handoff.recheck_returns seen
  have report : state.event.order.checkReport first = .ok saved.reference := by
    unfold Handoff.checkSaved at checked
    simp only [Order.checkReport, selected, bind, Except.bind, Receiver.checkReport, pure, Except.pure]
    rw [← dirEq, ← dest, checked]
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
    handle, by rwa [dirEq], by rw [← refEq]; exact report, seen, ?_, by rw [live.roots, root],
    live.metadata_eq, by rw [tag]; exact retained_read captured, ?_⟩
  · rw [linked, ← refEq]
    exact saved.canonical
  apply (Registry.withUse_checked held).2.map
  intro x y ran
  apply Triple.of_ok ran
  set_option experimental.vcgen true in vcgen
  rename_i s0 released s1 call hres hstate
  cases released <;> cases hres
  subst hstate
  exact ReleaseAuthority.release_recorded call

end Hydra.Controller.NamedDelivery.Postgres.Journal
