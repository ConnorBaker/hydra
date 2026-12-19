module

public import HydraAdmission.PreparedGrant
public import HydraAdmission.GrantProposalJournal
public import HydraAdmission.ReservationGrantTrace
import HydraFoundationProof.WP
import all HydraAdmission.PreparedGrant

namespace Hydra.Controller.PreparedGrant

open Hydra.Completion (ReservedStore)

open Hydra.Completion.GrantRecovery (Receipt)

open Hydra.Controller.GrantProposalJournal (Journal Settlement)

open Hydra.GrantProposal (Call)

open Hydra.WP Std.WP

variable {OperationId Claimant Descriptor Decision Read : Type}

section
set_option experimental.vcgen true

/-- A recorded lookup invokes settlement with exactly that receipt. The
settlement result is carried separately, including any I/O failure. -/
public theorem recoverReceipt_recorded [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    {journal : Journal OperationId Claimant Descriptor}
    {authority : ReservedStore OperationId Claimant Descriptor Decision Read}
    {call : Call OperationId Claimant Descriptor} {receipt : Receipt} {s a b}
    (pending : journal.lookup call.key call.operation s = .ok (.pending call) a)
    (found : authority.lookupGrantReceipt call.key call.operation call.request a =
      .ok (some (.recorded receipt)) b) :
    let saved := (journal.settle call (.grant (.recorded receipt))).toBaseIO b
    recoverReceipt journal authority call s =
      ⟨.lookedUp (.ok (some (.recorded receipt))) (some saved.val), saved.state⟩ := by
  cases hset : journal.settle call (.grant (.recorded receipt)) b with
  | ok val state =>
    have hs : (journal.settle call (.grant (.recorded receipt))).toBaseIO b = .mk (.ok val) state :=
      EIO.toBaseIO_eq_ok.mpr hset
    rw [hs]
    apply Triple.BaseIO_of
    unfold recoverReceipt
    vcgen <;> grind
  | error err state =>
    have hs : (journal.settle call (.grant (.recorded receipt))).toBaseIO b = .mk (.error err) state :=
      EIO.toBaseIO_eq_error.mpr hset
    rw [hs]
    apply Triple.BaseIO_of
    unfold recoverReceipt
    vcgen <;> grind

end

end Hydra.Controller.PreparedGrant
