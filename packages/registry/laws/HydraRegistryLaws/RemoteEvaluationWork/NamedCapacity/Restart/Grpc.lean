import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraRegistryLaws.RemoteEvaluationWork.NamedCapacity.Restart
import HydraEvaluationLaws.Grpc.Start.Observation

/-! Discharge the service application in the managed restart exchange
from the native StartAtAuthority payloads. Transport delivery must match
the particular call after the two ledger observations. -/

namespace Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc

open Hydra.Evaluator
open Hydra.Evaluator.Grpc.Start
open Hydra.Completion.ResourceReservation (Store)

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- The Start input retained by the named evaluation descriptor. -/
def submission (w : Descriptor) : Legacy.Submission :=
  ⟨⟨w.attempt, w.profile⟩, w.profileBinding.toUTF8, w.operation⟩

/-- The managed invocation before interpreting its journal decision. -/
def invoked (i : Invocation) : Legacy.Invocation := ⟨i.service, i.initial, i.final⟩

/-- The raw response belongs to the handler for this dispatch. The grant
receipt and dispatch can be separate reads. No service result is assumed. -/
def Delivered (store : Store) (call : GrantCall) (work : Descriptor)
    (endpoint : Hydra.Evaluator.Grpc.Endpoint) (server id : JournalAuthority.Id)
    (i : Invocation) (s t : Token) : Prop :=
  ∀ n u v, store.authority.lookupGrantReceipt call.key call.operation call.request s =
      .ok (some (.recorded (.granted n))) u →
    store.authority.dispatch call.key u =
      .ok (some ⟨call.operation, call.request.claimant, n, call.request.descriptor⟩) v →
    Authority.Delivered (invoked i) server id (submission work) endpoint v t

/-- Supply the paired-handler premise of Restart.accepted or Restart.recovered
for the protected gRPC route. The owner law concerns just the selected
profile, token and invocation. -/
theorem paired {store call endpoint s t} {id server : JournalAuthority.Id}
    {work : Descriptor} {i : Invocation} (claimant : UInt64)
    (delivered : Delivered store call work endpoint server id i s t)
    (codec : Authority.decodeRequest (Authority.encode id (Authority.identity (submission work))) =
      .ok (id.val, Authority.identity (submission work)))
    (managed : i.service.managedAt work.profile)
    (owner : ∀ start, i.service.Managed work.profile start →
      ∀ (profile : Profiles.Profile) (exe : String) result,
        profile.binding exe = work.profileBinding.toUTF8 →
        start work.attempt profile exe work.operation i.initial = .ok result i.final →
        (Hydra.Evaluation.Prelaunch.begin i.prior
          (Profiles.journalBinding (profile.binding exe) (some work.operation))).1 = result) :
    ∀ n receipt, Sent store (Protected.grpc id claimant endpoint) call work n (.ok receipt) s t →
      i.Handled work receipt.value := by
  rintro n receipt ⟨_, _, u, v, grant, dispatch, run⟩
  have paired := delivered n u v grant dispatch
  have applied := (Authority.attributed (q := submission work) (i := invoked i) (server := server)
    (endpoint := endpoint) (id := id) run) paired codec
  exact ⟨managed, applied.2, owner⟩

end Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc
