module

public import HydraWorkerRpc.NamedAuthority.ManagedAdmission
public import HydraWorkerRpc.NamedAuthority.ManagedAdmission.Codec
public import HydraFoundationProof.WP
public import HydraWorkerRpcLaws.NamedAuthority.ManagedAdmission.Codec
import all HydraWorkerRpc.NamedAuthority.ManagedAdmission

namespace Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc

open Hydra.Transport.Grpc Hydra.WP Std.WP

/-- An invalid request returns before the protected authority port runs. -/
public theorem handle_invalid {route request cause} (invalid : decodeAt route request = .error cause)
    (authority : At route) :
    handle authority request = pure (ByteArray.empty, .invalidArgument "invalid managed admission request") := by
  unfold handle
  rw [invalid]

/-- A decoded invocation whose port raises an IO error emits an unobserved
reply at that exact final world. The error does not rule out a prior effect. -/
public theorem handle_unobserved {route authority request nonce command cause} {s t : World}
    (decoded : decodeAt route request = .ok (nonce, command))
    (failed : dispatch authority command s = .error cause t) :
    handle authority request s =
      .ok (ByteArray.empty, .unavailable "managed admission outcome unobserved") t := by
  unfold handle
  rw [decoded]
  dsimp only
  rw [EIO.bind_of_ok _ ((EIO.lift_BaseIO_eq _ _).trans (by rw [EIO.toBaseIO_eq_error.mpr failed]))]
  exact EIO.pure_eq _ t

/-- A successful handler emission accounts for the exact port operation
and its answer. Losing the emitted reply does not undo that invocation. -/
public theorem handle_emitted {route : Route} {authority : At route} {request response} {s t : World}
    (served : handle authority request s = .ok (response, .ok) t) :
    ∃ (nonce : ByteArray) (command : RoutedCommand route) (result : Response command.val),
      decodeAt route request = .ok (nonce, command) ∧
      dispatch authority command s = .ok result t ∧
      response = encodeReply request command.val result := by
  unfold handle at served
  cases requestRead : decodeAt route request with
  | error => rw [requestRead] at served; cases (EIO.pure_ok served).1
  | ok invocation =>
    obtain ⟨nonce, command⟩ := invocation
    rw [requestRead] at served
    dsimp only at served
    obtain ⟨res, u, hl, rest⟩ := EIO.bind_ok served
    have hbase := EIO.lift_BaseIO_ok hl
    cases ran : dispatch authority command s with
    | error err u' =>
      rw [EIO.toBaseIO_eq_error.mpr ran] at hbase
      cases hbase
      cases (EIO.pure_ok rest).1
    | ok result u' =>
      rw [EIO.toBaseIO_eq_ok.mpr ran] at hbase
      cases hbase
      dsimp only at rest
      split at rest
      · obtain ⟨heq, rfl⟩ := EIO.pure_ok rest
        cases heq
        exact ⟨nonce, command, result, rfl, ran, rfl⟩
      · cases (EIO.pure_ok rest).1

end Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc
