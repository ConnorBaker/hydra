module

public import HydraWorkerRpc.NamedAuthority.ManagedAdmission
public import HydraWorkerRpc.NamedAuthority.ManagedAdmission.Codec
import HydraFoundationProof.WP
public import HydraWorkerRpcLaws.NamedAuthority.ManagedAdmission.Codec
import all HydraWorkerRpc.NamedAuthority.ManagedAdmission

namespace Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc

open Hydra.Transport.Grpc Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem eio_pure_ok {α : Type} {a b : α} {s t : Token}
    (ok : (pure a : IO α) s = .ok b t) : a = b ∧ s = t :=
  Triple.of_ok ok (Triple.pure a fun _ hs hr ht => ⟨hr, hs.symm.trans ht⟩)

private theorem lift_toBaseIO {α : Type} (action : IO α) (s : Token) :
    (liftM action.toBaseIO : IO (Except IO.Error α)) s = match action s with
      | .ok value u => .ok (.ok value) u
      | .error cause u => .ok (.error cause) u := by
  cases hact : action s with
  | ok value u =>
    apply Triple.ok_of (Triple.intro fun w hw => ?_)
    subst w
    exact (Spec.monadLift_BaseIO_EIO (ε := IO.Error) action.toBaseIO
      (fun r v => r = .ok value ∧ v = u) (fun _ _ => False)).le_wp s
      ((Spec.toBaseIO_EIO action (fun r v => r = .ok value ∧ v = u) estack⟨⟩).le_wp s
        (by rw [EIO.wp_apply_eq, hact]; exact ⟨rfl, rfl⟩))
  | error cause u =>
    apply Triple.ok_of (Triple.intro fun w hw => ?_)
    subst w
    exact (Spec.monadLift_BaseIO_EIO (ε := IO.Error) action.toBaseIO
      (fun r v => r = .error cause ∧ v = u) (fun _ _ => False)).le_wp s
      ((Spec.toBaseIO_EIO action (fun r v => r = .error cause ∧ v = u) estack⟨⟩).le_wp s
        (by rw [EIO.wp_apply_eq, hact]; exact ⟨rfl, rfl⟩))

private theorem caught_bind {α β : Type} (action : IO α) (next : Except IO.Error α → IO β) (s : Token) :
    ((liftM action.toBaseIO : IO _) >>= next) s = match action s with
      | .ok value u => next (.ok value) u
      | .error cause u => next (.error cause) u := by
  cases hact : action s with
  | ok value u =>
    have hl := lift_toBaseIO action s
    rw [hact] at hl
    exact EIO.bind_of_ok next hl
  | error cause u =>
    have hl := lift_toBaseIO action s
    rw [hact] at hl
    exact EIO.bind_of_ok next hl

/-- An invalid request returns before the protected authority port runs. -/
public theorem handle_invalid {route request cause} (invalid : decodeAt route request = .error cause)
    (authority : At route) :
    handle authority request = pure (ByteArray.empty, .invalidArgument "invalid managed admission request") := by
  unfold handle
  rw [invalid]

/-- A decoded invocation whose port raises an IO error emits an unobserved
reply at that exact final world. The error does not rule out a prior effect. -/
public theorem handle_unobserved {route authority request nonce command cause} {s t : Token}
    (decoded : decodeAt route request = .ok (nonce, command))
    (failed : dispatch authority command s = .error cause t) :
    handle authority request s =
      .ok (ByteArray.empty, .unavailable "managed admission outcome unobserved") t := by
  unfold handle
  rw [decoded]
  dsimp only
  rw [caught_bind, failed]
  change (pure (ByteArray.empty, _root_.Grpc.Status.unavailable "managed admission outcome unobserved") : IO _) t = _
  exact Triple.ok_of (Triple.pure _ fun _ h => by rw [h]; exact ⟨rfl, rfl⟩)

/-- A successful handler emission accounts for the exact port operation
and its answer. Losing the emitted reply does not undo that invocation. -/
public theorem handle_emitted {route : Route} {authority : At route} {request response} {s t : Token}
    (served : handle authority request s = .ok (response, .ok) t) :
    ∃ (nonce : ByteArray) (command : RoutedCommand route) (result : Response command.val),
      decodeAt route request = .ok (nonce, command) ∧
      dispatch authority command s = .ok result t ∧
      response = encodeReply request command.val result := by
  unfold handle at served
  cases requestRead : decodeAt route request with
  | error => rw [requestRead] at served; cases (eio_pure_ok served).1
  | ok invocation =>
    obtain ⟨nonce, command⟩ := invocation
    rw [requestRead] at served
    dsimp only at served
    rw [caught_bind] at served
    cases ran : dispatch authority command s with
    | error => rw [ran] at served; cases (eio_pure_ok served).1
    | ok result u =>
      rw [ran] at served
      dsimp only at served
      split at served
      · obtain ⟨heq, rfl⟩ := eio_pure_ok served
        cases heq
        exact ⟨nonce, command, result, rfl, ran, rfl⟩
      · cases (eio_pure_ok served).1

end Hydra.Agent.NamedAuthority.ManagedAdmission.Grpc
