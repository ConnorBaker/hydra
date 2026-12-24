module

public import HydraEvaluationNixCache.Profiles
public import HydraEvaluation.Profiles.LaunchBinding
public import HydraEvaluationNixCache.InputStaging
public import HydraEvaluationNixCache.IetsJournal
public import HydraEvaluation.IetsInventoryProfile
public import HydraEvaluationNixCache.IetsInventoryLive
public import HydraEvaluationNixCache.NixEvalJobs
public import Std.Data.HashMap
public import Std.Sync.Mutex
public import HydraFoundationProof.WP
import all HydraEvaluationNixCache.Profiles
public import HydraEvaluationNixCacheLaws.InputStaging

namespace Hydra.Evaluator.Profiles

open Lean Journal Hydra.WP

section
set_option experimental.vcgen true

/-- A listener observation is safe to remove iff it has begun draining, has zero
pending Start requests, and has zero active local producer attempts. -/
public theorem listener_safeToRemove_iff (o : ListenerObservation) :
    o.safeToRemove = true ↔ o.draining = true ∧ o.pendingStarts = 0 ∧ o.activeAttempts.isEmpty = true := by
  simp [ListenerObservation.safeToRemove, ListenerObservation.quiescent, Bool.and_eq_true, beq_iff_eq]

/-- An undrained listener is never safe to remove even when idle. -/
public theorem listener_undrained_not_safe (o : ListenerObservation) (h : o.draining = false) :
    o.safeToRemove = false := by
  simp [ListenerObservation.safeToRemove, h]

/-- A listener with any Start request racing the fence is never safe to remove. -/
public theorem listener_pending_not_safe (o : ListenerObservation) (h : 0 < o.pendingStarts) :
    o.safeToRemove = false := by
  have hne : (o.pendingStarts == 0) = false := beq_false_of_ne (Nat.ne_of_gt h)
  simp [ListenerObservation.safeToRemove, ListenerObservation.quiescent, hne]

/-- A listener with any active local producer attempt is never safe to remove. -/
public theorem listener_active_not_safe (o : ListenerObservation) (h : !o.activeAttempts.isEmpty) :
    o.safeToRemove = false := by
  have hne : o.activeAttempts.isEmpty = false := by simpa using h
  simp [ListenerObservation.safeToRemove, ListenerObservation.quiescent, hne]

end

end Hydra.Evaluator.Profiles
