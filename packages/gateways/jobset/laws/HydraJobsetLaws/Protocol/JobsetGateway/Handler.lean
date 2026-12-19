module

public import HydraJobsetSession.Protocol.JobsetGateway.Service
public import Mathlib.Data.Set.Basic
import all HydraJobsetApi.Protocol.JobsetGateway.Core
import HydraFoundationProof.WP

/-! One decoded service invocation. A transport can lose the result.
The current session sees the answer but not the final IO state. Subsequent
commands may observe effects of error reporting. -/

namespace Hydra.Protocol.JobsetGateway

open Hydra.Jobset (Command Service)
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true

/-- The post-state on exception includes the attempt to report it. -/
public theorem handle_outcome (service : Service) (report : IO.Error → IO Unit)
    (c : Command) (s : Token) :
    handle service report c s = match invoke service c s with
      | .ok raw t => .ok (checkReply (detailCapabilities service) c raw) t
      | .error cause t => .ok .unavailable ((report cause).toBaseIO t).state := by
  cases hinv : invoke service c s with
  | ok raw t =>
    apply Triple.ok_of
    unfold handle
    vcgen <;> grind
  | error cause t =>
    apply Triple.ok_of
    unfold handle
    vcgen <;> try grind
    · rename_i hs _ _ hinv' _ _ hrep
      rw [hinv] at hinv'
      obtain ⟨rfl, rfl⟩ := EST.Out.error.inj hinv'
      exact (congrArg ST.Out.state (EIO.toBaseIO_eq_ok.mpr hrep)).symm
    · rename_i hs _ _ hinv' _ _ hrep
      rw [hinv] at hinv'
      obtain ⟨rfl, rfl⟩ := EST.Out.error.inj hinv'
      exact (congrArg ST.Out.state (EIO.toBaseIO_eq_error.mpr hrep)).symm

end

/-- Finite caller traces allowing loss. The response must be justified by
the observation relation. Pending calls and cuts require no response. -/
public def callerTraces (observes : Observes) (c : Command) : Set (List (Event c)) :=
  {events | (∃ last, (caller c).MTr .ready events last) ∧
    ∀ answer, .response answer ∈ events → observes c answer}

/-- A replacement preserves finite caller traces exactly when each answer
it can deliver has a matching synchronous exchange at the original service.
A cut does not certify that the service executed. -/
public theorem callerTraces_subset_iff (replacement original : Observes) (c : Command) (old : Value) :
    callerTraces replacement c ⊆ callerTraces original c ↔
      ∀ answer, replacement c answer → ∃ final,
        (endpointLts original).MTr (initial c old)
          [.com .caller .gateway (Value.command c), .com .gateway .caller (Value.result c answer)] final := by
  constructor
  · intro sub answer allowed
    have seen : [.request, .response answer] ∈ callerTraces replacement c := by
      refine ⟨⟨_, response_trace _⟩, ?_⟩
      simpa using allowed
    exact (exchange_trace _ c old answer ((sub seen).2 answer (by simp))).imp (fun _ h => h.1)
  · rintro matchesReplies events ⟨session, replies⟩
    refine ⟨session, fun answer member => ?_⟩
    obtain ⟨_, trace⟩ := matchesReplies answer (replies answer member)
    obtain ⟨_, _, _, _, _, result, eq, observed, _⟩ := exchange_inv trace
    cases eq
    exact observed

/-- The service answers visible for this invocation, hiding its final IO state. -/
public def replies (service : Service) (report : IO.Error → IO Unit) (s : Token) : Observes :=
  fun c answer => ∃ t, handle service report c s = .ok answer t

/-- On a fixed input state, the reporting policy cannot change this
invocation's visible reply. Its IO effects may affect subsequent calls. -/
public theorem replies_eq (service : Service) (first second : IO.Error → IO Unit) (s : Token) :
    replies service first s = replies service second s := by
  funext c answer
  apply propext
  unfold replies
  simp only [handle_outcome]
  cases invoke service c s <;> simp

end Hydra.Protocol.JobsetGateway
