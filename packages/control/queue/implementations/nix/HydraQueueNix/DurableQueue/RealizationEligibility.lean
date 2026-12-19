module

public import HydraQueueNix.DurableQueue.RealizationEligibility.Config
import all HydraQueueNix.DurableQueue.RealizationEligibility.Config
public import HydraQueueNix.DurableQueue.RealizationEligibility.Registration
import all HydraQueueNix.DurableQueue.RealizationEligibility.Registration
public import HydraAdmission.AdmissionLoop
public import HydraWorker.LaunchDescriptor.NamedCapacity
import HydraWorker.LaunchDescriptor.Core
public import HydraNixExecution.LaunchScope
import HydraCompletionApi.ResourceReservation.Json

/-! Check the realization system on the scheduler's trusted view of the
origin. Worker-side preparation remains mandatory. The configured routes
and systems must remain valid through the grant and at dispatch. -/

namespace Hydra.Controller.DurableQueue.RealizationEligibility

open Hydra.Agent

open Lean (Json)

open Hydra.GrantProposal (Call)

/-- Managed admission either checks eligibility locally or also requires
the installed registration policy. Only the checked configuration can
supply this pair to the service. -/
public structure Managed where
  private mk ::
  policy : Policy
  registration : Option RegistrationAdmission.ManagedPolicy

/-- The exact placement fixes the local launch route. A named metadata
origin selects a bound policy. Missing or malformed fields in this variant
cannot revert to a process-local check. -/
public def readManagedWarm (json : Json) (route : NamedRealizationConsumer.Route)
    (worker profile : String) (nix nixStore : System.FilePath) : Except String (Option Managed) := do
  let some fields := (← json.getObj?).get? "realizationEligibility" | return none
  let object ← fields.getObj?
  for (key, _) in object.toList do
    unless key == "systems" || key == "metadataStore" || key == "metadataOrigin" do
      throw s!"unsupported managed realizationEligibility field: {key}"
  let bound ← if object.contains "metadataOrigin" then
      some <$> registration fields worker route.claimant profile
    else pure none
  let systems ← match bound with
    | some p => pure p.systems
    | none => fields.getObjValAs? (Array String) "systems"
  let metadata ← fields.getObjValAs? String "metadataStore"
  let launch : Launch := {
    key := profile, originStore := "local", targetStore := "local", storeDir := "/nix/store"
    metadataStore := some metadata, systems }
  let configured : Worker := {
    claimant := route.claimant, host := route.host, port := route.port, launchScopes := #[launch] }
  return some ⟨← configure ⟨nix, nixStore, #[configured]⟩ #[route], bound⟩

/-- The exact reserved work and checked route selected before an origin read. -/
public structure Selection (policy : Policy) (call : Call UInt64 UInt64 String) where
  private mk ::
  /-- Work encoded in the original reservation. -/
  work : String
  /-- Launch profile, selected output and routes requested by this work. -/
  expected : LaunchDescriptor.Expected
  /-- The operator's provisioned route and supported systems. -/
  scope : LaunchScope.Scope
  /-- Scheduler-side store used to read the derivation metadata. -/
  source : Hydra.Store.Nix.Client
  /-- Decoding the offered descriptor yields exactly this work and request. -/
  decoded : LaunchDescriptor.NamedCapacity.interpret call.request.descriptor = .ok (work, expected)
  /-- The selected claimant and profile determine both the scope and metadata source. -/
  matched : policy.scopes[(call.request.claimant, expected.profile)]? = some (scope, source)
  /-- Evidence that the request can be interpreted in the selected scope. -/
  launch : LaunchScope.Launch scope expected

/-- The descriptor can only select a provisioned origin and target. -/
public def Policy.select (policy : Policy) (call : Call UInt64 UInt64 String) :
    Except String (Selection policy call) := do
  match h : LaunchDescriptor.NamedCapacity.interpret call.request.descriptor with
  | .error reason => throw reason
  | .ok (work, expected) =>
    match matched : policy.scopes[(call.request.claimant, expected.profile)]? with
    | none => throw "no provisioned realization scope"
    | some (scope, source) =>
      match resolved : LaunchScope.resolve scope work with
      | .error reason => throw reason
      | .ok ⟨actual, launch⟩ =>
        have same : actual = expected := by
          have decoded := LaunchScope.resolve_expected resolved
          unfold LaunchDescriptor.NamedCapacity.interpret at h
          cases hb : Hydra.Completion.ResourceReservation.Binding.decode call.request.descriptor with
          | error => simp [hb, Bind.bind, Except.bind] at h
          | ok grant =>
            cases g : LaunchDescriptor.decode grant.work with
            | error => simp [hb, g, Bind.bind, Except.bind] at h
            | ok value =>
              cases value with
              | legacy => simp [hb, g, Bind.bind, Except.bind] at h
              | exact retained =>
                simp [hb, g, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
                obtain ⟨rfl, rfl⟩ := h
                rw [g] at decoded
                exact (LaunchDescriptor.Descriptor.exact.inj (Except.ok.inj decoded)).symm
        return ⟨work, expected, scope, source, h, matched, same ▸ launch⟩

private def withheld (call : Call UInt64 UInt64 String) : BaseIO Bool := do
  let message := s!"hydra-scheduler: unconfirmed realization eligibility for {call.key.request}/{call.operation}"
  discard <| (IO.eprintln message).toBaseIO
  return false

/-- A failed check withholds only this offer. Evaluation invocations are
in a separate key range and do not require a realization observation. -/
public def Policy.allows (policy : Policy) (first : UInt64) (call : Call UInt64 UInt64 String) : IO Bool := do
  if call.key.request < first then return true
  match policy.select call with
  | .error _ => withheld call
  | .ok selected =>
    match ← (policy.resolve selected.launch selected.source).toBaseIO with
    | .ok _ => return true
    | .error _ => withheld call

/-- Acquire a reader for one sequential capture of eligible offers.
Only immutable metadata can be shared. The routing, selected output and
system checks run for every offer. Discard it before replanning. Always
use the original policy's `allows` to authorize submission. -/
public def Policy.forOffers (policy : Policy) (first : UInt64) :
    IO (Call UInt64 UInt64 String → IO Bool) := do
  let batch := policy.withResolver (← policy.offers)
  return batch.allows first

/-- Both readers use the same policy whose identity the registration
writer will compare. This port admits realizations only, with no exempt keys. -/
public def Managed.eligibility (m : Managed) : RegistrationAdmission.Eligibility :=
  ⟨m.policy.forOffers 0, m.policy.allows 0, m.registration⟩

end Hydra.Controller.DurableQueue.RealizationEligibility
