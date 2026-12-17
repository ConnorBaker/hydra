module

public import HydraQueueNix.DurableQueue.RealizationEligibility.Config
import all HydraQueueNix.DurableQueue.RealizationEligibility.Config
public import HydraQueueNix.DurableQueue.RealizationEligibility.Registration
import all HydraQueueNix.DurableQueue.RealizationEligibility.Registration
public import HydraAdmission.AdmissionLoop
public import HydraWorker.LaunchDescriptor.NamedCapacity
import all HydraWorker.LaunchDescriptor.NamedCapacity
import all HydraWorker.LaunchDescriptor.Core
import all HydraCompletionApi.ResourceReservation.Json
import all Batteries.Data.Except
import all Init.System.IO
import all Init.System.ST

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

private theorem same_selection {descriptor work : String} {actual expected : LaunchDescriptor.Expected}
    {scope : LaunchScope.Scope} {launch : LaunchScope.Launch scope actual}
    (binding : LaunchDescriptor.NamedCapacity.interpret descriptor = .ok (work, expected))
    (resolved : LaunchScope.resolve scope work = .ok ⟨actual, launch⟩) : actual = expected := by
  have decoded := LaunchScope.resolve_exact resolved
  unfold LaunchDescriptor.NamedCapacity.interpret at binding
  cases h : Hydra.Completion.ResourceReservation.Binding.decode descriptor with
  | error => simp [h, Bind.bind, Except.bind] at binding
  | ok grant =>
    cases g : LaunchDescriptor.decode grant.work with
    | error => simp [h, g, Bind.bind, Except.bind] at binding
    | ok value =>
      cases value with
      | legacy => simp [h, g, Bind.bind, Except.bind] at binding
      | exact retained =>
        simp [h, g, Bind.bind, Except.bind, Pure.pure, Except.pure] at binding
        obtain ⟨rfl, rfl⟩ := binding
        rw [g] at decoded
        exact (LaunchDescriptor.Descriptor.exact.inj (Except.ok.inj decoded)).symm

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
      | .ok ⟨_, launch⟩ =>
        return ⟨work, expected, scope, source, h, matched, same_selection h resolved ▸ launch⟩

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

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem lift_bind {α β : Type} (x : BaseIO α) (f : α → IO β) (s : Token) :
    ((liftM x : IO α) >>= f) s = f (x s).val (x s).state := rfl

private theorem pure_run {α : Type} (a : α) (s : Token) :
    (pure a : IO α) s = .ok a s := rfl

private theorem lifted {α : Type} (x : BaseIO α) (s : Token) :
    (liftM x : IO α) s = .ok (x s).val (x s).state := rfl

private theorem withheld_false (call : Call UInt64 UInt64 String) (s : Token) :
    (withheld call s).val = false := rfl

/-- For a realization, the check succeeds exactly when this call selects a
scope and the configured resolver on that scope returns a supported system. -/
public theorem Policy.allows_iff (policy : Policy) {first : UInt64}
    {call : Call UInt64 UInt64 String} (realization : ¬call.key.request < first) (s t : Token) :
    policy.allows first call s = .ok true t ↔
    ∃ selected : Selection policy call, policy.select call = .ok selected ∧
      ∃ prepared, policy.resolve selected.launch selected.source s = .ok prepared t := by
  unfold Policy.allows
  simp only [realization, ↓reduceIte]
  cases chosen : policy.select call with
  | error reason => simp [lifted, withheld_false]
  | ok selected =>
    simp only [Except.ok.injEq, exists_eq_left']
    cases observed : policy.resolve selected.launch selected.source s with
    | ok prepared u =>
      simp [lift_bind, EIO.toBaseIO, observed, pure_run]
    | error reason u =>
      simp [lift_bind, lifted, EIO.toBaseIO, observed, withheld_false]

/-- In the managed service the post-reserve check selects the exact call
and observes its derivation before invoking the guarded grant. The resolver
returns evidence at the configured metadata client. The worker checks Start. -/
public theorem Managed.granted {m : Managed} {port : RegistrationAdmission.Port}
    {store : Hydra.Completion.ReservedStore UInt64 UInt64 String Decision Read}
    {call : Call UInt64 UInt64 String} {s t result}
    (ok : ((port.admission m.eligibility).guardedUsing store).grant
      call.key call.operation call.request s = .ok result t) :
    ∃ u v, ∃ selected : Selection m.policy call, ∃ prepared, port.check call s = .ok true u ∧
      m.policy.select call = .ok selected ∧
      m.policy.resolve selected.launch selected.source u = .ok prepared v ∧
      store.grant call.key call.operation call.request v = .ok result t := by
  obtain ⟨u, v, checked, allowed, grant⟩ := RegistrationAdmission.Port.grantedEligible (call := call) ok
  obtain ⟨selected, found, prepared, observed⟩ :=
    (m.policy.allows_iff (call := call) (first := 0) (by simp [UInt64.lt_iff_toNat_lt]) u v).mp allowed
  exact ⟨u, v, selected, prepared, checked, found, observed, grant⟩

end Hydra.Controller.DurableQueue.RealizationEligibility
