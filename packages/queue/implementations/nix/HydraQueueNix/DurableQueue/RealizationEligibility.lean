module

public import HydraNixExecution.LaunchScope
public import HydraAdmission.AdmissionLoop
public import HydraWorker.LaunchDescriptor.NamedCapacity
import all HydraWorker.LaunchDescriptor.NamedCapacity
import all HydraWorker.LaunchDescriptor.Core
import all HydraCompletionApi.ResourceReservation.Json
import all Batteries.Data.Except
import all Init.System.IO
import all Init.System.ST
public import HydraQueue.NamedRealizationConsumer.Route
public import HydraQueue.DurableQueue.RegistrationAdmission
public import Std.Data.HashMap
import Std.Data.HashSet.Basic
public import Lean.Data.Json

/-! Check the realization system on the scheduler's trusted view of the
origin. Worker-side preparation remains mandatory. The configured routes
and systems must remain valid through the grant and at dispatch. -/

namespace Hydra.Controller.DurableQueue.RealizationEligibility

open Hydra.Agent
open Lean (Json FromJson fromJson?)
open Hydra.GrantProposal (Call)

private structure Launch where
  key : String
  originStore : String
  targetStore : String
  storeDir : System.FilePath
  metadataStore : Option String := none
  systems : Array String
  deriving FromJson

private structure Worker where
  claimant : UInt64
  host : String
  port : Nat
  footprintScope : Option String := none
  launchScopes : Array Launch
  deriving FromJson

private structure Config where
  nix : System.FilePath
  nixStore : System.FilePath
  workers : Array Worker
  deriving FromJson

/-- A successful observation includes the checked derivation and the system
membership for this exact route and request. -/
public abbrev Resolver := {scope : LaunchScope.Scope} → {expected : LaunchDescriptor.Expected} →
  LaunchScope.Launch scope expected → (source : Hydra.Store.Nix.Client) →
  IO (LaunchScope.Prepared scope expected source)

/-- A trusted map of routes and systems, indexed by the claimant and
profile present in the exact grant. A planner's worker label is insufficient. -/
public structure Policy where
  private mk ::
  /-- Consumer endpoints already matched to the configured workers. -/
  routes : Array (NamedRealizationConsumer.Route × Option String)
  /-- One uncached final check. -/
  resolve : Resolver
  /-- One observation of the offered work. -/
  private offers : IO Resolver
  scopes : Std.HashMap (UInt64 × String) (LaunchScope.Scope × Hydra.Store.Nix.Client)

/-- Replace just the metadata observation while retaining the route checks. -/
public def Policy.withResolver (policy : Policy) (resolve : Resolver) : Policy :=
  { policy with resolve, offers := pure resolve }

private def supportedStore (store : String) : Bool :=
  !store.trimAscii.isEmpty && !store.startsWith "-" && !store.startsWith "ssh://" &&
    !store.startsWith "ssh-ng://" && !store.contains '\x00'

private def configure (config : Config) (routes : Array NamedRealizationConsumer.Route) :
    Except String Policy := do
  unless config.nix.isAbsolute && config.nixStore.isAbsolute && !config.workers.isEmpty &&
      routes.size == config.workers.size do
    throw "realizationEligibility requires absolute tools and one entry per realization worker"
  let mut scopes : Std.HashMap (UInt64 × String) (LaunchScope.Scope × Hydra.Store.Nix.Client) := {}
  let mut matched := #[]
  let mut claimants : Std.HashSet UInt64 := {}
  let mut endpoints : Std.HashSet (String × Nat) := {}
  for worker in config.workers do
    unless !worker.host.trimAscii.isEmpty && 0 < worker.port && worker.port < UInt16.size &&
        !worker.launchScopes.isEmpty && !claimants.contains worker.claimant &&
        !endpoints.contains (worker.host, worker.port) do
      throw "realizationEligibility requires distinct claimants and matching provisioned endpoints"
    let some route := routes.find? (fun route => route.claimant == worker.claimant && route.host == worker.host &&
        route.port == worker.port && 0 < route.timeoutMs.getD 5000)
      | throw "realizationEligibility requires distinct claimants and matching provisioned endpoints"
    matched := matched.push (route, worker.footprintScope)
    claimants := claimants.insert worker.claimant
    endpoints := endpoints.insert (worker.host, worker.port)
    for launch in worker.launchScopes do
      let key := (worker.claimant, launch.key)
      unless LaunchDescriptor.validProfile launch.key && !scopes.contains key &&
          launch.storeDir.isAbsolute && supportedStore launch.originStore &&
          supportedStore launch.targetStore && launch.metadataStore.all supportedStore &&
          !launch.systems.isEmpty &&
          launch.systems.all (fun system => !system.trimAscii.isEmpty) do
        throw "invalid or duplicate realizationEligibility launch scope"
      let scope : LaunchScope.Scope := ⟨launch.key, ⟨config.nixStore, launch.originStore⟩,
        ⟨config.nixStore, launch.targetStore⟩, launch.storeDir, launch.systems⟩
      scopes := scopes.insert key (scope, ⟨config.nixStore, launch.metadataStore.getD launch.originStore⟩)
  let offers : IO Resolver := do
    let read ← readDerivationBatch config.nix
    return fun launch source => launch.inspectUsing read source
  return ⟨matched, fun launch source => launch.inspect config.nix source, offers, scopes⟩


/-- Read a policy only when requested. Its endpoints must match the
realization consumer's routes in this configuration. Missing or ambiguous
provisioning must not turn the policy off. -/
public def read (queue : Json) : Except String (Option Policy) := do
  let some config := (← queue.getObj?).get? "realizationEligibility" | return none
  let config : Config ← fromJson? config
  let routes ← queue.getObjValAs? (Array NamedRealizationConsumer.Route) "realizationWorkers"
  some <$> configure config routes

/-- Managed admission either checks eligibility locally or also requires
the installed registration policy. Only the checked configuration can
supply this pair to the service. -/
public structure Managed where
  private mk ::
  policy : Policy
  registration : Option RegistrationAdmission.ManagedPolicy

private def registration (fields : Json) (worker : String) (claimant : UInt64)
    (profile : String) : Except String RegistrationAdmission.ManagedPolicy := do
  let origin ← fields.getObjValAs? String "metadataOrigin"
  let systems ← fields.getObjValAs? (Array String) "systems"
  let policy : RegistrationAdmission.ManagedPolicy :=
    ⟨worker, claimant, profile, RegistrationAdmission.canonicalSystems systems, origin⟩
  unless LaunchDescriptor.validProfile profile && policy.valid do
    throw "invalid managed registration policy"
  return policy

/-- Provision only the logical policy. The metadata store address is local
to a scheduler and may change without changing the admission decision. -/
public def provisionManaged (json : Json) (worker : String) (claimant : UInt64)
    (profile : String) : Except String (Option RegistrationAdmission.ManagedPolicy) := do
  let some fields := (← json.getObj?).get? "realizationEligibility" | return none
  for (key, _) in (← fields.getObj?).toList do
    unless key == "systems" || key == "metadataOrigin" do
      throw s!"unsupported managed registration policy field: {key}"
  some <$> registration fields worker claimant profile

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
