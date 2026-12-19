module

public import HydraQueueSQLiteLaws.DurableQueue.ReportGrant
public import HydraQueueNixLaws.DurableQueue.EligibilityCheck
public import HydraSystemLaws.Queue.Planning.WorkerLocality.Alignment
import all HydraQueue.DurableQueue.RequestRange
import all HydraQueueNix.DurableQueue.RealizationEligibility
import all HydraNixExecution.LaunchScope
public import HydraQueueNixLaws.DurableQueue.RealizationEligibility
public import HydraNixExecutionLaws.LaunchScope

/-! Follow a cited registration through submission and a direct worker's
fresh Start. The worker need not trust a planner's store observation. -/

namespace Hydra.Controller.DurableQueue.ReportGrant

open Hydra.Agent Hydra.Agent.LaunchScope Hydra.Agent.LaunchScope.Preparation
open Hydra.Agent.ExecutionAuthority (NixSelection NixObserver Worker)
open Hydra.Protocol.NamedAuthority (Delivered staged_task)
open Hydra.Completion Hydra.Evaluator
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Hydra.Controller.ReportMaterialization
open Lean (Json)

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String
local notation "Limits" => Array ResourceReservation.Limit
local notation "Ledger" => ReservedStore UInt64 UInt64 String
local notation "Routes" => IO (LiveAdmission.Routes UInt64 UInt64 String)
local notation "Log" => GrantProposalJournal.Journal UInt64 UInt64 String

variable {sqlite registrations : System.FilePath} {scopes : Array String}
    {limits : Limits} {binding : RegistrationBinding} {policy : RealizationEligibility.Policy}
    {routes : Routes} {journal : Log} {authority : Ledger} {call : Call} {s t : Token}

local notation "State" => Hydra.Realization.Registration.State Journal.Attempt (List String) String ByteArray
local notation "Writer" => RealizationHandoff.Registry Journal.Attempt (List String) String ByteArray

/-- Where the report and a declaration supply paths, the selected
address is fixed independently of the metadata reader. -/
public theorem checked_path {scope : Scope} {expected : LaunchDescriptor.Expected}
    {source : Store.Nix.Client} (checked : Prepared scope expected source)
    {path basename : String} (known : expected.outputPath = some path)
    (literal : checked.observed.observation.declaration.path? = some basename) :
    path = (scope.storeDir / basename).toString := by
  have reported := checked.launch.request.reported
  simp [job] at reported
  exact checked.observed.observation.literal_path_eq (reported.trans known) literal

open Hydra.Controller.Planning.WorkerLocality

/-- A past direct probe of this proposal identifies the same job and
logical receiving store even across a change of cache, tooling, worker
table or scheduler policy. No estimate transfers to the later receipt. -/
public theorem measured_route {offers : Capture} {earlier : RealizationEligibility.Policy}
    {target : Target offers earlier} {nix : System.FilePath}
    {table : Std.HashMap String ProvisionedScope} {probe receiver : Scope}
    {cache : Store.Nix.Client} {bytes : Nat}
    (measured : target.Measured nix table ⟨probe, .direct cache⟩ bytes s t)
    (selected : RealizationEligibility.Selection policy target.grant.val)
    (launch : Launch receiver selected.expected) :
    target.selection.expected = selected.expected ∧
    probe.target.store = receiver.origin.store ∧ receiver.origin.store = receiver.target.store ∧
    probe.storeDir = receiver.storeDir ∧
    Store.DerivationFootprint.estimate nix cache probe.target probe.storeDir
      selected.expected.derivationPath s = .ok (some bytes) t := by
  have same := (Prod.mk.inj (Except.ok.inj
    (target.selection.decoded.symm.trans selected.decoded))).2
  obtain ⟨_, _, _, direct, estimate⟩ := measured.direct
  obtain ⟨_, _, ⟨seen, _⟩, _⟩ := measured
  rw [same] at seen estimate
  obtain ⟨origin, destination, directory, _⟩ := seen.same_work launch
  exact ⟨same, direct.symm.trans origin, origin.symm.trans (direct.trans destination),
    directory, estimate⟩

/-- Pair the assigned handle with the observed Start. Neither a prior
footprint probe nor stable store contents are required. -/
public theorem Submitted.staged {trace : ReservationGrantTrace.Run call} {assignment : Nat}
    {settled} {registry : Writer} {start finish : Token} {pairs : List (SelectedIntent × Key)}
    {intent : SelectedIntent} {view : Token → State → Prop} {initial : State}
    {report : RealizationEnrollment.Citation}
    (sent : Submitted sqlite registrations scopes limits binding (some policy) routes journal authority call
      (.submitted trace settled) s t)
    (won : trace.result = .ok (.grant (.recorded (.granted assignment))))
    (realization : isEvaluationRequest call.key.request = false)
    (calls : Runtime.Rounds registry (fun _ _ => pure ()) start pairs finish)
    (member : (intent, call.key) ∈ pairs)
    (beginning : view start initial)
    (sound : Runtime.Reflects view registry (fun _ _ => pure ()))
    (history : Continued sqlite registrations view finish routes call s)
    (codec : ∀ text json, String.fromUTF8? intent.evidence = some text → Json.parse text = .ok json →
      RealizationEnrollment.citation json = .ok (some report))
    {h : Control.DispatchHandle} {nix : System.FilePath} {route : NamedAuthority.Route}
    {exchange : NamedAuthority.Call} {table : Std.HashMap String ProvisionedScope}
    {scope : Scope} {cache : Store.Nix.Client} {last : Token}
    (assigned : h = ⟨call.key, ⟨call.operation, call.request.claimant, assignment, call.request.descriptor⟩⟩)
    {opened installed x y z : Token} {i : WorkerInstance}
    {trust : Bool} {observer : Option (NixObserver UInt64 UInt64 String)}
    {profiles : Std.HashMap String NixSelection} {failure : IO.Error}
    {worker configured : Worker UInt64 UInt64 String Store.Realization.Bundle}
    (created : NamedAuthority.openNix route exchange nix (fun encoded => do
      let some job := selectWork profiles table
        (fun value => (·.1) <$> LaunchDescriptor.NamedCapacity.interpret value) encoded
        | throw failure
      return job) trust (.bound i) observer opened = .ok worker installed)
    (checked : checkLaunches worker nix table
      (fun encoded => (·.1) <$> LaunchDescriptor.NamedCapacity.interpret encoded) x =
      .ok configured y)
    (dynamic : ∀ selected : RealizationEligibility.Selection policy call,
      policy.select call = .ok selected → scopeFor table selected.work = some ⟨scope, .direct cache⟩)
    (started : configured.start h z = .ok .started last) :
    ∃ selected : RealizationEligibility.Selection policy call,
      ∃ metadata r p q a b c u v, ∃ launch : Launch scope selected.expected, ∃ receipt prepared j,
      policy.select call = .ok selected ∧
      SQLiteRealizationRegistration.byKey sqlite registrations call.key r = .ok (some intent) p ∧
      policy.resolve selected.launch selected.source p = .ok metadata q ∧
      metadata.observed.observation.derivation.system ∈ selected.scope.systems ∧
      selected.expected.outputName = intent.origin.selection ∧
      selected.expected.derivationPath = report.derivation ∧
      report.outputs.filter (·.1 == intent.origin.selection) =
        #[(intent.origin.selection, selected.expected.outputPath)] ∧
      scope.origin.store = report.originStore ∧ scope.target.store = selected.scope.target.store ∧
      scope.storeDir = selected.scope.storeDir ∧
      worker.Probed h z a b ∧ Delivered exchange a b (route, .current h) (.current true) ∧
      resolve scope selected.work = .ok ⟨selected.expected, launch⟩ ∧
      Store.DerivationReplica.stageAdvertised nix (endpoints scope cache h).1
        (endpoints scope cache h).2 launch.request b = .ok receipt j ∧
      receipt.root.path = report.derivation ∧
      Store.DerivationFootprint.missing receipt.destination.table receipt.advertised.toList = some 0 ∧
      launch.prepare nix j = .ok prepared c ∧
      prepared.observed.observation.derivation.system ∈ scope.systems ∧
      worker.Rechecked h c u ∧ Delivered exchange u v (route, .claimAt h i) (.claim .acquired) ∧
      Hydra.Protocol.NamedAuthority.Submitted configured h (launch.selection.run nix h observer) z u v last := by
  obtain ⟨_, r, p, q, _, _, _, _, _, _, _, _, _, _, _, read, _, _, _, _, exactOffer, allowed, _⟩ :=
    sent.receipt won realization calls member beginning sound history codec
  have range : ¬call.key.request < firstRealization := by
    simp [isEvaluationRequest, UInt64.le_iff_toNat_le] at realization
    rw [UInt64.lt_iff_toNat_lt]
    have bound : firstRealization.toNat = lastEvaluation.toNat + 1 := by decide
    omega
  obtain ⟨selected, found, ⟨metadata, authorized⟩, name, drv, origin, output⟩ :=
    policy.cited range exactOffer allowed
  have decoded : ((·.1) <$> LaunchDescriptor.NamedCapacity.interpret h.dispatch.descriptor) =
      .ok selected.work := by
    rw [assigned]
    dsimp only
    rw [selected.decoded]
    rfl
  obtain ⟨a, b, c, u, v, _, launch, receipt, prepared, j, probe, current, resolved,
    copied, ready, pending, acquired, posted⟩ :=
    staged_task created checked decoded (dynamic selected found) started
  obtain rfl := RealizationEligibility.same_selection selected.decoded resolved
  obtain ⟨source, target, dir, _⟩ := launch.same_work selected.launch
  exact ⟨selected, metadata, r, p, q, a, b, c, u, v, launch, receipt, prepared, j,
    found, read, authorized, metadata.eligible, name, drv, output, source.trans origin,
    target, dir, probe, current, resolved, copied, receipt.reported.trans drv,
    receipt.none_missing, ready, prepared.eligible, pending, acquired, posted⟩

end Hydra.Controller.DurableQueue.ReportGrant
