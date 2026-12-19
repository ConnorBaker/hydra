module

public import HydraWeb.Jobsets.Publication
import HydraFoundation.Distinct

/-! Commit historical realization evidence with the terminal decision in the
direct shared mode. The receipt identifies the store that supplied the checked
result. A current retention check belongs to a publication backend. -/

namespace Hydra.Web.Jobsets.SharedResult

open Lean Hydra.Completion Hydra.Controller
open Hydra.Completion.GrantRecovery (Dispatch)

public abbrev Pool := SharedRealization.Pool (Evidenced.Decision ByteArray) (Evidenced.Observation ByteArray)
public abbrev Lease := SharedRealization.Lease (Evidenced.Decision ByteArray) (Evidenced.Observation ByteArray)

private structure Binding where
  request : UInt64
  generation : UInt64
  operation : UInt64
  claimant : UInt64
  assignment : Authorized.Assignment
  descriptor : String
  deriving DecidableEq, FromJson, ToJson

private def Binding.forDispatch (key : Key) (dispatch : Dispatch UInt64 UInt64 String) : Binding :=
  ⟨key.request, key.generation, dispatch.operation, dispatch.claimant, dispatch.assignment, dispatch.descriptor⟩

private structure Receipt where
  binding : Binding
  workerStore : String
  outputPath : String
  worker : Option String
  deriving FromJson, ToJson

private def Receipt.read (key : Key) (dispatch : Dispatch UInt64 UInt64 String) (bytes : ByteArray) :
    Option Realized := do
  let raw ← String.fromUTF8? bytes
  let receipt : Receipt ← (Json.parse raw >>= fromJson?).toOption
  guard (receipt.binding == Binding.forDispatch key dispatch)
  return ⟨receipt.outputPath, receipt.worker⟩

/-- Only the union of advertised systems affects a pre-launch refusal.
Worker order, duplicate advertisements, capacities and placement can vary. -/
public def support (workers : Array JobsetDispatch.Worker) : List String :=
  ((workers.toList.flatMap fun w => w.systems.toList).distinct).mergeSort (· ≤ ·)

private structure Policy where
  directSharedEvidence : Nat
  originStore : String
  storeDir : String
  supportedSystems : Option (List String)
  deriving DecidableEq, FromJson, ToJson

private def Policy.read (bytes : ByteArray) : Option Policy := do
  let text ← String.fromUTF8? bytes
  (Json.parse text >>= fromJson?).toOption

/-- Pin the refusal policy together with the original store selection.
No pool and a configured pool have distinct encodings. Version one omitted
support and cannot authorize new decisions under this policy. -/
public def binding (config : Config) : Except String ByteArray := do
  let policy : Policy := ⟨2, config.tools.store, config.tools.storeDir.toString, config.workers.map support⟩
  let bytes := (toJson policy).compress.toUTF8
  unless Policy.read bytes = some policy do throw "invalid direct shared policy encoding"
  return bytes

private structure ReservedPolicy where
  reservedPublication : Nat
  destination : String
  direct : String
  deriving FromJson, ToJson

public def ReservedPolicy.read (bytes : ByteArray) : Option (Nat × ByteArray × ByteArray) := do
  let text ← String.fromUTF8? bytes
  let policy : ReservedPolicy ← (Json.parse text >>= fromJson?).toOption
  return (policy.reservedPublication, policy.destination.toUTF8, policy.direct.toUTF8)

/-- Incorporate the exact destination and the same direct refusal policy as a
shared result. Legacy destination bytes alone do not specify that policy. -/
public def reservedBinding (config : Config) (destination : ByteArray) : Except String ByteArray := do
  let direct ← binding config
  let some target := String.fromUTF8? destination | throw "invalid publication destination encoding"
  let some source := String.fromUTF8? direct | throw "invalid direct shared policy encoding"
  let policy : ReservedPolicy := ⟨1, target, source⟩
  let bytes := (toJson policy).compress.toUTF8
  unless ReservedPolicy.read bytes = some (1, destination, direct) do
    throw "invalid reserved publication policy encoding"
  return bytes

/-- Commit the selected path and actual worker scope from a checked result
together with the terminal success of this exact held grant. -/
public def complete (lease : Lease) (origin : String) (ordinal : Nat) (admission : Admission)
    (observed : ObservedRealization admission) : IO Bool := do
  let expected := Publication.describe origin ordinal admission
  unless expected.encode == lease.dispatch.descriptor do
    throw (IO.userError "the realized result belongs to different reserved work")
  let receipt : Receipt := ⟨Binding.forDispatch lease.key lease.dispatch, observed.bundle.client.store,
    observed.result.path, observed.result.worker⟩
  lease.complete (.succeeded (toJson receipt).compress.toUTF8)

/-- Read historical status and its original worker and output observation.
Replay requires the exact winning grant and receipt binding. -/
public def observe (pool : Pool) (key : Key) (expected : PublicationDispatch.Description) :
    IO (Observation × Option Realized) := do
  let history ← pool.read key
  let status := history.status
  let .terminal (.succeeded receipt) := history | return (status, none)
  let some dispatch ← pool.terminalDispatch key expected.encode | return (status, none)
  return (status, Receipt.read key dispatch receipt)

/-- Reconcile a lost terminal or release reply from the exact committed
decision. An ongoing call without its terminal receipt supplies no evidence
for releasing a held slot. -/
public def recover (pool : Pool) (key : Key) (expected : PublicationDispatch.Description) : IO Bool :=
  pool.recoverCompleted key expected.encode fun dispatch => do
    let some winner ← pool.terminalDispatch key expected.encode | return none
    unless winner == dispatch do return none
    match ← pool.read key with
    | .terminal (.succeeded receipt) =>
      return if (Receipt.read key dispatch receipt).isSome then some (.succeeded receipt) else none
    | .terminal .failed => return some .failed
    | _ => return none

end Hydra.Web.Jobsets.SharedResult
