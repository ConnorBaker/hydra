module

public import HydraNixApi.DerivationEvidence
public import HydraWorker.Protocol.WorkerControl.Joint
import HydraStoreApi.Retention.Handle
import HydraNixApi.Nix.Path

/-! Pure local realization descriptor and receipt checks shared by the
scheduler and worker. No manager or store operations are required. -/

namespace Hydra.Agent.NixExecutionBoundary.NamedDemand

open Lean Hydra.Store Hydra.Evaluator Hydra.Completion

/-- A literal path is a constraint even when the derivation declares a floating output. -/
public structure Work where
  derivation : String
  outputs : List (String × Option String)
  deriving DecidableEq, FromJson, ToJson

public def Work.job (work : Work) : Iets.Job := ⟨work.derivation, work.outputs.toArray⟩
public def Work.names (work : Work) : List String := work.outputs.map Prod.fst

private def tag := "hydra-realization:2:"

/-- A unique order for the immutable descriptor, terminal rows and command.
Reject selectors, unrootable names and malformed addresses before admission. -/
public def encode (work : Work) : Except String String := do
  let text := tag ++ (toJson work).compress
  unless text.utf8ByteSize ≤ 8192 && !work.names.isEmpty &&
      decide (work.names.Pairwise (· < ·)) &&
      (Nix.pathName? "/nix/store" work.derivation).isSome do
    throw "expected one local derivation and a sorted nonempty selection"
  for (name, literal) in work.outputs do
    unless name.toList.all (fun c => c.isAlphanum || "+-._?=".contains c) &&
        literal.all (fun path => (Nix.pathName? "/nix/store" path).isSome) do
      throw "invalid local output name or path"
    discard <| DerivationEvidence.request "/nix/store" work.job name
  return text

/-- Reject legacy, malformed and noncanonical launch descriptions. -/
public def decode (text : String) : Except String Work := do
  unless text.startsWith tag && text.utf8ByteSize ≤ 8192 do throw "expected a joint local demand"
  let work : Work ← (Json.parse (text.drop tag.length).toString).bind fromJson?
  unless (← encode work) == text do throw "noncanonical joint local demand"
  return work

/-- Durable terminal row. Repeated paths retain separate names. -/
public structure Row where
  name : String
  path : String
  narHash : String
  narSize : Nat
  deriving DecidableEq, FromJson, ToJson

/-- The compact reference is compared to the independently expected ledger,
boundary and complete dispatch, including the exact versioned descriptor. -/
public structure Subject where
  ledger : String × String
  boundary : String
  request : UInt64
  generation : UInt64
  operation : UInt64
  claimant : UInt64
  assignment : Authorized.Assignment
  descriptor : String
  deriving DecidableEq, FromJson, ToJson

public def subject (ledger : String × String) (boundary : String) (h : Control.DispatchHandle) : Subject :=
  ⟨ledger, boundary, h.key.request, h.key.generation, h.dispatch.operation, h.dispatch.claimant,
    h.dispatch.assignment, h.dispatch.descriptor⟩

/-- Interpret compact completion bytes for the expected original dispatch. -/
public def readReference (owner : Subject) (bytes : ByteArray) : Option (List Row) := do
  let text ← String.fromUTF8? bytes
  let (supplied, entries) ← ((Json.parse text).bind (fromJson? (α := Subject × List Row))).toOption
  guard (supplied = owner ∧ (toJson (owner, entries)).compress = text)
  let work ← (decode owner.descriptor).toOption
  guard (entries.map Row.name = work.names)
  guard (entries.all fun row => !row.narHash.isEmpty &&
    (Nix.pathName? "/nix/store" row.path).isSome && Outputs.agrees work.job.outputs row.name row.path)
  return entries

open Hydra.Protocol.WorkerControl.Joint (Request)

public def operation (q : Request ByteArray) : String :=
  s!"joint-{q.route.history}-{q.handle.key.request}-{q.handle.key.generation}"

public def valid (q : Request ByteArray) (bytes : ByteArray) : Bool :=
  (readReference (subject ("hydra_reserved_evidenced", q.route.history)
    q.route.boundary q.handle) bytes).isSome

/-- The authenticated worker verifies the actual immutable binding and
attachment. The caller verifies the operation and registry independently. -/
public def retained (destination directory : String) (q : Request ByteArray)
    (_ : ByteArray) (bytes : ByteArray) : Bool := Id.run do
  let .ok h := Retention.Handle.decodeReference bytes | return false
  return h.reference == bytes && h.key == operation q && h.destination == destination &&
    h.directory == directory

end Hydra.Agent.NixExecutionBoundary.NamedDemand
