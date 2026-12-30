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
@[expose] public def Work.names (work : Work) : List String := work.outputs.map Prod.fst

private def tag := "hydra-realization:2:"

/-- In a strictly ordered demand the row itself supplies the exact singleton
lookup, including a floating declaration. No name index is needed to encode. -/
private theorem Work.unique {work : Work} (ordered : Outputs.ordered work.names)
    {row : String × Option String} (member : row ∈ work.outputs) :
    Outputs.named work.job.outputs row.1 = [row.2] := by
  have once := List.count_eq_one_of_mem ((Outputs.ordered_iff _).mp ordered).2.nodup
    (List.mem_map_of_mem (f := Prod.fst) member)
  simp only [names, List.count_eq_length_filter, List.filter_map, Function.comp_def,
    List.length_map] at once
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp once
  have eq : row = x := List.eq_of_mem_singleton (by rw [← hx]; exact List.mem_filter.mpr ⟨member, by simp⟩)
  rw [Outputs.named, Array.toList_filter, job, List.toList_toArray, hx, ← eq]; rfl

/-- A unique order for the immutable descriptor, terminal rows and command.
Reject selectors, unrootable names and malformed addresses before admission. -/
private def canonical (work : Work) : Except String { _text : String // Outputs.ordered work.names } := do
  let text := tag ++ (toJson work).compress
  if ok : text.utf8ByteSize ≤ 8192 && Outputs.ordered work.names &&
      (Nix.pathName? "/nix/store" work.derivation).isSome then
    have ordered : Outputs.ordered work.names := by
      simp only [Bool.and_eq_true] at ok; exact ok.1.2
    let job := work.job
    for ⟨(name, literal), mem⟩ in work.outputs.attach do
      unless name.toList.all Nix.isNameChar &&
          literal.all (fun path => (Nix.pathName? "/nix/store" path).isSome) do
        throw "invalid local output name or path"
      discard <| DerivationEvidence.request "/nix/store" job name
        (Thunk.pure ⟨[literal], (work.unique ordered mem).symm⟩)
    return ⟨text, ordered⟩
  throw "expected one local derivation and a sorted nonempty selection"

public def encode (work : Work) : Except String String := Subtype.val <$> canonical work

/-- Keep the order witness, not a second copy of the names or a lookup table. -/
public structure Demand extends Work where
  ordered : Outputs.ordered toWork.names

/-- Reject legacy, malformed and noncanonical launch descriptions. -/
public def decode (text : String) : Except String Demand := do
  unless text.startsWith tag && text.utf8ByteSize ≤ 8192 do throw "expected a joint local demand"
  let work : Work ← (Json.parse (text.drop tag.length).toString).bind fromJson?
  let checked ← canonical work
  unless checked.val == text do throw "noncanonical joint local demand"
  return ⟨work, checked.property⟩

/-- Durable terminal row. Repeated paths retain separate names. -/
public structure Row where
  name : String
  path : String
  narHash : String
  narSize : Nat
  deriving DecidableEq, FromJson, ToJson

/-- The compact reference is compared to the independently expected ledger,
boundary and complete dispatch, including the exact versioned descriptor. -/
public structure Subject extends handle : Control.DispatchHandle where
  ledger : String × String
  boundary : String
  deriving DecidableEq, FromJson, ToJson

/-- Interpret compact completion bytes for the expected original dispatch. -/
public def readReference (owner : Subject) (bytes : ByteArray) : Option (List Row) := do
  let text ← String.fromUTF8? bytes
  let (supplied, entries) ← ((Json.parse text).bind (fromJson? (α := Subject × List Row))).toOption
  guard (supplied = owner ∧ (toJson (owner, entries)).compress = text)
  let work ← (decode owner.descriptor).toOption
  guard (entries.all₂ (fun row output => row.name == output.1 && !row.narHash.isEmpty &&
    (Nix.pathName? "/nix/store" row.path).isSome && output.2.all (· == row.path)) work.outputs)
  return entries

open Hydra.Protocol.WorkerControl.Joint (Request)

public def operation (q : Request ByteArray) : String :=
  s!"joint-{q.route.history}-{q.handle.key.request}-{q.handle.key.generation}"

public def valid (q : Request ByteArray) (bytes : ByteArray) : Bool :=
  (readReference ⟨q.handle, ("hydra_reserved_evidenced", q.route.history), q.route.boundary⟩ bytes).isSome

/-- The authenticated worker verifies the actual immutable binding and
attachment. The caller verifies the operation and registry independently. -/
public def retained (destination directory : String) (q : Request ByteArray)
    (_ : ByteArray) (bytes : ByteArray) : Bool := Id.run do
  let .ok h := Retention.Handle.decodeReference bytes | return false
  return h.reference == bytes && h.key == operation q && h.destination == destination &&
    h.directory == directory

end Hydra.Agent.NixExecutionBoundary.NamedDemand
