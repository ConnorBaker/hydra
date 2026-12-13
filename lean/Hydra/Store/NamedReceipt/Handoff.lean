module

public import Hydra.Store.NamedReceipt
public import Hydra.Protocol.ReceiptHandoff
import all Hydra.Store.NamedReceipt
import all Hydra.Protocol.ReceiptHandoff
import all Init.System.ST
import all Init.System.IO

/-! Successful return values of the receiver's two Lean operations.
The deployment selects the receiver and authenticates the worker report.
A local directory and a worker reference alone do not identify a host.
The source key identifies a history, request and generation. The caller
attributes the report to an output name, assignment and transport attempt.
This covers the Lean calls, before printing or delivering a response. -/

namespace Hydra.Store.NamedReceipt.Handoff

open Hydra.Protocol ReceiptHandoff PublicationEvidence

/-- The source operation and complete selected closure in one receiving scope. -/
public structure Subject where
  /-- The selected operation derived from the named key. -/
  key : String
  /-- The logical name including the worker reference. -/
  destination : String
  /-- The local registry directory at the designated receiver. -/
  directory : String
  /-- Exact selected artifacts. -/
  roots : Array Artifact
  /-- Every address, NAR identity and direct reference. -/
  lookup : String → Option Metadata

/-- Ask to receive the selected closure or observe its known binding. -/
public def request (claim : Claim) (registry : Retention.Registry) (expected : Option ByteArray) :
    Request Subject ByteArray :=
  ⟨⟨claim.key, claim.destination, registry.directory.toString, #[claim.root], (fun path => claim.table[path]?)⟩,
    expected⟩

/-- Read every acknowledged field from the actual receiving handle and observation. -/
public def answer {claim : Claim} (result : Confirmed claim) : Ack Subject ByteArray String :=
  let handle := result.retained.handle
  let live := result.retained.observation
  ⟨⟨handle.key, handle.destination, handle.directory, live.roots, (fun path => live.table[path]?)⟩,
    handle.reference, live.scope.observation⟩

local notation "World" => ST.Internal.Void IO.RealWorld
variable {claim : Claim} {registry : Retention.Registry} {expected : Option ByteArray}
  {result : Confirmed claim} {s t : World}

private theorem checked_ok {action : IO (Confirmed claim)}
    (h : checked registry expected action s = .ok result t) :
    Accepts (request claim registry expected) (answer result) := by
  unfold checked at h
  change EST.bind action _ s = _ at h
  unfold EST.bind at h
  cases ran : action s with
  | error e u => simp [ran] at h
  | ok a u =>
    simp only [ran] at h
    split at h
    · rename_i guard
      change EST.Out.ok a u = EST.Out.ok result t at h
      obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj h
      obtain ⟨directory, ref⟩ := guard
      have rows : (fun path => claim.table[path]?) = (fun path => a.retained.observation.table[path]?) :=
        funext a.metadata_eq
      unfold Accepts
      constructor
      · simp only [request, answer, a.key, a.destination, directory, a.roots, rows]
      · intro r present
        change expected = some r at present
        rw [present] at ref
        exact (eq_of_beq ref).symm
    · change EST.Out.error _ u = EST.Out.ok result t at h
      cases h

/-- The returned acknowledgement is possible on the projected network.
The fixed caller's two turns accept it with the same original request. -/
public def Corresponds (q : Request Subject ByteArray) (a : Ack Subject ByteArray String) : Prop :=
  Delivered q a ∧
  (RequestReply.caller q Accepts).MTr .ready [.request q, .response a] (.accepted a)

private theorem corresponds {q : Request Subject ByteArray} {a : Ack Subject ByteArray String}
    (accepted : Accepts q a) : Corresponds q a :=
  ⟨delivered_iff.mpr accepted, RequestReply.response_trace accepted⟩

/-- The actual receive call can return a confirmation only for this
subject in the caller-selected registry, including on a recovered hit. -/
public theorem receive_returns {origin : Nix.Client}
    (h : receive claim registry origin s = .ok result t) :
    Corresponds (request claim registry none) (answer result) := by
  unfold receive at h
  exact corresponds (checked_ok h)

/-- Observation also returns exactly the independently selected reference. -/
public theorem observe_returns {reference : String}
    (h : observe claim registry reference s = .ok result t) :
    Corresponds (request claim registry (some reference.toUTF8)) (answer result) ∧
      result.retained.handle.reference = reference.toUTF8 := by
  unfold observe at h
  have ok := checked_ok h
  exact ⟨corresponds ok, ok.2 _ rfl⟩

/-- Even for an identical NAR and receiving directory, an acknowledgement
from a different worker reference cannot answer this request. -/
public theorem other_source {other : Claim} (wrong : other.reference ≠ claim.reference)
    (foreign : Confirmed other) :
    ¬ Delivered (request claim registry expected) (answer foreign) := by
  intro delivered
  have bound := congrArg Subject.destination (delivered_iff.mp delivered).1
  change foreign.retained.handle.destination = claim.destination at bound
  rw [foreign.destination] at bound
  exact wrong (by simpa only [Claim.destination, String.append_right_inj] using bound)

/-- Exact receiving report shape for the selected worker evidence. -/
public def matchesReport (claim : Claim) (json : Lean.Json) (reference tag : String) : Bool :=
  !tag.isEmpty && json == report reference tag #[claim.root] claim.table

/-- A saved reply fixes the next observation's reference. This is
historical correlation only. It confers no current retention guarantee. -/
public structure Bound (claim : Claim) (directory destination : String) (json : Lean.Json) where
  private mk ::
  /-- Original receiving reference. -/
  reference : String
  /-- Earlier observation tag. -/
  tag : String
  /-- Decoded receiving operation. -/
  handle : Retention.Handle
  /-- The whole report matches the selected closure. -/
  wire : matchesReport claim json reference tag
  /-- The supplied reference is canonical. -/
  canonical : handle.reference = reference.toUTF8
  /-- The original operation and caller-selected registry agree. -/
  bound : handle.key = claim.key ∧ handle.destination = claim.destination ∧
    handle.directory = directory ∧ destination = claim.destination

/-- Validate a saved receiver report without querying a store. -/
public def checkBound (claim : Claim) (directory destination : String) (json : Lean.Json) :
    Except String (Bound claim directory destination json) := do
  let reference ← json.getObjValAs? String "reference"
  let tag ← json.getObjValAs? String "tag"
  let handle ← Retention.Handle.decodeReference reference.toUTF8
  if h : handle.reference = reference.toUTF8 ∧ handle.key = claim.key ∧
      handle.destination = claim.destination ∧ handle.directory = directory ∧
      destination = claim.destination then
    if wire : matchesReport claim json reference tag then
      return ⟨reference, tag, handle, wire, h.1, h.2⟩
    else throw "saved retention report mismatch"
  else throw "destination retention reference mismatch"

/-- The saved report for the configured local registry. -/
public abbrev Saved (claim : Claim) (registry : Retention.Registry) (json : Lean.Json) :=
  Bound claim registry.directory.toString registry.destination json

/-- Validate a saved report against the receiving registry configuration. -/
public def checkSaved (claim : Claim) (registry : Retention.Registry) (json : Lean.Json) :
    Except String (Saved claim registry json) :=
  checkBound claim registry.directory.toString registry.destination json

variable {json : Lean.Json}

/-- The caller's view of the saved reply, using the checked worker table. -/
public def Saved.ack (saved : Saved claim registry json) : Ack Subject ByteArray String :=
  ⟨⟨saved.handle.key, saved.handle.destination, saved.handle.directory, #[claim.root],
    (fun path => claim.table[path]?)⟩, saved.handle.reference, saved.tag⟩

/-- Checking admits a possible first exchange without establishing its occurrence. -/
public theorem Saved.corresponds (saved : Saved claim registry json) :
    Corresponds (request claim registry none) saved.ack := by
  apply Hydra.Store.NamedReceipt.Handoff.corresponds
  simp [Accepts, request, ack, saved.bound.1, saved.bound.2.1, saved.bound.2.2.1]

/-- Check the saved reply, then require a live observation at its exact
reference. Never install or repair a binding on this path. -/
public def recheck (claim : Claim) (registry : Retention.Registry) (json : Lean.Json) :
    IO (Confirmed claim) :=
  match checkSaved claim registry json with
  | .error msg => throw (IO.userError msg)
  | .ok saved => observe claim registry saved.reference

/-- A successful recheck connects both caller sessions with exactly
the same reference. Each observation has its own tag. -/
public theorem recheck_returns (h : recheck claim registry json s = .ok result t) :
    ∃ saved : Saved claim registry json,
      checkSaved claim registry json = .ok saved ∧
      Corresponds (request claim registry none) saved.ack ∧
      Corresponds (request claim registry (some saved.ack.reference)) (answer result) ∧
      (answer result).reference = saved.ack.reference := by
  unfold recheck at h
  cases ok : checkSaved claim registry json with
  | error msg => rw [ok] at h; contradiction
  | ok saved =>
    rw [ok] at h
    have obs := observe_returns (reference := saved.reference) (claim := claim)
      (registry := registry) (s := s) (t := t) (result := result) h
    have eq : saved.ack.reference = saved.reference.toUTF8 := saved.canonical
    exact ⟨saved, rfl, saved.corresponds, by rw [eq]; exact obs.1, obs.2.trans eq.symm⟩

end Hydra.Store.NamedReceipt.Handoff
