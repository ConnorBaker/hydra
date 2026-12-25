module

public import HydraStore.NamedReceipt
public import HydraStore.NamedReceipt.Probe
public import HydraStoreApi.NamedReceipt.Report
public import HydraStore.NamedReceipt.Handoff
public import HydraSessions.ReceiptHandoff
import all HydraStoreApi.NamedReceipt
import all HydraStoreApi.NamedReceipt.Handoff
import all HydraStore.NamedReceipt
import all HydraStore.NamedReceipt.Handoff
import all HydraStore.NamedReceipt.Probe
import all HydraStore.Retention
import all HydraSessions.ReceiptHandoff
public import HydraFoundationProof.WP

/-! Laws for confirmed named-receipt observations, staging probes, and receipt handoff. -/

namespace Hydra.Store.NamedReceipt

open PublicationEvidence
open Hydra.WP Std.WP

/-- The destination reports the worker's metadata at every address. -/
public theorem ConfirmedRoots.metadata_eq {claim : ClaimRoots} (result : ConfirmedRoots claim)
    (address : String) :
    claim.table[address]? = result.retained.observation.table[address]? :=
  sameMetadata_lookup result.exactMetadata

/-- The destination reports the worker's metadata at every address. -/
public theorem Confirmed.metadata_eq {claim : Claim} (result : Confirmed claim) (address : String) :
    claim.table[address]? = result.retained.observation.table[address]? :=
  result.toRoots.metadata_eq address

namespace Receiver

open Retention

section
set_option experimental.vcgen true

/-- A successful probe requests staging only when no reference was
supplied. Every positive report encodes the actual result of observe,
using precisely the caller's reference when known. -/
public theorem probe_returns {claim : Claim} {registry : Registry} {known : Option String}
    {s t : World} {reply}
    (ok : probe claim registry known s = .ok reply t) :
    (reply = none ∧ known = none) ∨
      ∃ ref u result report, known.all (· == ref) = true ∧
        observe claim registry ref u = .ok result t ∧
        encode result.retained = .ok report ∧ reply = some report := by
  apply Triple.of_ok ok
  unfold probe
  vcgen
  all_goals grind

end

end Receiver

namespace Handoff

open Hydra.Protocol ReceiptHandoff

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
public def requestRoots (claim : ClaimRoots) (registry : Retention.Registry)
    (expected : Option ByteArray) : Request Subject ByteArray :=
  ⟨⟨claim.key, claim.destination, registry.directory.toString, claim.roots,
    (fun path => claim.table[path]?)⟩, expected⟩

/-- Ask to receive the selected closure or observe its known binding. -/
public def request (claim : Claim) (registry : Retention.Registry) (expected : Option ByteArray) :
    Request Subject ByteArray :=
  requestRoots claim.toRoots registry expected

/-- Read every acknowledged field from the actual receiving handle and observation. -/
public def answerRoots {claim : ClaimRoots} (result : ConfirmedRoots claim) :
    Ack Subject ByteArray String :=
  let handle := result.retained.handle
  let live := result.retained.observation
  ⟨⟨handle.key, handle.destination, handle.directory, live.roots, (fun path => live.table[path]?)⟩,
    handle.reference, live.scope.observation⟩

/-- Read every acknowledged field from the actual receiving handle and observation. -/
public def answer {claim : Claim} (result : Confirmed claim) : Ack Subject ByteArray String :=
  answerRoots result.toRoots

variable {claim : Claim} {claimRoots : ClaimRoots} {registry : Retention.Registry}
  {expected : Option ByteArray} {result : Confirmed claim} {resultRoots : ConfirmedRoots claimRoots}
  {s t : World}

section
set_option experimental.vcgen true

private theorem checkedRoots_ok {action : IO (ConfirmedRoots claimRoots)}
    (h : checkedRoots registry expected action s = .ok resultRoots t) :
    Accepts (requestRoots claimRoots registry expected) (answerRoots resultRoots) := by
  apply Triple.of_ok h; unfold checkedRoots; vcgen; subst_vars; rename_i _ guard
  obtain ⟨directory, ref⟩ := guard
  dsimp only [handle] at directory
  refine ⟨?_, fun r present => ?_⟩
  · simp only [requestRoots, answerRoots, result.key, result.destination, directory,
      result.roots, funext result.metadata_eq]
  · change expected = some r at present; subst expected
    exact (eq_of_beq ref).symm

end

section
set_option experimental.vcgen true

private theorem checked_ok {action : IO (Confirmed claim)}
    (h : checked registry expected action s = .ok result t) :
    Accepts (request claim registry expected) (answer result) := by
  apply Triple.of_ok h; unfold checked; vcgen; subst_vars; rename_i _ guard
  obtain ⟨directory, ref⟩ := guard
  dsimp only [handle] at directory
  refine ⟨?_, fun r present => ?_⟩
  · simp only [request, requestRoots, answer, answerRoots, Confirmed.toRoots, result.key,
      result.destination, directory, result.roots, Claim.toRoots_key, Claim.toRoots_destination,
      Claim.toRoots_roots, Claim.toRoots_table, funext result.metadata_eq]
  · change expected = some r at present; subst expected
    exact (eq_of_beq ref).symm

end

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
public theorem receiveRoots_returns {origin : Nix.Client}
    (h : receiveRoots claimRoots registry origin s = .ok resultRoots t) :
    Corresponds (requestRoots claimRoots registry none) (answerRoots resultRoots) := by
  unfold receiveRoots at h
  exact corresponds (checkedRoots_ok h)

/-- The actual receive call can return a confirmation only for this
subject in the caller-selected registry, including on a recovered hit. -/
public theorem receive_returns {origin : Nix.Client}
    (h : receive claim registry origin s = .ok result t) :
    Corresponds (request claim registry none) (answer result) := by
  unfold receive at h
  rw [← bind_pure_comp] at h
  obtain ⟨inner, _, hrun, hpure⟩ := EIO.bind_ok h
  obtain ⟨rfl, _⟩ := EIO.pure_ok hpure
  simpa [request, answer, Confirmed.toRoots, Confirmed.ofRoots] using receiveRoots_returns hrun

/-- Observation also returns exactly the independently selected reference. -/
private theorem observeRoots_returns {reference : String}
    (h : observeRoots claimRoots registry reference s = .ok resultRoots t) :
    Corresponds (requestRoots claimRoots registry (some reference.toUTF8)) (answerRoots resultRoots) ∧
      resultRoots.retained.handle.reference = reference.toUTF8 := by
  unfold observeRoots at h
  have ok := checkedRoots_ok h
  exact ⟨corresponds ok, ok.2 _ rfl⟩

/-- Observation also returns exactly the independently selected reference. -/
private theorem observe_returns {reference : String}
    (h : observe claim registry reference s = .ok result t) :
    Corresponds (request claim registry (some reference.toUTF8)) (answer result) ∧
      result.retained.handle.reference = reference.toUTF8 := by
  unfold observe at h
  have ok := checked_ok h
  exact ⟨corresponds ok, ok.2 _ rfl⟩

variable {json : Lean.Json}

/-- The caller's view of the saved reply, using the checked worker table. -/
public def Saved.ack (saved : Saved claim registry json) : Ack Subject ByteArray String :=
  ⟨⟨saved.handle.key, saved.handle.destination, saved.handle.directory, #[claim.root],
    (fun path => claim.table[path]?)⟩, saved.handle.reference, saved.tag⟩

/-- Checking admits a possible first exchange without establishing its occurrence. -/
public theorem Saved.corresponds (saved : Saved claim registry json) :
    Corresponds (request claim registry none) saved.ack := by
  apply Handoff.corresponds
  simp [Accepts, request, requestRoots, ack, saved.bound.1, saved.bound.2.1, saved.bound.2.2.1]

section
set_option experimental.vcgen true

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
  | error msg =>
    rw [ok] at h
    exact Triple.of_ok h (by vcgen)
  | ok saved =>
    rw [ok] at h
    have obs := observe_returns (reference := saved.reference) (claim := claim)
      (registry := registry) (s := s) (t := t) (result := result) h
    have eq : saved.ack.reference = saved.reference.toUTF8 := saved.canonical
    exact ⟨saved, rfl, saved.corresponds, by rw [eq]; exact obs.1, obs.2.trans eq.symm⟩

end

end Handoff

end Hydra.Store.NamedReceipt
