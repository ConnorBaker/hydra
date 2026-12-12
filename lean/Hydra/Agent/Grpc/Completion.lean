module

public import Hydra.Agent.ExecutionAuthority.Completion
public import Hydra.Agent.ExecutionAuthority.CompletionHistory
public import Hydra.Agent.NativeResult
import all Hydra.Agent.ExecutionAuthority.Observation
import all Hydra.Agent.NativeResult
import all Hydra.Store.PublicationEvidence
import all Init.System.ST
import all Init.System.IO

/-! The native completion adapter either reads a matching historical
receipt or captures evidence from a new observation. Only the latter
branch calls the worker's resolution authority. -/

namespace Hydra.Agent.Grpc.Completion

open Hydra.Agent.ExecutionAuthority Hydra.Completion
open Hydra.Agent.Control (DispatchHandle Evidence)
open Hydra.Agent.ExecutionAuthority.Worker (bind_ok)

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Native" => Worker UInt64 UInt64 String Store.Realization.Bundle
  (Evidenced.Decision ByteArray)

variable {worker : Native} {handle : DispatchHandle} {echo : Evidence}
    {nix : System.FilePath} {s t : Token}

/-- Historical success fixes the exact encoded reference, including the
whole original handle and the NAR identity. -/
public theorem read_encode {bytes : ByteArray} {receipt : NativeResult.Receipt handle}
    (read : NativeResult.read handle bytes = some receipt) :
    receipt.encode = bytes := by
  unfold NativeResult.read at read
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at read
  obtain ⟨text, utf, encoded, _, accepted⟩ := read
  split at accepted
  · split at accepted
    · rename_i checks _
      simp only [Bool.and_eq_true, beq_iff_eq] at checks
      rcases encoded with ⟨version, binding, result⟩
      rcases checks with ⟨⟨rfl, rfl⟩, repr⟩
      cases accepted
      unfold NativeResult.Receipt.encode
      rw [repr]
      unfold String.fromUTF8? at utf
      split at utf <;> cases utf
      rfl
    · cases accepted
  · cases accepted

private theorem captured_path {client : Store.Nix.Client} {scope : Store.PublicationEvidence.Scope}
    {path : String} {root : Store.PublicationEvidence.Artifact}
    {capture : Store.PublicationEvidence.Receipt}
    (h : Store.PublicationEvidence.captureAt nix client scope path s = .ok (root, capture) t) :
    root.path = path := by
  unfold Store.PublicationEvidence.captureAt at h
  obtain ⟨table, _, _, rest⟩ := bind_ok h
  cases found : Store.PublicationEvidence.resolve table path with
  | none => rw [found] at rest; cases rest
  | some artifact =>
    rw [found] at rest
    obtain ⟨_, _, _, ret⟩ := bind_ok rest
    cases ret
    exact Store.PublicationEvidence.resolve_path found

/-- A successful capture checks the bundle's sole output against the
echo and binds the receipt to that address. Physical store coherence
and availability are separate obligations. -/
public theorem capture_echo {bundle : Store.Realization.Bundle}
    {receipt : NativeResult.Receipt handle}
    (checked : NativeResult.capture nix handle echo bundle s = .ok (some receipt) t) :
    NativeResult.evidenceOf bundle = some echo ∧ receipt.result.evidence = echo := by
  unfold NativeResult.capture at checked
  split at checked
  · rename_i expected
    obtain ⟨⟨root, proof⟩, _, captured, rest⟩ := bind_ok checked
    simp only at rest
    split at rest
    · cases rest
      exact ⟨expected, by simp [NativeResult.Result.evidence, captured_path captured]⟩
    · cases rest
  · cases checked

/-- The precise observation, capture and guarded proposal in the fresh
branch. The observed success may itself be recovered by the worker. -/
@[expose] public def Fresh (worker : Native) (nix : System.FilePath) (handle : DispatchHandle)
    (echo : Evidence) (receipt : NativeResult.Receipt handle) (result : Authorized.ResolveResult)
    (s t : Token) : Prop :=
  ∃ phase bundle u v,
    worker.observe handle s = .ok (some ⟨phase, some (.ok bundle)⟩) u ∧
    (∃ rows, worker.CacheRead s rows ∧ (handle, phase) ∈ rows) ∧
    NativeResult.evidenceOf bundle = some echo ∧
    NativeResult.capture nix handle echo bundle u = .ok (some receipt) v ∧
    worker.Guard handle (.succeeded receipt.encode) result v t

/-- The initial read either supplied the whole checked receipt on replay,
or control reached the fresh branch. Even this latter branch can replay
a concurrent decision. -/
@[expose] public def Source (worker : Native) (read : Key → IO (Evidenced.Observation ByteArray))
    (nix : System.FilePath) (handle : DispatchHandle) (echo : Evidence)
    (result : Authorized.ResolveResult) (s t : Token) : Prop :=
  ∃ receipt : NativeResult.Receipt handle, receipt.result.evidence = echo ∧
    ((result = .alreadyCommitted ∧
      read handle.key s = .ok (.terminal (.succeeded receipt.encode)) t ∧
      NativeResult.read handle receipt.encode = some receipt) ∨
    ∃ history u, read handle.key s = .ok history u ∧
      (history = .unknown ∨ history = .pending ∨ history = .terminal .cancelled) ∧
      Fresh worker nix handle echo receipt result u t)

/-- A proposal from the adapter's specific classifier has a successful
capture for the submitted evidence. An arbitrary policy need not check it. -/
public theorem fresh_proposal {decision : Evidenced.Decision ByteArray}
    {result : Authorized.ResolveResult}
    (returned : worker.complete handle (fun reply => do
      let .ok bundle := reply | return none
      let receipt ← NativeResult.capture nix handle echo bundle
      return receipt.map fun attested => .succeeded attested.encode) s =
        .ok (.proposed decision (.ok result)) t) :
    ∃ receipt : NativeResult.Receipt handle, receipt.result.evidence = echo ∧
      decision = .succeeded receipt.encode ∧ Fresh worker nix handle echo receipt result s t := by
  obtain ⟨⟨phase, localReply⟩, reply, u, v, obs, cached, matched, classifier, guard⟩ :=
    Worker.complete_proposed returned
  change localReply = some reply at matched
  subst localReply
  cases reply with
  | error => cases classifier
  | ok bundle =>
    obtain ⟨receipt, w, checked, ret⟩ := bind_ok classifier
    cases receipt with
    | none => cases ret
    | some receipt =>
      cases ret
      obtain ⟨named, same⟩ := capture_echo checked
      exact ⟨receipt, same, rfl, phase, bundle, u, v, obs, cached, named, checked, guard⟩

open CompletionHistory

/-- The observed read and the installed guard are interpreted at points
whose decision histories extend to one common cut. A storage adapter must
establish these operation equations, including correlation with this call.
Resolving under a supplied assignment does not authenticate arbitrary bytes
placed there by other writers. -/
@[expose] public def Aligned (worker : Native) (read : Key → IO (Evidenced.Observation ByteArray))
    (nix : System.FilePath) (handle : DispatchHandle) (echo : Evidence)
    (result : Authorized.ResolveResult) (s t : Token) (cut : Ledger) : Prop :=
  (∀ bytes, read handle.key s = .ok (.terminal (.succeeded bytes)) t →
    ∃ atRead : Ledger, atRead.read handle.key = .terminal (.succeeded bytes) ∧
      Relation.ReflTransGen Step atRead cut) ∧
  ∃ authority, worker.UsesExecution authority ∧
    ∀ history u phase bundle v (receipt : NativeResult.Receipt handle) w,
      read handle.key s = .ok history u →
      (history = .unknown ∨ history = .pending ∨ history = .terminal .cancelled) →
      worker.observe handle u = .ok (some ⟨phase, some (.ok bundle)⟩) v →
      NativeResult.capture nix handle echo bundle v = .ok (some receipt) w →
      authority.resolve handle.key handle.dispatch.claimant handle.dispatch.assignment
        (.succeeded receipt.encode) w = .ok result t →
      ∃ before : Ledger,
        let resolved := before.resolve handle.key handle.dispatch.claimant handle.dispatch.assignment
          (.succeeded receipt.encode)
        resolved.1 = result ∧ Relation.ReflTransGen Step resolved.2 cut

/-- A positive evidenced reply agrees byte for byte with the original
successful commit in that history, including on a lost-reply retry. A
historical read identifies the receipt's subject. Identifying its author
also requires a rule binding every writer to its own grant. -/
public theorem Source.agrees_with_commit
    {read : Key → IO (Evidenced.Observation ByteArray)} {result : Authorized.ResolveResult}
    {first cut : Ledger} {claimant : UInt64} {assignment : Authorized.Assignment} {bytes : ByteArray}
    (source : Source worker read nix handle echo result s t)
    (positive : result = .committed ∨ result = .alreadyCommitted)
    (aligned : Aligned worker read nix handle echo result s t cut)
    (committed : (first.resolve handle.key claimant assignment (.succeeded bytes)).1 = .committed)
    (later : Relation.ReflTransGen Step
      (first.resolve handle.key claimant assignment (.succeeded bytes)).2 cut) :
    ∃ receipt : NativeResult.Receipt handle, receipt.result.evidence = echo ∧ receipt.encode = bytes := by
  obtain ⟨receipt, echoEq, branch⟩ := source
  refine ⟨receipt, echoEq, ?_⟩
  have original := retained later (positive_read (.inl committed))
  have same : cut.read handle.key = .terminal (.succeeded receipt.encode) := by
    rcases branch with ⟨_, historical, _⟩ | ⟨_, _, seen, branch, fresh⟩
    · obtain ⟨_, recorded, suffix⟩ := aligned.1 _ historical
      exact retained suffix recorded
    · obtain ⟨_, _, _, _, obs, _, _, captured, guard⟩ := fresh
      obtain ⟨authority, uses, project⟩ := aligned.2
      obtain ⟨_, returned, suffix⟩ := project _ _ _ _ _ _ _ seen branch obs captured
        (guard.call uses)
      exact retained suffix (positive_read (returned.symm ▸ positive))
  rw [original] at same
  exact (Evidenced.Decision.succeeded.inj (Evidenced.Observation.terminal.inj same)).symm

end Hydra.Agent.Grpc.Completion
