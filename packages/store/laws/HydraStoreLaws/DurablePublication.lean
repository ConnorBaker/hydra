module

public import HydraStore.DurablePublication
import all HydraStore.DurablePublication
import all HydraStore.PublicationEvidence
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-!
Formal laws for durable worker-side binary cache publication and cold recovery.
-/

namespace Hydra.Store.DurablePublication

open Hydra.Store.PublicationEvidence (Artifact Receipt checkClosure sameObservation closureSha256)

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- A successful durable publication validated the target's read selector,
observed a destination closure table matching the worker's exact captured
closure (including its SHA-256 digest), and checked closure completeness for
every selected root. -/
public theorem publish_checked {nix : System.FilePath} {originClient : Nix.Client}
    {origin : Receipt} {target : Target} {receipt : PublishedReceipt origin} {s t : Token}
    (ok : publish nix originClient origin target s = .ok receipt t) :
    target.policy.readSelector = .ok receipt.destinationSelector ∧
    sameObservation origin.table receipt.destinationTable = true ∧
    checkClosure receipt.destinationTable origin.roots = true ∧
    closureSha256 origin.table = closureSha256 receipt.destinationTable := by
  unfold publish at ok
  obtain ⟨⟨readSel, writeSel⟩, u₁, selOk, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨pub, u₂, _, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨_, u₃, _, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨⟨rawJson, remoteTable⟩, u₄, _, ok⟩ := EST.bind_ok.mp ok
  dsimp only at ok
  split at ok
  case isFalse => contradiction
  rename_i checked
  obtain ⟨_, u₅, _, ok⟩ := EST.bind_ok.mp ok
  cases ok
  unfold Target.selectors at selOk
  cases hRead : target.policy.readSelector with
  | error e =>
    simp [hRead, IO.ofExcept, bind, Except.bind] at selOk
    cases selOk
  | ok r =>
    simp only [hRead, bind, Except.bind] at selOk
    cases hWrite : target.policy.writeSelector target.signingKey with
    | error e =>
      simp [hWrite, IO.ofExcept] at selOk
      cases selOk
    | ok w =>
      simp only [hWrite, pure, Except.pure, IO.ofExcept] at selOk
      cases selOk
      exact ⟨rfl, checked.2, checked.1,
        PublishedReceipt.closureSha256_eq ⟨readSel, pub, remoteTable, checked.2, checked.1⟩⟩

/-- A successful cold recovery from a binary cache checked the recorded root
and optional closure digest against the remote advertisement, transferred the
closure into the receiving store, and locally verified the exact closure. -/
public theorem recover_checked {nix : System.FilePath} {cache destination : Nix.Client}
    {scope : PublicationEvidence.Scope} {root : Artifact}
    {expectedSha256 trustedKey : Option String} {received : Receipt} {s t : Token}
    (ok : recover nix cache destination scope root expectedSha256 trustedKey s = .ok received t) :
    received.roots = #[root] ∧
    expectedSha256.all (· == closureSha256 received.table) = true ∧
    ∀ {declared : Artifact → Set String} {resolution : String → Option Artifact}
      {accepted : Set Artifact},
      PublicationEvidence.Coherent received.table declared resolution accepted →
      AddressedClosure.usable declared resolution accepted {root} := by
  unfold recover at ok
  obtain ⟨⟨rawJson, remoteTable⟩, u₁, _, ok⟩ := EST.bind_ok.mp ok
  dsimp only at ok
  by_cases h1 : checkClosure remoteTable #[root] = true
  case neg =>
    rw [ite_eq_right h1] at ok
    obtain ⟨_, _, bad, _⟩ := EST.bind_ok.mp ok
    cases bad
  rw [ite_eq_left h1] at ok
  by_cases h2 : Option.all (fun x => x == closureSha256 remoteTable) expectedSha256 = true
  case neg =>
    rw [ite_eq_right h2] at ok
    obtain ⟨_, _, bad, _⟩ := EST.bind_ok.mp ok
    cases bad
  rw [ite_eq_left h2] at ok
  obtain ⟨_, u₂, _, ok⟩ := EST.bind_ok.mp ok
  have finish : ∀ {copyTrust : Array String} {u : Token},
      (do
        discard <| runNix nix
          (freshCacheArgs ++ copyTrust ++
            #["copy", "--from", cache.store, "--to", destination.store, "--", root.path])
        let received ← PublicationEvidence.capture nix destination scope #[root] (some remoteTable)
        unless expectedSha256.all (· == closureSha256 received.table) do
          throw (IO.userError "recovered local closure digest differs from the recorded worker receipt")
        return received) u = .ok received t →
      received.roots = #[root] ∧
      expectedSha256.all (· == closureSha256 received.table) = true ∧
      ∀ {declared : Artifact → Set String} {resolution : String → Option Artifact}
        {accepted : Set Artifact},
        PublicationEvidence.Coherent received.table declared resolution accepted →
        AddressedClosure.usable declared resolution accepted {root} := by
    intro copyTrust u h
    obtain ⟨_, u₃, _, h⟩ := EST.bind_ok.mp h
    obtain ⟨rec, u₄, cap, h⟩ := EST.bind_ok.mp h
    by_cases digestOk : Option.all (fun x => x == closureSha256 rec.table) expectedSha256 = true
    case neg =>
      rw [ite_eq_right digestOk] at h
      obtain ⟨_, _, bad, _⟩ := EST.bind_ok.mp h
      cases bad
    rw [ite_eq_left digestOk] at h
    cases h
    have rootsEq : received.roots = #[root] := by
      unfold PublicationEvidence.capture at cap
      obtain ⟨before, v₁, _, cap⟩ := EST.bind_ok.mp cap
      by_cases matchExp : Option.all (sameObservation before) (some remoteTable) = true
      case neg =>
        rw [ite_eq_right matchExp] at cap
        obtain ⟨_, _, bad, _⟩ := EST.bind_ok.mp cap
        cases bad
      rw [ite_eq_left matchExp] at cap
      dsimp only at cap
      unfold PublicationEvidence.verifyCaptured at cap
      split at cap
      case isFalse => cases cap
      obtain ⟨_, v₂, _, cap⟩ := EST.bind_ok.mp cap
      obtain ⟨after, v₃, _, cap⟩ := EST.bind_ok.mp cap
      by_cases stillSame : sameObservation (Option.getD (some remoteTable) before) after = true
      case neg =>
        rw [ite_eq_right stillSame] at cap
        obtain ⟨_, _, bad, _⟩ := EST.bind_ok.mp cap
        cases bad
      rw [ite_eq_left stillSame] at cap
      cases cap
      rfl
    refine ⟨rootsEq, digestOk, fun coherent => ?_⟩
    have hUsable := received.usable coherent
    have sameSet : {r | r ∈ received.roots} = ({root} : Set Artifact) := by
      apply Set.ext
      intro a
      change a ∈ received.roots ↔ a ∈ ({root} : Set Artifact)
      simp [rootsEq]
    exact sameSet ▸ hUsable
  cases trustedKey with
  | none =>
    obtain ⟨_, _, hPure, ok⟩ := EST.bind_ok.mp ok
    cases hPure
    exact finish ok
  | some pub =>
    dsimp only at ok
    by_cases hPub : validPublicKey pub = true
    case neg =>
      rw [ite_eq_right hPub] at ok
      obtain ⟨_, _, bad, _⟩ := EST.bind_ok.mp ok
      cases bad
    rw [ite_eq_left hPub] at ok
    obtain ⟨_, _, hPure, ok⟩ := EST.bind_ok.mp ok
    cases hPure
    exact finish ok

end Hydra.Store.DurablePublication
