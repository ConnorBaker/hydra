module

public import HydraSemantics.BackendSubstitution
public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Data.Set.Lattice.Indexed
import all HydraSemantics.BackendSubstitution

/-! Derive a backend's finite trace contract from permitted joint public
observations. A context can include several callers sharing one authority. -/

namespace Hydra.BackendSubstitution

open Cslib

variable {Client Backend Interface Local Public : Type*}

/-- Every client trace that can synchronize with a prefix must have
a permitted public projection. The empty prefix includes local activity. -/
@[expose] public def contract (client : LTS Client (Option (Interface ⊕ Local))) (start : Client)
    (publish : Interface ⊕ Local → Option Public) (legal : Set (List Public)) :
    Set (List Interface) :=
  {t | ∀ events ∈ observations client start,
    events.filterMap Sum.getLeft? <+: t → events.filterMap publish ∈ legal}

/-- All public observations licensed by at least one allowed backend trace.
The two views retain a common concrete client history. -/
@[expose] public def contextualView (client : LTS Client (Option (Interface ⊕ Local))) (start : Client)
    (publish : Interface ⊕ Local → Option Public) (allowed : Set (List Interface)) :
    Set (List Public) :=
  {p | ∃ t ∈ allowed, ∃ events ∈ observations client start,
    events.filterMap Sum.getLeft? <+: t ∧ events.filterMap publish = p}

/-- Inclusion of contextual views is equivalent to inclusion in the contract. -/
public theorem contextualView_contract (client : LTS Client (Option (Interface ⊕ Local))) (start : Client)
    (publish : Interface ⊕ Local → Option Public) :
    GaloisConnection (contextualView client start publish) (contract client start publish) := by
  intro allowed legal
  change (contextualView client start publish allowed ⊆ legal) ↔
    allowed ⊆ contract client start publish legal
  constructor
  · intro conforms t permitted events visible sync
    exact conforms ⟨t, permitted, events, visible, sync, rfl⟩
  · rintro conforms p ⟨t, permitted, events, visible, sync, rfl⟩
    exact conforms permitted events visible sync

/-- With one fixed client and projection, requiring every public rule is equivalent to intersecting their backend contracts. -/
public theorem contract_iInter {Rule : Type*} (client : LTS Client (Option (Interface ⊕ Local)))
    (start : Client) (publish : Interface ⊕ Local → Option Public)
    (legal : Rule → Set (List Public)) :
    contract client start publish (⋂ rule, legal rule) =
      ⋂ rule, contract client start publish (legal rule) :=
  (contextualView_contract client start publish).u_iInf

/-- Maximality ranges over prefix-closed languages, including the empty
language if even a client acting alone can violate the requirement. -/
public theorem contract_greatest (client : LTS Client (Option (Interface ⊕ Local))) (start : Client)
    (publish : Interface ⊕ Local → Option Public) (legal : Set (List Public)) :
    IsGreatest {B : Set (List Interface) |
      (∀ t ∈ B, ∀ p, p <+: t → p ∈ B) ∧
      List.filterMap publish '' (observations client start ∩
        List.filterMap Sum.getLeft? ⁻¹' B) ⊆ legal}
      (contract client start publish legal) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t safe p shorter events seen sync
    exact safe events seen (sync.trans shorter)
  · rintro _ ⟨events, ⟨seen, safe⟩, rfl⟩
    exact safe events seen (List.prefix_refl _)
  · rintro B ⟨closed, safe⟩ t member events seen sync
    exact safe ⟨events, ⟨seen, closed _ member _ sync⟩, rfl⟩

private theorem observations_prefix (backend : LTS Backend (Option Interface)) (initial : Backend)
    (t : List Interface) (seen : t ∈ observations backend initial) (p : List Interface)
    (shorter : p <+: t) : p ∈ observations backend initial := by
  obtain ⟨finish, trace⟩ := seen
  obtain ⟨raw, rfl, run⟩ := (observes_iff_erases _ _ _ _).mp trace
  obtain ⟨before, ⟨after, rfl⟩, rfl⟩ := List.prefix_filterMap_iff.mp shorter
  obtain ⟨middle, first, _⟩ := (LTS.MTr.append_iff _).mp run
  exact ⟨middle, (observes_iff_erases _ _ _ _).mpr ⟨before, rfl, first⟩⟩

/-- On the language of a backend, the contextual view gives exactly the public
traces of its connection with the client. -/
public theorem contextualView_observations_connect
    (client : LTS Client (Option (Interface ⊕ Local))) (start : Client)
    (publish : Interface ⊕ Local → Option Public)
    (backend : LTS Backend (Option Interface)) (initial : Backend) :
    contextualView client start publish (observations backend initial) =
      List.filterMap publish '' observations (connect client backend) (start, initial) := by
  rw [observations_connect_eq]
  ext publicTrace
  constructor
  · rintro ⟨t, backendTrace, events, clientTrace, shorter, rfl⟩
    exact ⟨events, ⟨clientTrace, observations_prefix backend initial t backendTrace _ shorter⟩, rfl⟩
  · rintro ⟨events, ⟨clientTrace, backendTrace⟩, rfl⟩
    exact ⟨_, backendTrace, events, clientTrace, List.prefix_refl _, rfl⟩

/-- A backend satisfies all configured contexts exactly when its observations
lie in the intersection of their contracts. Each context checks whole traces. -/
public theorem connect_safe_iff {Context : Type*} {State LocalEvent Event : Context → Type*}
    (client : ∀ c, LTS (State c) (Option (Interface ⊕ LocalEvent c))) (start : ∀ c, State c)
    (publish : ∀ c, Interface ⊕ LocalEvent c → Option (Event c)) (legal : ∀ c, Set (List (Event c)))
    (backend : LTS Backend (Option Interface)) (initial : Backend) :
    (∀ c, List.filterMap (publish c) '' observations (connect (client c) backend) (start c, initial)
      ⊆ legal c) ↔
    observations backend initial ⊆ ⋂ c, contract (client c) (start c) (publish c) (legal c) := by
  simp only [← contextualView_observations_connect, Set.subset_iInter_iff]
  exact forall_congr' fun c => contextualView_contract (client c) (start c) (publish c) _ (legal c)


end Hydra.BackendSubstitution
