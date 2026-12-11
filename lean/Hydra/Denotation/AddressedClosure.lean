module

public import Hydra.Denotation.Availability

/-! Usability when objects declare references by address. A single view
supplies address resolution and the accepted objects. Every address declared
by a reachable object must resolve in that view. -/

namespace Hydra.AddressedClosure

variable {Artifact Address : Type*}

private def step (declared : Artifact → Set Address) (resolve : Address → Option Artifact) :
    Option Artifact → Option Artifact → Prop
  | some source, target => target ∈ resolve '' declared source
  | none, _ => False

/-- Every address needed by the requested roots resolves to an accepted
object, including throughout their transitive references. -/
public def usable (declared : Artifact → Set Address) (resolve : Address → Option Artifact)
    (accepted roots : Set Artifact) : Prop :=
  Availability.usable (step declared resolve) (some '' accepted) (some '' roots)

/-- A closure certificate consists of accepted objects and supplies an object
in the certificate for every declared reference of each certified object. -/
public theorem usable_iff_exists_closed_subset (declared : Artifact → Set Address)
    (resolve : Address → Option Artifact) (accepted roots : Set Artifact) :
    usable declared resolve accepted roots ↔
      ∃ certificate : Set Artifact, roots ⊆ certificate ∧ certificate ⊆ accepted ∧
        ∀ ⦃source⦄, source ∈ certificate → ∀ ⦃address⦄, address ∈ declared source →
          ∃ target ∈ certificate, resolve address = some target := by
  rw [usable, Availability.usable_iff_exists_closed_subset]
  constructor
  · rintro ⟨certificate, includesRoots, accepts, closed⟩
    refine ⟨some ⁻¹' certificate, ?_, ?_, ?_⟩
    · intro artifact requested
      exact includesRoots ⟨artifact, requested, rfl⟩
    · intro artifact certified
      obtain ⟨other, acceptedOther, same⟩ := accepts certified
      exact Option.some.inj same ▸ acceptedOther
    · intro source certified address declaredRef
      have needed : resolve address ∈ certificate :=
        closed (parent := some source) certified ⟨address, declaredRef, rfl⟩
      obtain ⟨target, _, resolved⟩ := accepts needed
      refine ⟨target, ?_, resolved.symm⟩
      change some target ∈ certificate
      exact resolved.symm ▸ needed
  · rintro ⟨certificate, includesRoots, accepts, closed⟩
    refine ⟨some '' certificate, Set.image_mono includesRoots, Set.image_mono accepts, ?_⟩
    rintro _ _ ⟨source, certified, rfl⟩ ⟨address, declaredRef, rfl⟩
    obtain ⟨target, inCertificate, resolved⟩ := closed certified declaredRef
    exact ⟨target, inCertificate, resolved.symm⟩

public theorem not_usable_of_unresolved_root_reference {declared : Artifact → Set Address}
    {resolve : Address → Option Artifact} {accepted roots : Set Artifact}
    {root : Artifact} {address : Address} (requested : root ∈ roots)
    (declaredRef : address ∈ declared root) (unresolved : resolve address = none) :
    ¬ usable declared resolve accepted roots := by
  intro available
  obtain ⟨_, includesRoots, _, closed⟩ :=
    (usable_iff_exists_closed_subset declared resolve accepted roots).mp available
  obtain ⟨target, _, resolved⟩ := closed (includesRoots requested) declaredRef
  rw [unresolved] at resolved
  cases resolved

/-- Resolving a root's own address can leave a declared reference unresolved.
Keeping only successful resolutions would omit that reference. -/
public theorem resolved_root_is_insufficient :
    ∃ (declared : Bool → Set Bool) (resolve : Bool → Option Bool),
      resolve false = some false ∧
      Availability.usable (fun source target => some target ∈ resolve '' declared source)
        {false} {false} ∧
      ¬ usable declared resolve {false} {false} := by
  let declared : Bool → Set Bool := fun _ => {true}
  let resolve : Bool → Option Bool := fun address => if address then none else some false
  refine ⟨declared, resolve, rfl, ?_, ?_⟩
  · refine (Availability.usable_iff_exists_closed_subset _ _ _).mpr
      ⟨{false}, Set.Subset.rfl, Set.Subset.rfl, ?_⟩
    rintro _ _ _ ⟨address, declaredRef, resolved⟩
    have addressTrue : address = true := Set.mem_singleton_iff.mp declaredRef
    rw [addressTrue] at resolved
    cases resolved
  · exact not_usable_of_unresolved_root_reference
      (Set.mem_singleton false) (Set.mem_singleton true) rfl

end Hydra.AddressedClosure
