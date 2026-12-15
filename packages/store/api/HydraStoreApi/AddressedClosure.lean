module

public import HydraStoreApi.Availability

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

/-- A usable region remains usable in a replacement view that accepts it and
agrees on its declarations and on every address those declarations mention. -/
public theorem usable_of_eqOn
    {declared replacementDeclared : Artifact → Set Address}
    {resolve replacementResolve : Address → Option Artifact}
    {region accepted roots : Set Artifact}
    (original : usable declared resolve region roots)
    (available : region ⊆ accepted)
    (sameDeclared : Set.EqOn replacementDeclared declared region)
    (sameResolve : Set.EqOn replacementResolve resolve (⋃ x ∈ region, declared x)) :
    usable replacementDeclared replacementResolve accepted roots := by
  obtain ⟨certificate, includes, inRegion, closed⟩ :=
    (usable_iff_exists_closed_subset ..).mp original
  refine (usable_iff_exists_closed_subset ..).mpr
    ⟨certificate, includes, inRegion.trans available, ?_⟩
  intro source sourceIn address reference
  have sourceInRegion := inRegion sourceIn
  rw [sameDeclared sourceInRegion] at reference
  obtain ⟨target, targetIn, resolved⟩ := closed sourceIn reference
  have inDomain : address ∈ ⋃ x ∈ region, declared x :=
    Set.mem_iUnion.mpr ⟨source, Set.mem_iUnion.mpr ⟨sourceInRegion, reference⟩⟩
  exact ⟨target, targetIn, (sameResolve inDomain).trans resolved⟩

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

/-- Each required address can have an answer somewhere while every
individual view fails to resolve the whole requested closure. -/
public theorem separate_resolutions_are_insufficient :
    let declared : Option Bool → Set Bool := fun object => if object.isSome then ∅ else Set.univ
    let full : Bool → Option (Option Bool) := fun address => some (some address)
    let view := fun (reader address : Bool) => if reader = address then full address else none
    usable declared full Set.univ {none} ∧
      (∀ address, ∃ reader, view reader address = full address) ∧
      ¬ ∃ reader, usable declared (view reader) Set.univ {none} := by
  dsimp only
  refine ⟨?_, fun address => ⟨address, by simp⟩, ?_⟩
  · refine (usable_iff_exists_closed_subset ..).mpr
      ⟨Set.univ, Set.subset_univ _, Set.Subset.rfl, ?_⟩
    intro _ _ address _
    exact ⟨some address, Set.mem_univ _, rfl⟩
  · rintro ⟨reader, usableThere⟩
    apply not_usable_of_unresolved_root_reference
      (root := none) (address := !reader) (Set.mem_singleton none) _ _ usableThere
    · simp
    · cases reader <;> rfl

end Hydra.AddressedClosure
