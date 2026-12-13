import Hydra.Denotation.Publication

namespace HydraDocs.Formula

open Hydra Hydra.Publication

theorem batch {Derivation Name Artifact Destination Observation : Type*}
    (r : Realization.Interpretation Derivation Name Artifact)
    (refs : Artifact → Artifact → Prop)
    (avail : Destination → Observation → Set Artifact)
    (d : Derivation) (S T : Set Name) (v : Destination) (t : Observation) :
    published r refs avail d (S ∪ T) v t ↔
      published r refs avail d S v t ∧ published r refs avail d T v t :=
  published_union r refs avail d S T v t

end HydraDocs.Formula
