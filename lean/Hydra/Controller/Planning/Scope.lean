module

public import Hydra.Controller.Planning

/-! Correlate an observation reply with one comparison on the original
grant calls. The authority verifies its lineage and allocates a fresh
challenge for every comparison, even for repeated snapshots. An echo
establishes correlation only. The caller still needs trusted observations,
a current decision and an independent interpretation of every offer. -/

namespace Hydra.Controller.Planning.Scope

/-- One authority, pool and comparison challenge. Separate from snapshot
identifiers, which can recur with different local grant calls. -/
public structure Tag where
  /-- Lineage domain of the reservation authority. -/
  domain : String
  /-- Ledger identity within the domain. -/
  ledger : String
  /-- Capacity pool in that ledger. -/
  pool : String
  /-- Fresh 32-byte challenge for this comparison. -/
  nonce : ByteArray
  deriving DecidableEq

variable {OperationId Claimant Descriptor : Type} {offers : Offers OperationId Claimant Descriptor}
  {α : Type}

/-- Local scope indexed by the exact offers, including their call bindings.
The caller must never reissue the tag for another observation. -/
public structure Capture (offers : Offers OperationId Claimant Descriptor) where
  /-- Correlation sent with the observation request. -/
  tag : Tag

/-- Require an exact echo of a well-formed request. -/
public def Capture.accepts (c : Capture offers) (echo : Tag) : Bool :=
  !c.tag.domain.trimAscii.isEmpty && !c.tag.ledger.trimAscii.isEmpty &&
    !c.tag.pool.trimAscii.isEmpty && c.tag.nonce.size == 32 && decide (echo = c.tag)

/-- Release only the payload correlated with this comparison. -/
public def Capture.check (c : Capture offers) (echo : Tag) (payload : α) : Option α :=
  if c.accepts echo then some payload else none

/-- The local shape requirements on a challenge. Freshness and trusted
authority identity require evidence from the issuing environment. -/
public def Tag.Valid (tag : Tag) : Prop :=
  tag.domain.trimAscii.isEmpty = false ∧ tag.ledger.trimAscii.isEmpty = false ∧
    tag.pool.trimAscii.isEmpty = false ∧ tag.nonce.size = 32

/-- The gate preserves the exact payload, including an empty observation. -/
public theorem Capture.check_eq_some_iff (c : Capture offers) (echo : Tag) (payload value : α) :
    c.check echo payload = some value ↔ c.tag.Valid ∧ echo = c.tag ∧ payload = value := by
  simp [check, accepts, Tag.Valid, ite_eq_iff, and_assoc]

end Hydra.Controller.Planning.Scope
