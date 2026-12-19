module

import HydraFoundation.Hex

/-! The retained correlation identity of a logical reservation authority.
An address is a way to reach its worker. An identity does not authenticate
that transport or permit a second writable copy of the authority. -/

namespace Hydra.Agent.ReservationScope

/-- A wire identity encodes exactly 32 bytes in lowercase hexadecimal. -/
public def valid (value : String) : Bool :=
  value.utf8ByteSize == 64 && (Hex.decode value).isSome

/-- Scoped commands require both the retained ledger identity and the allowed
claimant. An empty value is available in the legacy mode before activation. -/
public def permits (retained : Option String) (allowed actual : UInt64) (submitted : String) : Bool :=
  match retained with
  | none => submitted.isEmpty
  | some identity => identity == submitted && allowed == actual

/-- A scoped command accepted by the local check carries the exact retention
identity and claimant observed at that worker. -/
public theorem permits_scoped_iff {identity submitted : String} {allowed actual : UInt64} :
    permits (some identity) allowed actual submitted = true ↔
      identity = submitted ∧ allowed = actual := by
  simp [permits]

/-- A worker cache belongs to the reservation history opened with it.
Route activation can add a correlation token within that same history. -/
public def permitsWorker (pinned observed retained : Option String)
    (allowed actual : UInt64) (submitted : String) : Bool :=
  pinned == observed && permits retained allowed actual submitted

public theorem permitsWorker_iff {pinned observed retained : Option String}
    {allowed actual : UInt64} {submitted : String} :
    permitsWorker pinned observed retained allowed actual submitted = true ↔
      pinned = observed ∧ permits retained allowed actual submitted = true := by
  simp [permitsWorker]

end Hydra.Agent.ReservationScope
