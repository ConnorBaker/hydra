module

public import HydraAuthority.GrantProposal
public import HydraQueue.NamedRealizationConsumer.Route

namespace Hydra.Controller.Planning.WorkerLocality

open Hydra.Controller.NamedRealizationConsumer (Route)
open Hydra.GrantProposal (Call)

/-- Observe the worker behind this claimant, scope and exact grant input.
The adapter correlates each reply with a fresh call and enforces the
absolute monotonic deadline in milliseconds. Unknown is never a hit. -/
public abbrev Observe := Route → String → Call UInt64 UInt64 String → Nat → IO (Option Nat)

end Hydra.Controller.Planning.WorkerLocality
