module

public import HydraCompletionSql.Codec
public import HydraCompletionApi.Completion
public import HydraCompletionApi.GrantRecovery
public import HydraSqlApi.Batch
public import HydraSqlApi.Identifier
import all HydraCompletionSql.Codec
import HydraFoundationProof.WP

namespace Hydra.Completion

namespace Sql

open Hydra.WP Std.WP

local notation "World" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true

/-- A failed query propagates unchanged. Absence requires a successful
query returning the token for an unknown generation. -/
public theorem query_failed {α : Type} {action : IO α} {query : IO String}
    {parse : String → IO α} {s t : World} {err : IO.Error}
    (installed : action = (query >>= parse)) (failed : query s = .error err t) :
    action s = .error err t := by
  rw [installed, EIO.bind_of_error _ failed]

/-- Decode the observed status at the query's actual return boundary. -/
public theorem read_token {action : IO Observation} {query : IO String}
    {s t : World} {seen : Observation}
    (installed : action = (query >>= parseObservation))
    (returned : query s = .ok (observationToken seen) t) : action s = .ok seen t := by
  rw [installed, EIO.bind_of_ok _ returned]
  apply Triple.ok_of
  unfold parseObservation observationToken
  cases seen with
  | terminal d => cases d <;> vcgen <;> grind [outcomeName]
  | _ => vcgen; grind

/-- Decode the comparison made by the successful transaction. -/
public theorem resolve_token {action : IO ResolveResult} {query : IO String}
    {s t : World} {receipt : ResolveResult}
    (installed : action = (query >>= parseResolveResult))
    (returned : query s = .ok (resolutionToken receipt) t) : action s = .ok receipt t := by
  rw [installed, EIO.bind_of_ok _ returned]
  apply Triple.ok_of
  unfold parseResolveResult resolutionToken
  cases receipt <;> vcgen <;> grind

end

end Sql

end Hydra.Completion
