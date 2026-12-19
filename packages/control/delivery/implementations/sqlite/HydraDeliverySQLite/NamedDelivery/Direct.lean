module

public import HydraDeliveryFiles.NamedDelivery.Direct.Command
import HydraQueueSQLite.BuildIngress.Read

namespace Hydra.Controller.NamedDelivery.SQLite.Direct

/-- Decode an already authenticated target using the same representation
as the protected ingress reader. This parser alone conveys no approval. -/
public def approvedBuild (json : Lean.Json) : Except String BuildIngress.Build :=
  Lean.fromJson? json

/-- Read the operator's ingress config with the worker's pinned ledger.
Only a still-approved registered target may supply the eligible offers. -/
public def registration (sqlite database : System.FilePath) (config : Lean.Json)
    (r : NamedDelivery.Direct.Request) :
    IO (BuildIngress.CheckedExpectation × Array Issue.Offer × Lean.Json) := do
  let (q, offers, evidence) ← BuildIngress.SQLite.approved sqlite database config
    ⟨⟨r.authority, r.history, r.scope⟩, r.token⟩ ⟨r.request, r.generation⟩ r.build
  return (q, offers.map (fun (op, claimant, descriptor) => ⟨op, claimant, descriptor⟩), evidence)

end Hydra.Controller.NamedDelivery.SQLite.Direct
