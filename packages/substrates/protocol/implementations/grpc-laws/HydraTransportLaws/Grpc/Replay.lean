module

public import HydraTransport.Grpc.Replay
import all HydraTransport.Grpc.Replay

public section

namespace Hydra.Transport.Grpc.Replay

open H2

local instance : DecidableEq Hpack.HeaderField := by
  intro a b
  cases a; cases b
  simp only [Hpack.HeaderField.mk.injEq]
  exact inferInstance

local instance : DecidableEq H2.Response := by
  intro a b
  cases a; cases b
  simp only [H2.Response.mk.injEq]
  exact inferInstance

local instance : DecidableEq StreamResponse := by
  intro a b
  cases a; cases b
  simp only [StreamResponse.mk.injEq]
  exact inferInstance

local instance (c : Capture) : Decidable c.Waiting := by
  unfold Capture.Waiting
  infer_instance

/-- An accepted recording gives both directions of frame replay and
an intact response, including trailers and compressed payload. -/
theorem checked {peer c wire} (ok : check peer c wire) :
    c.peer = peer ∧ server c.reads c.reply = some (c.prefixes.map Prod.fst, c.request, c.writes) ∧
    c.Waiting ∧
    client c.writes = some wire ∧ wire = Gzip.asResponse c.reply := by
  obtain ⟨same, request, waiting, sent, got⟩ := of_decide_eq_true ok
  exact ⟨same, request, waiting, got, Option.some.inj (got.symm.trans sent)⟩

end Hydra.Transport.Grpc.Replay
