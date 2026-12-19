module

public import HydraTransport.Grpc
public import HydraTransport.Grpc.Routes
import all HydraTransport.Grpc
import all HydraTransport.Grpc.Routes
import all Grpc.Server

public section

namespace Hydra.Transport.Grpc.Routes

open _root_.Grpc (Server ServiceMethod MethodHandler)
open _root_.Grpc.Server (findHandler)

/-- A registered method resolves to its own handler independently of the
other registrations when the complete table has unique paths. -/
theorem Unique.resolves {server : Server} (unique : Unique server)
    {entry : ServiceMethod} (installed : entry ∈ server.methods) :
    lookup server (path entry) = some entry.handler := by
  unfold Unique at unique
  rw [← Array.mem_toList_iff] at installed
  unfold lookup findHandler
  rw [← Array.forIn_toList]
  generalize server.methods.toList = methods at *
  induction methods with
  | nil => cases installed
  | cons first rest ih =>
    rw [List.map_cons, List.nodup_cons] at unique
    rw [List.forIn_cons]
    rcases List.mem_cons.mp installed with rfl | later
    · simp [path]
    · have ne : path first ≠ path entry := fun h =>
        unique.1 (List.mem_map.mpr ⟨entry, later, h.symm⟩)
      unfold path at ne
      simpa [path, ne] using ih unique.2 later

/-- Distinct pairs need not route independently. A later guard cannot
replace the first handler at the same rendered path. -/
theorem shadow (first second : MethodHandler) :
    let server : Server := ⟨#[⟨"A/B", "C", first⟩, ⟨"A", "B/C", second⟩], 1024⟩
    ¬Unique server ∧ lookup server "/A/B/C" = some first := by
  exact ⟨fun h => (List.nodup_cons.mp h).1 (List.mem_singleton.mpr rfl), rfl⟩

/-- `_root_.Grpc.Server.empty` has no registered methods. -/
theorem empty_methods : _root_.Grpc.Server.empty.methods = #[] := by rfl

/-- Looking up the route of a unary handler registered on any server with no
prior methods returns that exact `oneRequest`-wrapped handler. -/
theorem lookup_registerUnary_of_empty {base : Server} (empty : base.methods = #[])
    (service method : String) (handler : _root_.Grpc.UnaryHandler) :
    lookup (Hydra.Transport.Grpc.registerUnary base service method handler)
      s!"/{service}/{method}" =
      some (.clientStream (Hydra.Transport.Grpc.oneRequest handler)) := by
  rcases base with ⟨methods, maxMsgSize⟩
  cases empty
  simp [lookup, findHandler, Hydra.Transport.Grpc.registerUnary,
    _root_.Grpc.Server.registerClientStream]

/-- Looking up the route of a unary handler registered on `Server.empty`
returns its `oneRequest`-wrapped handler. -/
theorem lookup_registerUnary_empty (service method : String)
    (handler : _root_.Grpc.UnaryHandler) :
    lookup (Hydra.Transport.Grpc.registerUnary _root_.Grpc.Server.empty service method handler)
      s!"/{service}/{method}" =
      some (.clientStream (Hydra.Transport.Grpc.oneRequest handler)) :=
  lookup_registerUnary_of_empty rfl service method handler

end Hydra.Transport.Grpc.Routes
