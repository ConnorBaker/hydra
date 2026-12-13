import Grpc.Server
import Batteries.Tactic.OpenPrivate

/-! The pinned listener selects the first matching rendered method path.
Keep lookup separate from parsing headers and invoking that handler. -/

namespace Hydra.Transport.Grpc.Routes

open _root_.Grpc (Server ServiceMethod MethodHandler)
open private findHandler in _root_.Grpc.Server.handlerFor

/-- Compare the path seen by the listener. Service and method names
containing slashes can collide even for distinct pairs. -/
def path (m : ServiceMethod) : String := s!"/{m.service}/{m.method}"

/-- Each registered method has a distinct rendered path. -/
def Unique (server : Server) : Prop :=
  (server.methods.toList.map path).Nodup

/-- The actual method lookup performed by the pinned gRPC server. -/
def lookup (server : Server) (target : String) : Option MethodHandler :=
  findHandler server target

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

end Hydra.Transport.Grpc.Routes
