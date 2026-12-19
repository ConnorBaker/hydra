module

public import Grpc.Server
import all Grpc.Server

/-! The pinned listener selects the first matching rendered method path.
Keep lookup separate from parsing headers and invoking that handler. -/

public section

namespace Hydra.Transport.Grpc.Routes

open _root_.Grpc (Server ServiceMethod MethodHandler)
open _root_.Grpc.Server (findHandler)

/-- Compare the path seen by the listener. Service and method names
containing slashes can collide even for distinct pairs. -/
def path (m : ServiceMethod) : String := s!"/{m.service}/{m.method}"

/-- Each registered method has a distinct rendered path. -/
def Unique (server : Server) : Prop :=
  (server.methods.toList.map path).Nodup

/-- The actual method lookup performed by the pinned gRPC server. -/
def lookup (server : Server) (target : String) : Option MethodHandler :=
  findHandler server target

end Hydra.Transport.Grpc.Routes
