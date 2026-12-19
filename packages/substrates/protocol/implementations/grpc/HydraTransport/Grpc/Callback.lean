module

public import HydraTransport.Grpc.Routes
import Grpc.Server

/-! At half-close, the buffered dispatcher uses the last path header.
Recover the actual decoder, selected handler and encoder from one call. -/

public section

namespace Hydra.Transport.Grpc.Routes

open _root_.Grpc (Server)
open _root_.Grpc.Server (headerAscii)

/-- The pinned dispatcher retains the last path at half-close. Its earlier
first-path lookup concerns incremental bidirectional calls. -/
def requestPath (headers : Array Hpack.HeaderField) : String :=
  headers.toList.foldl (fun path h =>
    if (headerAscii h).1 == ":path" then (headerAscii h).2 else path) ""

end Hydra.Transport.Grpc.Routes
