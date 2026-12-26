module

public import Std.Http
import all Std.Http.Data.Body.Full

/-! Public non-exposed wrapper around private `Std.Http.Body.Full.data` so
that `public` theorem signatures in gateway and system law modules keep
`bodyData` computable without leaking private `Std.Http` constants. -/

namespace Hydra.Web.Http.StdHttpBridge

open Std.Http

@[noinline] public def bodyData (b : Body.Full) : ByteArray := Body.Full.data b

end Hydra.Web.Http.StdHttpBridge
