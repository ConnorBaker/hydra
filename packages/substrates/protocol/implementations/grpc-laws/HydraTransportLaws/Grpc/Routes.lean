module

public import HydraTransport.Grpc
public import HydraTransport.Grpc.Routes
public import HydraTransportLaws.Grpc.Unary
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

/-- An invocation of the client-stream method selected by `lookup` on `server`. -/
@[expose] def Ran (server : Server) (routePath : String) (messages : Array ByteArray)
    (payload : ByteArray) (status : _root_.Grpc.Status) (s t : Token) : Prop :=
  ∃ handle, lookup server routePath = some (.clientStream handle) ∧
    handle messages s = .ok (payload, status) t

/-- Under unique route paths, `Ran` at a registered client-stream entry reduces
to invoking that entry's handler directly. -/
theorem Ran.of_unique {server : Server} (unique : Unique server)
    {service method : String} {handle : _root_.Grpc.Stream.ClientStreamHandler}
    (installed : (⟨service, method, .clientStream handle⟩ : ServiceMethod) ∈ server.methods)
    {messages : Array ByteArray} {payload : ByteArray} {status : _root_.Grpc.Status}
    {s t : Token} :
    Ran server s!"/{service}/{method}" messages payload status s t ↔
      handle messages s = .ok (payload, status) t := by
  have found := Unique.resolves unique installed
  unfold path at found
  dsimp only at found
  simp only [Ran, found, Option.some.injEq, MethodHandler.clientStream.injEq, exists_eq_left']

/-- On a server with unique paths and a `registerUnary`-wrapped entry, an OK
`Ran` invocation reduces to a singleton request passed to `handle`. -/
theorem Ran.ok_iff_oneRequest {server : Server} (unique : Unique server)
    {service method : String} {handle : _root_.Grpc.UnaryHandler}
    (installed : (⟨service, method, .clientStream (Hydra.Transport.Grpc.oneRequest handle)⟩ :
      ServiceMethod) ∈ server.methods)
    {messages : Array ByteArray} {payload : ByteArray} {status : _root_.Grpc.Status}
    {s t : Token} :
    (Ran server s!"/{service}/{method}" messages payload status s t ∧ status.code = .ok) ↔
      (∃ bytes, messages = #[bytes] ∧ handle bytes s = .ok (payload, status) t ∧
        status.code = .ok) := by
  rw [Ran.of_unique unique installed]
  constructor
  · rintro ⟨run, good⟩
    obtain ⟨bytes, rfl, hrun⟩ := oneRequest_ok run good
    exact ⟨bytes, rfl, hrun, good⟩
  · rintro ⟨bytes, rfl, hrun, good⟩
    rw [oneRequest_singleton]
    exact ⟨hrun, good⟩

/-- Register a list of `(service, method, handler)` unary endpoints on `base`. -/
@[expose] def registerUnaryList (base : Server)
    (entries : List (String × String × _root_.Grpc.UnaryHandler)) : Server :=
  entries.foldl (fun server (service, method, handler) =>
    Hydra.Transport.Grpc.registerUnary server service method handler) base

private theorem mem_registerUnaryList_base (base : Server)
    (entries : List (String × String × _root_.Grpc.UnaryHandler))
    {m : ServiceMethod} (hm : m ∈ base.methods) :
    m ∈ (registerUnaryList base entries).methods := by
  induction entries generalizing base with
  | nil => exact hm
  | cons head tail ih =>
    apply ih
    simp only [Hydra.Transport.Grpc.registerUnary, _root_.Grpc.Server.registerClientStream]
    exact Array.mem_push.mpr (.inl hm)

private theorem mem_registerUnaryList (base : Server)
    (entries : List (String × String × _root_.Grpc.UnaryHandler))
    {service method : String} {handler : _root_.Grpc.UnaryHandler}
    (hmem : (service, method, handler) ∈ entries) :
    (⟨service, method, .clientStream (Hydra.Transport.Grpc.oneRequest handler)⟩ :
      ServiceMethod) ∈ (registerUnaryList base entries).methods := by
  induction entries generalizing base with
  | nil => cases hmem
  | cons head tail ih =>
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact mem_registerUnaryList_base _ tail (Array.mem_push.mpr (.inr rfl))
    · exact ih _ htail

private theorem unique_registerUnaryList_aux (base : Server)
    (entries : List (String × String × _root_.Grpc.UnaryHandler))
    (distinct : (base.methods.toList.map path ++ entries.map fun e => s!"/{e.1}/{e.2.1}").Nodup) :
    Unique (registerUnaryList base entries) := by
  induction entries generalizing base with
  | nil =>
    change Unique base
    simpa [Unique] using distinct
  | cons head tail ih =>
    apply ih
    have eqList :
        (Hydra.Transport.Grpc.registerUnary base head.1 head.2.1 head.2.2).methods.toList.map path ++
          tail.map (fun e => s!"/{e.1}/{e.2.1}") =
        base.methods.toList.map path ++ (s!"/{head.1}/{head.2.1}" :: tail.map (fun e => s!"/{e.1}/{e.2.1}")) := by
      simp [Hydra.Transport.Grpc.registerUnary, _root_.Grpc.Server.registerClientStream,
        Array.toList_push, path, List.append_assoc]
    rw [eqList]
    exact distinct

/-- Registering a list of `(service, method, handler)` entries with pairwise
distinct rendered paths onto a server with no prior methods yields `Unique`
routing and every entry resolves via `lookup`. -/
theorem unique_registerUnary_list_of_empty {base : Server} (empty : base.methods = #[])
    (entries : List (String × String × _root_.Grpc.UnaryHandler))
    (distinct : (entries.map fun e => s!"/{e.1}/{e.2.1}").Nodup) :
    let server := registerUnaryList base entries
    Unique server ∧
    ∀ service method handler, (service, method, handler) ∈ entries →
      lookup server s!"/{service}/{method}" =
        some (.clientStream (Hydra.Transport.Grpc.oneRequest handler)) := by
  have hinit : (base.methods.toList.map path ++ entries.map fun e => s!"/{e.1}/{e.2.1}").Nodup := by
    simpa [empty] using distinct
  have uniq : Unique (registerUnaryList base entries) :=
    unique_registerUnaryList_aux base entries hinit
  refine ⟨uniq, fun service method handler hmem => ?_⟩
  have found := Unique.resolves uniq (mem_registerUnaryList base entries hmem)
  unfold path at found
  exact found

/-- Registering a list of `(service, method, handler)` entries with pairwise
distinct rendered paths onto `_root_.Grpc.Server.empty` yields `Unique` routing
and every entry resolves via `lookup`. -/
theorem unique_registerUnary_list
    (entries : List (String × String × _root_.Grpc.UnaryHandler))
    (distinct : (entries.map fun e => s!"/{e.1}/{e.2.1}").Nodup) :
    let server := registerUnaryList _root_.Grpc.Server.empty entries
    Unique server ∧
    ∀ service method handler, (service, method, handler) ∈ entries →
      lookup server s!"/{service}/{method}" =
        some (.clientStream (Hydra.Transport.Grpc.oneRequest handler)) :=
  unique_registerUnary_list_of_empty empty_methods entries distinct

end Hydra.Transport.Grpc.Routes
