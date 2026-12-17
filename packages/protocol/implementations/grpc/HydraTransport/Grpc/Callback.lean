import HydraFoundation.EST
import HydraTransport.Grpc.Routes

/-! At half-close, the buffered dispatcher uses the last path header.
Recover the actual decoder, selected handler and encoder from one call. -/

namespace Hydra.Transport.Grpc.Routes

open _root_.Grpc (Server)

private theorem statusCode {status : _root_.Grpc.Status}
    (ok : _root_.Grpc.Metadata.statusHeaders status = _root_.Grpc.Metadata.statusHeaders .ok) :
    status.code = .ok := by
  have first : _root_.Grpc.Metadata.ascii (toString status.code.toUInt32) =
      _root_.Grpc.Metadata.ascii "0" := by
    have h := congrArg (fun headers => headers[0]?.map (·.value)) ok
    unfold _root_.Grpc.Metadata.statusHeaders at h
    dsimp only at h
    split at h <;> split at h <;> split at h
    all_goals exact Option.some.inj h
  cases code : status.code
  · rfl
  all_goals rw [code] at first; exact absurd first (by decide)

open private headerAscii in _root_.Grpc.Server.handlerFor

/-- The pinned dispatcher retains the last path at half-close. Its earlier
first-path lookup concerns incremental bidirectional calls. -/
def requestPath (headers : Array Hpack.HeaderField) : String :=
  headers.toList.foldl (fun path h =>
    if (headerAscii h).1 == ":path" then (headerAscii h).2 else path) ""

local notation "World" => ST.Internal.Void IO.RealWorld

/-- Invert a successful buffered dispatch at half-close. The request decoder,
selected handler and response encoder are successive IO actions of this
callback. Associating this invocation with a client is a separate premise. -/
theorem callback {server : Server} {stream : UInt32} {headers : Array Hpack.HeaderField}
    {wire : ByteArray} {response : H2.StreamResponse} {a b : World} {target : String}
    {handler : _root_.Grpc.Stream.ClientStreamHandler}
    (path : requestPath headers = target)
    (found : lookup server target = some (.clientStream handler))
    (run : server.handlerFor none false stream headers wire true false a = .ok response b)
    (ok : response.trailers = _root_.Grpc.Metadata.statusHeaders .ok) :
    ∃ messages payload status entered exited reqAlg respAlg,
      _root_.Grpc.Message.decodeAllIO (Bytes.Slice.ofByteArray wire) true reqAlg server.maxMsgSize
        a = .ok (.ok messages) entered ∧
      handler messages entered = .ok (payload, status) exited ∧ status.code = .ok ∧
      _root_.Grpc.Message.encodeIO payload respAlg exited = .ok response.body b ∧
      response.finished = true := by
  unfold lookup at found
  simp only [_root_.Grpc.Server.handlerFor, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte] at run
  obtain ⟨fields, t, parsed, rest⟩ := EST.bind_ok.mp run
  have selected : fields.1 = requestPath headers ∧ a = t := by
    clear run rest ok path found
    unfold requestPath
    rw [← Array.forIn_toList] at parsed
    generalize headers.toList = xs at *
    generalize init : ("", "", "", "identity", "identity") = initial at parsed
    rw [show "" = initial.1 from congrArg Prod.fst init]
    clear init
    induction xs generalizing initial a with
    | nil => rw [List.forIn_nil] at parsed; cases parsed; exact ⟨rfl, rfl⟩
    | cons x xs ih =>
      rw [List.forIn_cons] at parsed
      obtain ⟨step, _, first, tail⟩ := EST.bind_ok.mp parsed
      rw [List.foldl_cons]
      split at first
      · rename_i yes
        simp only [yes, ↓reduceIte]
        (repeat' split at first) <;> cases first <;> (have saved := ih _ tail; exact saved)
      · rename_i no
        simp only [no]
        (repeat' split at first) <;> cases first <;> (have saved := ih _ tail; exact saved)
  obtain ⟨selected, rfl⟩ := selected
  rw [selected, path, found] at rest
  dsimp only at rest
  split at rest
  · cases rest; contradiction
  cases clock : _root_.Grpc.Metadata.parseTimeoutMs fields.2.2.1 <;> rw [clock] at rest <;> dsimp only at rest
  case' some =>
    split at rest
    · cases rest; contradiction
  all_goals
    split at rest
    · cases rest; dsimp only at ok; have := statusCode ok; contradiction
    obtain ⟨decoded, afterDecode, read, continuation⟩ := EST.bind_ok.mp rest
    cases decoded with
    | error reason =>
      cases continuation
      dsimp only at ok
      have rejected := statusCode ok
      split at rejected <;> contradiction
    | ok messages =>
      obtain ⟨_, _, pureStep, dispatch⟩ := EST.bind_ok.mp continuation
      cases pureStep
      split at dispatch
      all_goals
        obtain ⟨⟨payload, status⟩, afterHandler, handled, reply⟩ := EST.bind_ok.mp dispatch
        split at reply
        · rename_i failed
          cases reply
          have good := statusCode (status := status) ok
          rw [good] at failed
          contradiction
        obtain ⟨body, last, encoded, final⟩ := EST.bind_ok.mp reply
        cases final
        have good := statusCode (status := status) ok
        exact ⟨_, _, _, _, _, _, _, read, handled, good, encoded, rfl⟩

end Hydra.Transport.Grpc.Routes
