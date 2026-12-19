module

public import HydraTransport.Grpc.Callback
import HydraFoundationProof.WP
public import HydraTransport.Grpc.Routes
import all HydraTransport.Grpc.Routes
import all HydraTransport.Grpc.Callback
import all Grpc.Server
import all Grpc.Client
import all Grpc.Metadata
import all Init.Control.Id
import all Init.Data.Nat.ToString

namespace Hydra.Transport.Grpc.Routes

open _root_.Grpc (Server)
open Std.WP
open Hydra.WP hiding World

local notation "World" => ST.Internal.Void IO.RealWorld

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

section
set_option experimental.vcgen true

private theorem eio_bind_ok {α β : Type} {x : IO α} {f : α → IO β}
    {b : β} {s t : World} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  refine ⟨fun ok => ?_, fun ⟨a, u, hx, hf⟩ => by rw [EIO.bind_of_ok _ hx, hf]⟩
  apply Triple.of_ok ok
  refine Triple.bind x f (fun a u => x s = .ok a u) ?_ ?_
  · refine Triple.intro fun u hu => ?_
    rw [EIO.wp_apply_eq]
    cases hxs : x u with
    | ok a u' => subst hu; exact hxs
    | error => trivial
  · intro a
    refine Triple.intro fun u ha => ?_
    rw [EIO.wp_apply_eq]
    cases hfa : f a u with
    | ok r v => intro hr hv; subst hr hv; exact ⟨a, u, ha, hfa⟩
    | error => trivial

private theorem eio_pure_ok {α : Type} (a b : α) (s t : World)
    (h : (pure a : IO α) s = .ok b t) : a = b ∧ s = t :=
  Triple.of_ok h (Triple.pure a fun _ hs hr ht => ⟨hr, hs.symm.trans ht⟩)

/-- Invert a successful buffered dispatch at half-close. The request decoder,
selected handler and response encoder are successive IO actions of this
callback. Associating this invocation with a client is a separate premise. -/
public theorem callback {server : Server} {stream : UInt32} {headers : Array Hpack.HeaderField}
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
  obtain ⟨fields, t, parsed, rest⟩ := eio_bind_ok.mp run
  have selected : fields.1 = requestPath headers ∧ a = t := by
    clear run rest ok path found
    unfold requestPath
    rw [← Array.forIn_toList] at parsed
    generalize headers.toList = xs at *
    generalize init : ("", "", "", "identity", "identity") = initial at parsed
    rw [show "" = initial.1 from congrArg Prod.fst init]
    clear init
    induction xs generalizing initial a with
    | nil =>
      rw [List.forIn_nil] at parsed
      obtain ⟨h1, h2⟩ := eio_pure_ok _ _ _ _ parsed
      exact ⟨congrArg Prod.fst h1.symm, h2⟩
    | cons x xs ih =>
      rw [List.forIn_cons] at parsed
      obtain ⟨step, u, first, tail⟩ := eio_bind_ok.mp parsed
      rw [List.foldl_cons]
      split at first
      · rename_i yes
        simp only [yes, ↓reduceIte]
        (repeat' split at first) <;>
          · obtain ⟨hstep, hu⟩ := eio_pure_ok _ _ _ _ first
            subst hstep hu
            dsimp only at tail
            have saved := ih _ tail
            exact saved
      · rename_i no
        simp only [no]
        (repeat' split at first) <;>
          · obtain ⟨hstep, hu⟩ := eio_pure_ok _ _ _ _ first
            subst hstep hu
            dsimp only at tail
            have saved := ih _ tail
            exact saved
  obtain ⟨selected, rfl⟩ := selected
  rw [selected, path, found] at rest
  dsimp only at rest
  split at rest
  · have := (eio_pure_ok _ _ _ _ rest).1
    subst this
    contradiction
  cases clock : _root_.Grpc.Metadata.parseTimeoutMs fields.2.2.1 <;> rw [clock] at rest <;> dsimp only at rest
  case' some =>
    split at rest
    · have := (eio_pure_ok _ _ _ _ rest).1
      subst this
      contradiction
  all_goals
    split at rest
    · have hres := (eio_pure_ok _ _ _ _ rest).1
      subst hres
      dsimp only at ok
      have := statusCode ok
      contradiction
    obtain ⟨decoded, afterDecode, read, continuation⟩ := eio_bind_ok.mp rest
    cases decoded with
    | error reason =>
      have hres := (eio_pure_ok _ _ _ _ continuation).1
      subst hres
      dsimp only at ok
      have rejected := statusCode ok
      split at rejected <;> contradiction
    | ok messages =>
      obtain ⟨_, _, pureStep, dispatch⟩ := eio_bind_ok.mp continuation
      obtain ⟨hmsg, hpur⟩ := eio_pure_ok _ _ _ _ pureStep
      subst hmsg hpur
      split at dispatch
      all_goals
        obtain ⟨⟨payload, status⟩, afterHandler, handled, reply⟩ := eio_bind_ok.mp dispatch
        split at reply
        · rename_i failed
          obtain ⟨_, _, _, h1⟩ := eio_bind_ok.mp reply
          have hres := (eio_pure_ok _ _ _ _ h1).1
          subst hres
          have good := statusCode (status := status) ok
          rw [good] at failed
          contradiction
        obtain ⟨body, last, encoded, final⟩ := eio_bind_ok.mp reply
        obtain ⟨hres, hlast⟩ := eio_pure_ok _ _ _ _ final
        subst hres hlast
        have good := statusCode (status := status) ok
        exact ⟨_, _, _, _, _, _, _, read, handled, good, encoded, rfl⟩

end

end Hydra.Transport.Grpc.Routes
