module

public import HydraPlacementRpcLaws.Grpc.Upload.FinishReceipt
public import HydraPlacementRpcLaws.Grpc.Upload.FinishFields
import all HydraPlacementRpc.Grpc.Upload
import all HydraPlacementRpc.Grpc.Upload.Client
import all HydraPlacementRpcLaws.Grpc
import all HydraPlacementRpcLaws.Grpc.Upload.Finish
import all HydraPlacementRpcLaws.Grpc.Upload.FinishReceipt
import all HydraPlacementRpcLaws.Grpc.Upload.History
import all HydraPlacementRpcLaws.Grpc.Upload.Input
import HydraFoundationProof.WP

section
set_option experimental.vcgen true
open scoped Hydra.WP

private theorem io_bind_ok {ε α β : Type} {x : EIO ε α} {k : α → EIO ε β}
    {s t : Hydra.WP.World} {b : β} :
    (x >>= k) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ k a u = .ok b t := by
  constructor
  · intro h
    cases hx : x s with
    | ok a u =>
      rw [Hydra.WP.EIO.bind_of_ok _ hx] at h
      exact ⟨a, u, rfl, h⟩
    | error e u =>
      rw [Hydra.WP.EIO.bind_of_error _ hx] at h
      cases h
  · rintro ⟨a, u, hx, hk⟩
    exact (Hydra.WP.EIO.bind_of_ok _ hx).trans hk

private theorem eio_pure_refl {ε α : Type} (a : α) (s : Hydra.WP.World) :
    (Pure.pure a : EIO ε α) s = .ok a s :=
  Hydra.WP.Triple.ok_of (by vcgen)

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Hydra.WP.World}
    (h : (Pure.pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Hydra.WP.Triple.of_ok h
  vcgen
  all_goals assumption

end

/-! Relate the caller's Finish and Read observations to one registered
upload table. Delivery, mutex order and continuity of the generation
are premises. The table is local to the lifetime of this registration. -/

namespace Hydra.Scheduler.Grpc.Upload

open Hydra.Protocol
open Hydra.Protocol.Placement.Upload (Header Page)
open hydra_scheduler_v1 (UploadAck UploadPosition UploadOutputPage)
open Lifetime (Entries)
open Relation (ReflTransGen)
open Read (World)

namespace Server

/-- One registration and the exact mutex allocated by that call. -/
public structure Listener where
  /-- Server after registering the upload handlers. -/
  server : _root_.Grpc.Server
  /-- Limits on retained state and its lifetime. -/
  policy : Policy
  /-- Wire envelope limits. -/
  limits : Envelope.Limits
  /-- Planner supplied to the registration. -/
  planner : Planner
  /-- Mutex shared by the installed handlers. -/
  table : Registration
  /-- The registration and allocation have identical IO boundaries. -/
  installed : ∃ u v, register (nativeServer planner limits) policy limits planner u = .ok server v ∧
    (liftM (m := BaseIO) Registration.new : IO Registration) u = .ok table v

variable {host : Listener} {token : String} {snapshot : Snapshot}
  {before after : World} {payload : ByteArray} {start last : Entries}

/-- A successful invocation of the registered method on the caller's
exact position message. Request codec fidelity concerns only this input. -/
public def Listener.invoked (host : Listener) (method : String) (wire : UploadPosition)
    (payload : ByteArray) (a b : World) : Prop :=
  UploadPosition.decode wire.encode = .ok wire ∧
  ∃ status, Routes.Ran host.server ("/hydra.scheduler.v1.SnapshotUpload/" ++ method)
    #[wire.encode] payload status a b ∧ status.code = .ok

private theorem same_position {wire other : UploadPosition} {input : ByteArray}
    (single : #[wire.encode] = #[input])
    (parsed : (checkFields input #[text, text] *> UploadPosition.decode input) = .ok other)
    (request : UploadPosition.decode wire.encode = .ok wire) : wire = other := by
  have same : wire.encode = input := by simpa using single
  subst input
  cases fields : checkFields wire.encode #[text, text] with
  | error => rw [fields] at parsed; cases parsed
  | ok checked =>
    cases checked
    rw [fields] at parsed
    exact Except.ok.inj (request.symm.trans parsed)

private theorem Listener.finish {wire : UploadPosition}
    (ran : host.invoked "Finish" wire payload before after) :
    ∃ header rows, FinishReceipt host.table host.policy host.planner wire header rows before after ∧
      payload = (ack wire.upload_id header 0 rows.size).encode := by
  obtain ⟨_, _, registered, allocated⟩ := host.installed
  obtain ⟨req, _, invoked, ok⟩ := ran
  obtain ⟨_, _, _, _, _, created, single, parsed, source, bytes⟩ :=
    finish_receipt registered invoked ok
  rw [allocated] at created
  cases created
  cases same_position single parsed req
  exact ⟨_, _, source, bytes⟩

/-- Client and handler cut points for one delivered response. The
correlation relation must distinguish calls even when their bytes agree. -/
public abbrev Link := String → ByteArray → ByteArray → World → World → World → World → Prop

/-- One received page with the position and raw bytes of its invocation. -/
public structure ReadReply where
  /-- First requested row. -/
  offset : Nat
  /-- Decoded range acknowledgment. -/
  range : UploadAck
  /-- Decoded selection data. -/
  bytes : ByteArray
  /-- Complete response message. -/
  payload : ByteArray
  /-- Start of the caller exchange. -/
  sent : World
  /-- End of the caller exchange. -/
  received : World
  /-- Start of the handler invocation. -/
  copied : World
  /-- End of the handler invocation. -/
  rendered : World

/-- Project the page to the server history. -/
public def ReadReply.event (r : ReadReply) : Observation := (r.offset, r.range, r.bytes)

public def cursor (token : String) (n : Nat) : UploadPosition := ⟨token, toString n⟩

/-- An ordered series of successful registered Read calls. Unobserved
changes can intervene before any copy. The subsequent observations start
at the table actually written back by the previous successful lookup. -/
public inductive Copies (host : Listener) (link : Link) (token : String) :
    Entries → List ReadReply → Entries → Prop where
  /-- No further reads. -/
  | done {table} : Copies host link token table [] table
  /-- The next registered lookup and all subsequent reads. -/
  | read {first rest final} (r : ReadReply)
      (prior : ReflTransGen (Edit.Change host.policy token) first (beforeEdit host.table r.copied))
      (matched : link "Read" (cursor token r.offset).encode r.payload r.sent r.received r.copied r.rendered)
      (ran : host.invoked "Read" (cursor token r.offset) r.payload r.copied r.rendered)
      (decoded : Read.decode r.payload = .ok (r.range, r.bytes))
      (codec : ∀ ack : UploadAck, ∀ data, r.payload = UploadOutputPage.encode ⟨ack.encode, data⟩ →
        Read.decode r.payload = .ok (ack, data))
      (later : ∀ view now next,
        (Edit.read (cursor token r.offset)).Applied host.table host.policy view r.copied r.rendered now next →
        Copies host link token next rest final) :
      Copies host link token first (r :: rest) final


variable {link : Link} {pages : List ReadReply}

/-- Registered invocations supply the actual lookup and rendering
witnesses of the serialized history, including the refresh on each Read. -/
public theorem Copies.history (h : Copies host link token start pages last) :
    History host.policy token start (pages.map ReadReply.event) last := by
  induction h with
  | done => exact .done
  | read r prior _ ran decoded codec _ ih =>
    obtain ⟨_, _, registered, allocated⟩ := host.installed
    obtain ⟨req, _, invoked, ok⟩ := ran
    obtain ⟨_, _, _, _, _, _, _, ack, encoded, data, created, single, parsed, copied, rendered, _, _, output⟩ :=
      read_receipt registered invoked ok
    rw [allocated] at created
    cases created
    have pos := decodeRead_position parsed
    simp only [Array.mk.injEq, List.cons.injEq, and_true] at single
    rw [← single] at pos
    cases req.symm.trans pos
    have looked := commit_ok copied.2.1
    obtain ⟨_, _, _, _, _, same, _⟩ := lookup_ok looked
    rw [same] at rendered
    obtain ⟨_, encoding, _⟩ := render_ok rendered
    subst encoded
    obtain ⟨first, second⟩ := Prod.mk.inj (Except.ok.inj (decoded.symm.trans (codec ack data output)))
    rw [← first, ← second, ← same] at rendered
    exact prepend prior (.read looked rendered (ih _ _ _ copied))

/-- Match every successful Read at a client prefix, including the
particular request, response and the IO boundaries of the send. -/
public def Covers (call : Read.Call) (token : String) (snapshot : Snapshot) (first : World)
    (extent : Nat) (pages : List ReadReply) : Prop :=
  ∀ prior world, Read.Trace call token snapshot 0 first prior world →
  ∀ offset : Nat, offset < extent → offset = (prior.flatMap (·.rows.toList)).length →
  ∀ payload next range bytes,
    call "Read" (cursor token offset).encode world = .ok (.ok payload) next →
    Read.decode payload = .ok (range, bytes) →
    ∃ a b, pages[prior.length]? = some ⟨offset, range, bytes, payload, world, next, a, b⟩

/-- Forgetting the raw exchange boundaries preserves page correspondence. -/
public theorem Covers.paired {call : Read.Call} {extent : Nat}
    (cover : Covers call token snapshot before extent pages) :
    Paired call token snapshot before extent (pages.map ReadReply.event) := by
  intro prior world trace offset bound aligned body next range bytes received decoded
  obtain ⟨_, _, found⟩ := cover prior world trace offset bound aligned body next range bytes received decoded
  rw [List.getElem?_map, found]
  rfl

/-- The caller received the original Finish, or a later invocation of
that method on the same generation. No automatic client retry is assumed. -/
public inductive DeliveryPath (host : Listener) (link : Link) (token : String) (n : Nat)
    (sent received : World) (payload : ByteArray) (pages : List ReadReply)
    (original : ByteArray) (a b : World) (published : Entries) : Prop where
  /-- The original response reached the caller. -/
  | direct {last : Entries}
      (same : payload = original)
      (linked : link "Finish" (cursor token n).encode payload sent received a b)
      (reads : Copies host link token published pages last)
  /-- Another successful Finish supplied the response. -/
  | retried {u v : World} {last : Entries}
      (linked : link "Finish" (cursor token n).encode payload sent received u v)
      (changes : ReflTransGen (Edit.Change host.policy token) published (beforeEdit host.table u))
      (ran : host.invoked "Finish" (cursor token n) payload u v)
      (reads : ∀ header rows now next,
        (Edit.close (cursor token n)).Applied host.table host.policy
          (header, .retained (.ok rows)) u v now next →
        Copies host link token next pages last)

/-- The delivered response came from the initial Finish or a registered
lookup of the very same rows after publication. -/
public def ReceiptAt (host : Listener) (link : Link) (token : String) (n : Nat)
    (sent received : World) (payload : ByteArray) (a b : World) (published : Entries)
    (header : Header) (rows : Array ByteArray) : Prop :=
  let wire := cursor token n
  ∃ u v, link "Finish" wire.encode payload sent received u v ∧
    host.invoked "Finish" wire payload u v ∧
    ((u = a ∧ v = b) ∨
      (ReflTransGen (Edit.Change host.policy token) published (beforeEdit host.table u) ∧
        ∃ now next, (Edit.close wire).Applied host.table host.policy
          (header, .retained (.ok rows)) u v now next))

private theorem DeliveryPath.sent {original : ByteArray} {n completed : Nat}
    {a b : World} {header : Header} {rows : Array ByteArray}
    (path : DeliveryPath host link token n before after payload pages original a b start)
    (originalRun : host.invoked "Finish" (cursor token n) original a b)
    (issued : original = (ack token header 0 rows.size).encode)
    (stored : start[token]? = some ⟨header, completed, .finished (.ok rows)⟩) :
    payload = original ∧
    ReceiptAt host link token n before after payload a b start header rows ∧
    ∃ final, Sent host.policy token (toString n) rows payload header start
      (pages.map ReadReply.event) final := by
  cases path with
  | direct same paired copies =>
    exact ⟨same, ⟨a, b, paired, by rwa [same], .inl ⟨rfl, rfl⟩⟩, _, header, .ok rows, start, ack token header 0 rows.size,
      .inl ⟨rfl, rfl, rfl⟩, rfl, same.trans issued, copies.history⟩
  | retried paired changes ran reads =>
    obtain ⟨_, _, receipt, emitted⟩ := Listener.finish ran
    obtain ⟨rfl, same, now, next, applied⟩ := receipt.replay stored changes
    cases same
    exact ⟨emitted.trans issued.symm,
      ⟨_, _, paired, ran, .inr ⟨changes, now, next, applied⟩⟩, _, _, _, next, _, .inr ⟨_, now, changes, applied.2.1⟩, rfl, emitted,
      (reads _ _ _ _ applied).history⟩

private theorem receiving {wire : UploadPosition} {now stamp cost count : Nat}
    {header h : Header} {input : Array Page} {answer : Lifetime.Outcome}
    (found : start[wire.upload_id]? = some ⟨h, stamp, .receiving cost count input⟩)
    (closed : (Edit.close wire).commit host.policy now start =
      (.ok (header, .retained answer), last)) : False := by
  have ok := commit_ok closed
  generalize tableEq : Lifetime.sweep start now host.policy.idleMs = table at ok
  have present := Lifetime.lookup_sweep start wire.upload_id now host.policy.idleMs
  rw [tableEq, found] at present
  simp only [Option.filter] at present
  split at present
  · have get : entry table wire.upload_id = .ok ⟨h, stamp, .receiving cost count input⟩ := by
      simp [entry, present]; rfl
    cases pos : position wire.position with
    | error => simp [Edit.run, get, pos, bind, Except.bind] at ok
    | ok n =>
      simp [Edit.run, get, pos, Lifetime.finish, bind, Except.bind] at ok
      split_ifs at ok; cases ok
  · simp [Edit.run, entry, present, bind, Except.bind] at ok


variable {call : Read.Call} {extent : Nat} {inputs : List (List Snapshot.Request)}

/-- A receiving entry at the original Finish, and the subsequent
delivery and Read history starting at that handler invocation. -/
public def Following (host : Listener) (link : Link) (call : Read.Call) (token : String)
    (snapshot : Snapshot) (sent received : World) (payload : ByteArray) (extent : Nat)
    (a : World) : Prop :=
  let wire := cursor token snapshot.requests.size
  ∃ b original h stamp cost count input pages,
    (beforeEdit host.table a)[token]? = some ⟨h, stamp, .receiving cost count input⟩ ∧
    host.invoked "Finish" wire original a b ∧
    Covers call token snapshot received extent pages ∧
    ∀ header parts now held first rows last completed published,
      (Edit.close wire).Applied host.table host.policy (header, .compute parts) a first now held →
      solve host.planner host.policy.retainedBytes header parts first = .ok (.ok rows) last →
      (Edit.publish token (.ok rows)).Applied host.table host.policy (.ok rows) last b completed published →
      ReflTransGen (Edit.Change host.policy token) held (beforeEdit host.table last) ∧
      DeliveryPath host link token snapshot.requests.size sent received payload pages original a b published

/-- An acknowledged input history ends at the first Finish on a receiving
entry. Between the two mutex visits only edits of this generation are
allowed. The delivery continuation applies to the actual computation,
without assuming the planner result, the count or the published bytes. -/
public def Exchange (host : Listener) (link : Link) (call : Read.Call) (token : String)
    (snapshot : Snapshot) (inputs : List (List Snapshot.Request))
    (sent received : World) (payload : ByteArray) (extent : Nat) : Prop :=
  ∃ start opened reply ready a,
    (Edit.begin token (common snapshot) (Client.header snapshot).encode.size).commit host.policy
      opened start = (.ok reply, ready) ∧
    Appended host.policy token snapshot 0 ready inputs (beforeEdit host.table a) ∧
    Following host link call token snapshot sent received payload extent a

/-- The invocation that ran the solver, its publication after reacquiring
the mutex, and the response attributed to the last Finish call. -/
public def Computed (host : Listener) (link : Link) (token : String) (snapshot : Snapshot)
    (sent received : World) (payload : ByteArray) (first last : World) (rows : Array ByteArray) : Prop :=
  let wire := cursor token snapshot.requests.size
  ∃ a b original parts now held completed published,
    host.invoked "Finish" wire original a b ∧
    (Edit.close wire).Applied host.table host.policy (common snapshot, .compute parts) a first now held ∧
    Placement.Upload.assemble (common snapshot) parts.toList = some snapshot ∧
    solve host.planner host.policy.retainedBytes (common snapshot) parts first = .ok (.ok rows) last ∧
    ReflTransGen (Edit.Change host.policy token) held (beforeEdit host.table last) ∧
    (Edit.publish token (.ok rows)).Applied host.table host.policy (.ok rows) last b completed published ∧
    published[token]? = some ⟨common snapshot, completed, .finished (.ok rows)⟩ ∧
    original = (ack token (common snapshot) 0 rows.size).encode ∧
    payload = original ∧
    ReceiptAt host link token snapshot.requests.size sent received payload a b published (common snapshot) rows

/-- The registered calls determine a concrete solve, commit, Finish
response and an ordered history of Read copies on the same table. -/
public theorem Exchange.confirmed
    (linked : Exchange host link call token snapshot inputs before after payload extent)
    (order : inputs.flatten = snapshot.requests.toList)
    (inputCodec : ∀ part ∈ inputs, Grpc.decodeRequestBatch snapshot.resources
      (Client.encode snapshot part) = .ok part.toArray) :
    ∃ first last rows,
      Computed host link token snapshot before after payload first last rows ∧
      Confirmed host.policy host.planner call token snapshot inputs after extent first last rows payload := by
  obtain ⟨start, opened, reply, ready, a, issued, appended, b, original, _, _, _, _, _,
    pages, found, invoked, cover, continuous⟩ := linked
  obtain ⟨header, rows, receipt, encoded⟩ := Listener.finish invoked
  cases receipt with
  | retained applied => exact (receiving (host := host) found applied.2.1).elim
  | @computed parts first last now held completed published permit solved commit =>
    obtain ⟨edits, path⟩ := continuous _ _ _ _ _ _ _ _ _ permit solved commit
    have stored := Server.published (commit_ok permit.2.1) edits (commit_ok commit.2.1)
    obtain ⟨same, matched, final, sent⟩ := path.sent invoked encoded stored
    obtain ⟨rfl, _, _, assembled⟩ := appended.assembled order inputCodec issued permit.2.1
    exact ⟨first, last, rows, ⟨a, b, original, parts, now, held, completed, published,
      invoked, permit, assembled, solved, edits, commit, stored, encoded, same, matched⟩, start, opened, reply, ready, beforeEdit host.table a, now, common snapshot,
      parts, held, beforeEdit host.table last, completed, published, pages.map ReadReply.event, final,
      issued, appended, permit.2.1, solved, edits, commit.2.1, sent, cover.paired⟩

end Server

namespace Client

open Hydra.Protocol.Placement.Upload
open Hydra.Scheduler.Grpc (callNativeBefore headerValues)
open Hydra.Scheduler.Grpc.Unary (received)

/-- Exactly one extra invocation on a transport error from Finish.
The second result is final, including a second transport failure. -/
public theorem retryFinish_step (peer : Endpoint) (d : Nat) (method : String) (bytes : ByteArray)
    (a : World) :
    retryFinish peer d method bytes a =
      match peer d method bytes a with
      | .ok (.error (.transport cause)) b =>
        if method = "Finish" then peer d method bytes b else .ok (.error (.transport cause)) b
      | result => result := by
  unfold retryFinish
  split
  · rename_i finish
    cases hcall : peer d method bytes a with
    | error => rw [Hydra.WP.EIO.bind_of_error _ hcall]
    | ok result =>
      rw [Hydra.WP.EIO.bind_of_ok _ hcall]
      cases result with
      | ok => exact eio_pure_refl _ _
      | error cause =>
        cases cause <;> first | exact eio_pure_refl _ _ | rfl
  · rename_i other
    cases peer d method bytes a with
    | error => rfl
    | ok result =>
      cases result with
      | ok => rfl
      | error cause =>
        cases cause <;> rfl

/-- The original call or one transport failure followed by the exact
same call. Even the failure need not have reached a listener. -/
public def FinishGap (call : Read.Call) (bytes : ByteArray) (a b : World) : Prop :=
  a = b ∨ ∃ cause, call "Finish" bytes a = .ok (.error (.transport cause)) b

/-- A successful Finish has a final attempt sending exactly the original
bytes and using the original deadline. -/
public theorem retryFinish_ok {peer : Endpoint} {d : Nat} {bytes payload : ByteArray} {a b : World}
    (ok : retryFinish peer d "Finish" bytes a = .ok (.ok payload) b) :
    ∃ sent, FinishGap (peer d) bytes a sent ∧ peer d "Finish" bytes sent = .ok (.ok payload) b := by
  simp only [retryFinish, ↓reduceIte] at ok
  obtain ⟨result, mid, first, rest⟩ := io_bind_ok.mp ok
  cases result with
  | ok value =>
    obtain ⟨hr, rfl⟩ := eio_pure_ok rest
    cases hr
    exact ⟨a, .inl rfl, first⟩
  | error cause =>
    cases cause <;> try cases (eio_pure_ok rest).1
    exact ⟨mid, .inr ⟨_, first⟩, rest⟩

private theorem appends_retry {peer : Endpoint} {d : Nat} {token : String} {snapshot : Snapshot}
    {offset inputs a b}
    (calls : Appends (retryFinish peer d) token snapshot offset a inputs b) :
    Appends (peer d) token snapshot offset a inputs b := by
  induction calls with
  | nil => exact .nil
  | cons positive accepted _ ih => exact .cons positive accepted ih

open Read (loop)

private theorem reads_retry (peer : Endpoint) (d : Nat) (token : String)
    (snapshot : Snapshot) (extent : Nat) :
    Read.readPlan (retryFinish peer d) token snapshot extent =
      Read.readPlan (peer d) token snapshot extent := by
  suffices ∀ fuel rows,
      (loop extent rows fuel { call := retryFinish peer d, token, snapshot }).run =
      (loop extent rows fuel { call := peer d, token, snapshot }).run from this extent #[]
  intro fuel
  induction fuel with
  | zero => intro rows; rfl
  | succ fuel ih =>
    intro rows
    conv_lhs => unfold loop
    conv_rhs => unfold loop
    dsimp only
    split
    · rfl
    · simp only [Read.callMethod, ReaderT.bind, Bind.bind]
      have hRead : retryFinish peer d "Read" = peer d "Read" := by
        funext bytes
        simp [retryFinish]
      rw [hRead]
      congr 2
      funext a
      have hOf : ∀ {α} (e : Except PlanError α),
          (MonadExcept.ofExcept e : Read.UploadM α) { call := retryFinish peer d, token, snapshot } =
          (MonadExcept.ofExcept e : Read.UploadM α) { call := peer d, token, snapshot } := by
        intro α e; cases e <;> rfl
      rw [hOf]
      congr 2
      funext pair
      rw [hOf]
      congr 2
      funext next
      exact ih next

/-- Native client observations on a single configured route. The gap
between the last Append and the delivered Finish may include a failed
attempt. Listener history and codec fidelity still require evidence. -/
public def Registered (name : String) (address : Std.Net.SocketAddressV4)
    (deadline : Nat) (limits : Envelope.Limits) (snapshot : Snapshot)
    (plan : Snapshot.Plan) (before after : World)
    (gap : ByteArray → World → World → Prop) : Prop :=
    let peer : Endpoint := fun d => Grpc.unaryPayloadBefore name address d limits service
    let call := peer deadline
    ∃ token inputs outputs opened sealed sent startRead lastRead reply fields,
      Acknowledged call "Begin" (header snapshot).encode before
        ⟨token, snapshot.id, toString 0, toString snapshot.requests.size⟩ opened ∧
      Appends call token snapshot 0 opened inputs sealed ∧
      gap (UploadPosition.encode ⟨token, toString snapshot.requests.size⟩) sealed sent ∧
      callNativeBefore name address deadline limits service "Finish"
        (UploadPosition.encode ⟨token, toString snapshot.requests.size⟩) sent =
          .ok (.ok reply) startRead ∧
      (reply.status.code == .ok) = true ∧
      headerValues reply.trailers "grpc-status" == #[_root_.Grpc.Metadata.ascii "0"] ∧
      reply.message.size ≤ limits.replyBytes ∧
      decodeAck reply.message = .ok ⟨token, snapshot.id, toString 0, toString plan.selected.size⟩ ∧
      Proto.Wire.decodeFields (Bytes.Slice.ofByteArray reply.message) = .ok fields ∧
      Proto.Wire.fieldString? fields 3 = some (toString 0) ∧
      Proto.Wire.fieldString? fields 4 = some (toString plan.selected.size) ∧
      Read.Trace call token snapshot 0 startRead outputs lastRead ∧
      Response.reconstruct token snapshot plan.selected.size outputs = .ok plan ∧
      Cleanup peer deadline token lastRead after ∧
      let events := Session.history snapshot token plan.selected.size inputs (outputs.map (·.rows.toList)) plan
      (Session.caller snapshot).MTr .ready events (.done plan) ∧
      ∀ host link,
        Server.Exchange host link call token snapshot inputs sent startRead reply.message plan.selected.size →
        (∀ part ∈ inputs, Grpc.decodeRequestBatch snapshot.resources
          (encode snapshot part) = .ok part.toArray) →
        (∀ first last rows,
          Server.Computed host link token snapshot sent startRead reply.message first last rows →
          let response := Server.ack token (Server.common snapshot) 0 rows.size
          decodeAck response.encode = .ok response) →
        (0 < plan.selected.size → ∀ first last candidate,
          host.planner snapshot first = .ok (.ok candidate) last →
          snapshot.Valid candidate → Delivery.Codec snapshot candidate) →
        ∃ first last,
          Server.Computed host link token snapshot sent startRead reply.message first last
            (Delivery.encodeRows plan) ∧
          host.planner snapshot first = .ok (.ok plan) last ∧
          (Global.service (fun s p => host.planner s first = .ok (.ok p) last) snapshot plan).MTr .ready
            events (.done plan) ∧ Global.Projects snapshot events

private theorem registered {name : String} {address : Std.Net.SocketAddressV4}
    {deadline : Nat} {limits : Envelope.Limits} {snapshot : Snapshot}
    {plan : Snapshot.Plan} {before after : World} {gap : ByteArray → World → World → Prop}
    {token : String} {inputs : List (List Snapshot.Request)} {extent : Nat}
    {opened sealed sent startRead lastRead : World} {payload : ByteArray}
    (bound : extent ≤ snapshot.requests.size)
    (beginCall : Acknowledged (unaryPayloadBefore name address deadline limits service)
      "Begin" (header snapshot).encode before
      ⟨token, snapshot.id, toString 0, toString snapshot.requests.size⟩ opened)
    (appends : Appends (unaryPayloadBefore name address deadline limits service)
      token snapshot 0 opened inputs sealed)
    (assembled : assemble ⟨snapshot.id, snapshot.resources, snapshot.requests.size⟩
      (position inputs) = some snapshot)
    (gapOk : gap (UploadPosition.encode ⟨token, toString snapshot.requests.size⟩) sealed sent)
    (finishCall : unaryPayloadBefore name address deadline limits service "Finish"
      (UploadPosition.encode ⟨token, toString snapshot.requests.size⟩) sent = .ok (.ok payload) startRead)
    (decoded : decodeAck payload = .ok ⟨token, snapshot.id, toString 0, toString extent⟩)
    (read : Read.readPlan (unaryPayloadBefore name address deadline limits service)
      token snapshot extent startRead = .ok (.ok plan) lastRead)
    (cleanup : Cleanup (fun d => unaryPayloadBefore name address d limits service)
      deadline token lastRead after) :
    Registered name address deadline limits snapshot plan before after gap := by
  obtain ⟨outputs, trace, accepted⟩ := Read.readPlan_trace read
  obtain ⟨aligned, ordered, count, id, valid⟩ := Response.reconstruct_exact accepted
  subst extent
  dsimp only [unaryPayloadBefore] at finishCall
  split at finishCall
  · cases (eio_pure_ok finishCall).1
  obtain ⟨reply, ran, status, trailers, limit, rfl⟩ := received finishCall
  obtain ⟨_, fields, parsed, low, high⟩ := count_fields decoded
  have client := Session.history_trace (token := token) assembled appends.positive bound
    (reads_positive aligned) (by simpa only [List.flatMap_def] using ordered) rfl id valid
  refine ⟨token, inputs, outputs, opened, sealed, sent, startRead, lastRead, reply, fields,
    beginCall, appends, gapOk, ran, status, trailers, limit, decoded, parsed, low, high, trace, accepted, cleanup, client, ?_⟩
  intro host link exchange inputCodec responseCodec selectionCodec
  have order := Session.input_order assembled
  obtain ⟨first, last, rows, computed, proof⟩ := exchange.confirmed order inputCodec
  obtain ⟨_, planned⟩ := proof.recovered decoded order inputCodec (responseCodec first last rows computed) read
    (fun positive => selectionCodec positive first last)
  have exactRows : rows = Delivery.encodeRows plan := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, same, solved, _⟩ := computed
    obtain ⟨_, _, formed, result, _, encoded, _⟩ := Server.solve_ok solved
    cases same.symm.trans formed
    rw [planned] at result
    cases result
    exact encoded
  have serviceRun := (Global.lift_trace (produces := fun s p => host.planner s first = .ok (.ok p) last)
    (retained := plan) client ⟨planned, rfl⟩).1
  exact ⟨first, last, exactRows ▸ computed, planned, serviceRun, (Global.exchange_trace serviceRun).2.2⟩

/-- On a successful native upload, the Finish count comes from this
invocation. Given the input and transport pairing, it equals the number
of rows from the actual solve, even when a retained Finish supplied the
reply and even when there were no Reads. No cleanup receipt is assumed. -/
public theorem planBefore_registered {name : String} {address : Std.Net.SocketAddressV4}
    {deadline : Nat} {limits : Envelope.Limits} {snapshot : Snapshot}
    {plan : Snapshot.Plan} {before after : World}
    (ok : planBefore name address deadline snapshot limits before = .ok (.ok plan) after) :
    Registered name address deadline limits snapshot plan before after (fun _ a b => a = b) := by
  unfold planBefore at ok
  split at ok
  · cases (eio_pure_ok ok).1
  obtain ⟨_, token, extent, startRead, lastRead, submitted, read, cleanup⟩ := run_success ok
  obtain ⟨_, bound, opened, sealed, inputs, beginCall, appends, assembled,
    payload, finishCall, decoded⟩ := submitted
  exact registered bound beginCall appends assembled rfl finishCall decoded read cleanup

/-- With explicit retry, the successful Finish either followed the last
Append immediately or followed one transport error on identical bytes,
endpoint and deadline. Both cases use the successful attempt's own IO
boundaries to link the listener history and reconstruct the plan. -/
public theorem planWithFinishRetryBefore_registered {name : String} {address : Std.Net.SocketAddressV4}
    {deadline : Nat} {limits : Envelope.Limits} {snapshot : Snapshot}
    {plan : Snapshot.Plan} {before after : World}
    (ok : planWithFinishRetryBefore name address deadline snapshot limits before = .ok (.ok plan) after) :
    Registered name address deadline limits snapshot plan before after
      (FinishGap (unaryPayloadBefore name address deadline limits service)) := by
  unfold planWithFinishRetryBefore at ok
  split at ok
  · cases (eio_pure_ok ok).1
  obtain ⟨_, token, extent, startRead, lastRead, submitted, read, cleanup⟩ := run_success ok
  obtain ⟨_, bound, opened, sealed, inputs, beginCall, appends, assembled,
    payload, finishCall, decoded⟩ := submitted
  obtain ⟨sent, gap, last⟩ := retryFinish_ok finishCall
  rw [reads_retry] at read
  obtain ⟨now, mid, reply, clock, released⟩ := cleanup
  exact registered bound beginCall (appends_retry appends) assembled gap last decoded read
    ⟨now, mid, reply, clock, released⟩

end Client
end Hydra.Scheduler.Grpc.Upload
