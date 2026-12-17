module

public import HydraEvaluationLinux.ManagedIets.Detached
public import HydraEvaluationSQLite.Journal
import all HydraEvaluationLinux.ManagedIets.Detached
import all HydraEvaluationLinux.ManagedIets
import all HydraEvaluationApi.Capture
import all HydraEvaluation.DerivationPublication
import all HydraEvaluationSQLite.Journal
import all HydraEvaluationApi.JournalAuthority
import HydraFoundation.EST
import all Init.System.ST
import all Init.System.IO

/-! The detached callback checks an existing begin in the same protected
journal as the service handle. A matching source does not reveal whether a
producer or prelaunch refusal won. After a miss, the detached owner
checks the decision again at the protected begin. -/

namespace Hydra.Evaluator.ManagedIets.Detached

open Journal
local notation "Token" => ST.Internal.Void IO.RealWorld

variable {authority : Authority} {id : JournalAuthority.Id}
  {handle : SQLiteJournal.Protected id} {o s t u v : Token}
  {attempt : Attempt} {page : Page ByteArray ByteArray ByteArray}

open DerivationPublication in
/-- Even a returned rejection for a selected positive follows a verified
publication of that exact report. The underlying append receives the
original bytes and position and determines the entire verdict. -/
public theorem beforeAppend_selected {config : DerivationPublication.Config} {cap : Option Nat}
    {store : Store ByteArray ByteArray ByteArray} {attempt ordinal bytes report raw verdict}
    {s t : ST.Internal.Void IO.RealWorld}
    (decoded : IetsJournal.decodeReport bytes = .ok (report, raw))
    (positive : report.result.isOk = true)
    (selected : config.selections.any (·.name == report.name) = true)
    (done : (beforeAppend config cap store).append attempt ordinal bytes s = .ok verdict t) :
    ∃ u, publish config report s = .ok .verified u ∧ store.append attempt ordinal bytes u = .ok verdict t := by
  simp only [beforeAppend, decoded] at done
  split at done
  · cases done
  erw [Hydra.EST.bind_of_ok _ (show IO.ofExcept (Except.ok (ε := String) (report, raw)) s =
    .ok (report, raw) s from rfl)] at done
  simp only [positive, selected, Bool.and_self, ↓reduceIte] at done
  obtain ⟨result, u, verified, appended⟩ := Hydra.EST.bind_ok.mp done
  cases result with
  | skipped => cases appended
  | verified => exact ⟨u, verified, appended⟩

private theorem lookup
    (opened : SQLiteJournal.openProtected authority.sqlite authority.database id o = .ok handle s)
    (read : handle.store.reader.readPage attempt 0 1 u = .ok (.page page) v) :
    SQLiteJournal.readBeginSource authority.sqlite authority.database (some id) attempt u =
      .ok (some page.source) v := by
  unfold SQLiteJournal.openProtected at opened
  obtain ⟨journal, _, got, wrapped⟩ := Hydra.EST.bind_ok.mp opened
  cases wrapped
  unfold SQLiteJournal.Protected.store at read
  rw [JournalAuthority.Box.get_wrap] at read
  unfold SQLiteJournal.openAt at got
  obtain ⟨_, _, _, ret⟩ := Hydra.EST.bind_ok.mp got
  cases ret
  unfold SQLiteJournal.readBeginSource
  erw [Hydra.EST.bind_of_ok _ read]
  rfl

private theorem operation_roundtrip (op : ByteArray) :
    ByteArray.mk ((op.data.map UInt8.toNat).map UInt8.ofNat) = op := by
  cases op
  simp [Array.map_map, Function.comp_def]

/-- A hit on the begin lookup decides replay or conflict using the
entire profile binding and operation token. The call returns at the
lookup's final state, without submitting a new capture. -/
public theorem Authority.retained {nonce : String}
    (opened : SQLiteJournal.openProtected authority.sqlite authority.database id o = .ok handle s)
    (generated : freshNonce t = .ok nonce u)
    (read : handle.store.reader.readPage attempt 0 1 u = .ok (.page page) v)
    (publication : Option DerivationPublication.Config)
    (telemetry : Option Telemetry.Config) (staging : Array InputStaging.Route) (cap : Option Nat)
    (operation : ByteArray) (profile : Profiles.Profile) (exe : String) :
    authority.start publication (some id) telemetry staging cap attempt profile exe operation t =
      .ok (if page.source == Profiles.journalBinding (profile.binding exe) (some operation)
        then .replayed else .conflict) v := by
  unfold Authority.start startWith
  simp only [Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  erw [Hydra.EST.bind_of_ok _ generated]
  erw [Hydra.EST.bind_of_ok _ (lookup opened read)]
  simp only [Handoff.source, operation_roundtrip]
  rfl

/-- With two well-formed tokens, replay of a retained attributed binding
identifies both the operation and the configured profile bytes. -/
public theorem Authority.replayed_iff {nonce : String} {binding token operation : ByteArray}
    (opened : SQLiteJournal.openProtected authority.sqlite authority.database id o = .ok handle s)
    (generated : freshNonce t = .ok nonce u)
    (read : handle.store.reader.readPage attempt 0 1 u = .ok (.page page) v)
    (bound : page.source = Profiles.journalBinding binding (some token))
    (original : Profiles.validOperation token) (valid : Profiles.validOperation operation)
    (publication : Option DerivationPublication.Config)
    (telemetry : Option Telemetry.Config) (staging : Array InputStaging.Route) (cap : Option Nat)
    (profile : Profiles.Profile) (exe : String) :
    authority.start publication (some id) telemetry staging cap attempt profile exe operation t =
      .ok .replayed v ↔ binding = profile.binding exe ∧ token = operation := by
  rw [Authority.retained opened generated read, bound]
  constructor
  · intro hit
    split at hit
    · rename_i same
      exact Profiles.journalBinding_attributed_eq original valid (eq_of_beq same)
    · cases hit
  · rintro ⟨rfl, rfl⟩
    simp

section Owner

open Lean

variable {c : Authority} {file wire : String} {got : Attempt} {profile : Profiles.Profile} {exe : String} {op : ByteArray}
  {result : Profiles.CaptureResult}

/-- Decode the file actually read by the capture owner against the protected
request. Transmission of these bytes from the service is a separate premise. -/
public def Authority.Supplied (c : Authority) (id : JournalAuthority.Id) (file wire : String)
    (attempt : Attempt) (profile : Profiles.Profile) (exe : String) (op : ByteArray) (s : Token) : Prop :=
  ∃ u nonce publication telemetry staging cap,
    IO.FS.readFile ⟨file⟩ s = .ok wire u ∧
    (Json.parse wire).bind fromJson? = .ok (⟨c, attempt.invocation, attempt.number, profile,
      exe, op.data.map UInt8.toNat, nonce, publication, some id.val, telemetry, staging, cap⟩ : Handoff)

private abbrev Observer := Option (Task (Except IO.Error Unit))

/-- A failed begin, conflict or replay ends this capture before the backend.
Only creation allows the run to continue. -/
@[expose] public def Permits (decision : Except IO.Error BeginResult) (result : Profiles.CaptureResult) : Prop :=
  match decision with
  | .error e => result = .error (.beginFailed e)
  | .ok .replayed => result = .ok .existing
  | .ok .conflict => result = .error .beginConflict
  | .ok .created => True

private def cleanup (observer : IO.Ref Observer) : BaseIO Unit := do
  if let some task ← observer.get then IO.cancel task

private def acknowledging (begin : IO BeginResult) (publish : BeginResult → IO Unit) : IO BeginResult := do
  let result ← begin
  try publish result catch error =>
    discard (IO.eprintln s!"unable to acknowledge managed capture: {error}").toBaseIO
  return result

/-- After a noncreating begin the remaining effects are those of the
best-effort acknowledgement and observer cleanup for this same handoff. -/
public def Stopped (wire : String) (begin : IO BeginResult) (s t : Token) : Prop :=
  ∃ request : Handoff, (Json.parse wire).bind fromJson? = .ok request ∧
    let observer := IO.mkRef (none : Observer) s
    let reply := (acknowledging begin (request.acknowledge wire)).toBaseIO observer.state
    (cleanup observer.val reply.state).state = t

private theorem seal_trace {Event Outcome : Type}
    {store : Store ByteArray ByteArray ByteArray} {src n} {outcome : Outcome}
    {run : (Event → IO Unit) → IO Outcome} {encode : Event → ByteArray}
    {marker : Outcome → Option ByteArray}
    (ok : (Capture.runStream store attempt src run encode marker s).val =
      .ok (.sealed n outcome)) :
    ∃ bytes a b receipt, marker outcome = some bytes ∧
      store.seal attempt ⟨n, bytes⟩ a = .ok receipt b ∧
      (receipt = .sealed ∨ receipt = .replayed) := by
  have base {α β} (f : BaseIO α) (g : α → BaseIO β) (q : Token) :
      (f >>= g) q = g (f q).val (f q).state := rfl
  have ret {α} (a : α) (q : Token) : (pure a : BaseIO α) q = ⟨a, q⟩ := rfl
  unfold Capture.runStream at ok
  simp only [base] at ok
  generalize (store.begin attempt src).toBaseIO s = answer at ok
  rcases answer with ⟨(_ | (_ | _ | _)), u⟩ <;> simp only [base, ret] at ok <;> try cases ok
  generalize (run _).toBaseIO _ = evaluated at ok
  generalize (ST.Ref.get (_ : IO.Ref (Option Capture.Error)) : BaseIO (Option Capture.Error)) _ = failed at ok
  rcases failed with ⟨(_ | _), v⟩ <;> simp only [base, ret] at ok <;> try cases ok
  rcases evaluated with ⟨(_ | value), _⟩ <;> simp only [base, ret] at ok <;> try cases ok
  cases marked : marker value with
  | none => rw [marked] at ok; cases ok
  | some bytes =>
    simp only [marked, base, EIO.toBaseIO] at ok
    generalize (ST.Ref.get (IO.mkRef 0 u).val : BaseIO Nat) v = counted at ok
    cases response : store.seal attempt ⟨counted.val, bytes⟩ counted.state with
    | error => rw [response] at ok; cases ok
    | ok receipt b =>
      rw [response] at ok
      cases receipt <;> cases ok
      · exact ⟨bytes, _, b, _, marked, response, .inl rfl⟩
      · exact ⟨bytes, _, b, _, marked, response, .inr rfl⟩

/-- The capture result hides the optional unit. Keep both possibilities
when identifying the acknowledged bytes at the protected store. -/
public def Acknowledged (store : Store ByteArray ByteArray ByteArray)
    (attempt : Attempt) (src : ByteArray) (n : Nat) (outcome : Except Iets.RunError Unit) : Prop :=
  ∃ marker bytes a b receipt, IetsJournal.observeTerminal outcome = some marker ∧
    (bytes = marker ∨ ∃ unit, IetsJournal.encodeJoined attempt src unit marker = some bytes) ∧
    store.seal attempt ⟨n, bytes⟩ a = .ok receipt b ∧
    (receipt = .sealed ∨ receipt = .replayed)

private theorem capture_seal {cfg : Configuration} {store : Store ByteArray ByteArray ByteArray}
    {src args telemetry provider prepare identity n outcome}
    (run : (liftM (capture cfg store attempt src exe args telemetry provider prepare identity) :
      IO Profiles.CaptureResult) s = .ok (.ok (.sealed n outcome)) t) :
    Acknowledged store attempt src n outcome := by
  change BaseIO.toEIO (capture cfg store attempt src exe args telemetry provider prepare identity) s = _ at run
  unfold BaseIO.toEIO at run
  split at run
  rename_i eq
  cases run
  have ok := congrArg ST.Out.val eq
  have base {α β} (f : BaseIO α) (g : α → BaseIO β) (q : Token) :
      (f >>= g) q = g (f q).val (f q).state := rfl
  unfold capture Capture.run at ok
  simp only [base] at ok
  generalize h : Capture.runStream store attempt src _ _ _ _ = answer at ok
  generalize (ST.Ref.get (_ : IO.Ref Observer) : BaseIO Observer) _ = task at ok
  rcases answer with ⟨(_ | (_ | ⟨_, value, unit⟩ | _)), _⟩ <;>
    rcases task with ⟨(_ | _), _⟩ <;> cases ok
  all_goals
    obtain ⟨bytes, a, b, receipt, marked, ack, accepted⟩ := seal_trace (congrArg ST.Out.val h)
    dsimp only at marked
    cases logical : IetsJournal.observeTerminal outcome with
    | none => rw [logical] at marked; cases marked
    | some marker =>
      rw [logical] at marked
      refine ⟨marker, bytes, a, b, receipt, logical, ?_, ack, accepted⟩
      cases unit with
      | none => cases marked; exact .inl rfl
      | some name => exact .inr ⟨name, marked⟩

private theorem acknowledged_at {j : Store ByteArray ByteArray ByteArray} {key : String}
    {publication : Option DerivationPublication.Config} {cap : Option Nat} {src n outcome}
    {wrapped : Store ByteArray ByteArray ByteArray}
    (same : wrapped.seal = (SQLiteJournal.withAdmission c.sqlite c.database (some id) cap
      (publication.elim j fun p => DerivationPublication.onAppend p key j)).seal)
    (accepted : Acknowledged wrapped attempt src n outcome) :
    Acknowledged j attempt src n outcome := by
  obtain ⟨marker, bytes, a, b, receipt, observed, encoded, sealed, good⟩ := accepted
  have preserve : (publication.elim j fun p => DerivationPublication.onAppend p key j).seal =
      j.seal := by
    cases publication with
    | none => rfl
    | some p =>
      change (DerivationPublication.onAppend p key j).seal = _
      unfold DerivationPublication.onAppend
      split <;> rfl
  rw [same] at sealed
  cases cap with
  | none =>
    simp only [SQLiteJournal.withAdmission, preserve] at sealed
    exact ⟨marker, bytes, a, b, receipt, observed, encoded, sealed, good⟩
  | some limit =>
    simp only [SQLiteJournal.withAdmission, preserve] at sealed
    obtain ⟨result, x, _, sealed⟩ := Hydra.EST.bind_ok.mp sealed
    split at sealed
    · cases sealed
      simp at good
    obtain ⟨size, y, _, sealed⟩ := Hydra.EST.bind_ok.mp sealed
    unfold SQLiteJournal.admit at sealed
    split at sealed
    · exact ⟨marker, bytes, y, b, receipt, observed, encoded, sealed, good⟩
    · cases sealed

private theorem captured {cfg : Configuration} {store : Store ByteArray ByteArray ByteArray}
    {src args telemetry provider prepare identity}
    (run : (liftM (capture cfg store attempt src exe args telemetry provider prepare identity) :
      IO Profiles.CaptureResult) s = .ok result t) :
    let observer := IO.mkRef (none : Observer) s
    let reply := (store.begin attempt src).toBaseIO observer.state
    Permits reply.val result ∧
      (reply.val ≠ .ok .created → (cleanup observer.val reply.state).state = t) := by
  have val {α} (action : BaseIO α) (v : α)
      (h : (liftM action : IO α) s = .ok v t) : (action s).val = v ∧ (action s).state = t := by
    change BaseIO.toEIO action s = _ at h
    unfold BaseIO.toEIO at h
    split at h
    rename_i eq
    cases h
    rw [eq]
    exact ⟨rfl, rfl⟩
  obtain ⟨a, b⟩ := val _ _ run
  dsimp only
  rw [← a, ← b]
  unfold capture Capture.run Capture.runStream
  have base {α β} (f : BaseIO α) (g : α → BaseIO β) (q : Token) :
      (f >>= g) q = g (f q).val (f q).state := rfl
  simp only [base]
  generalize (store.begin attempt src).toBaseIO (IO.mkRef (none : Observer) s).state = answer
  rcases answer with ⟨(_ | (_ | _ | _)), u⟩
  case ok.created => exact ⟨True.intro, fun h => (h rfl).elim⟩
  all_goals have ret {α} (a : α) (q : Token) : (pure a : BaseIO α) q = ⟨a, q⟩ := rfl
  all_goals simp only [Permits, ret, cleanup, base]
  all_goals
    cases ((ST.Ref.get (IO.mkRef (none : Observer) s).val : BaseIO Observer) u).val <;> exact ⟨rfl, fun _ => rfl⟩

private theorem acknowledge_val (begin : IO BeginResult) (publish : BeginResult → IO Unit) (q : Token) :
    ((acknowledging begin publish).toBaseIO q).val = (begin.toBaseIO q).val := by
  unfold acknowledging EIO.toBaseIO
  have catch_apply (f : IO Unit) (g : IO.Error → IO Unit) (q : Token) :
      (tryCatch f g) q = match f q with
        | .ok v t => EST.Out.ok v t
        | .error e t => g e t := by
    change EST.tryCatch f g q = _
    unfold EST.tryCatch
    cases f q <;> rfl
  erw [EST.bind_apply]
  cases h : begin q with
  | error => rfl
  | ok b u =>
    dsimp only
    erw [EST.bind_apply, catch_apply]
    cases hp : publish b u <;> rfl

private theorem same_begin (j : Store ByteArray ByteArray ByteArray)
    (publication : Option DerivationPublication.Config) (key : String) :
    (publication.elim j fun p => DerivationPublication.onAppend p key j).begin = j.begin := by
  cases publication with
  | none => rfl
  | some p =>
    change (DerivationPublication.onAppend p key j).begin = _
    unfold DerivationPublication.onAppend
    split <;> rfl

private theorem owner
    (fileRead : c.Supplied id file wire attempt profile exe op s)
    (done : execute file s = .ok (got, result) t) :
    got = attempt ∧ ∃ w x handle y,
      IO.FS.removeFile ⟨file⟩ w = .ok () x ∧
      SQLiteJournal.openProtected c.sqlite c.database id x = .ok handle y ∧
      let begin := handle.store.begin attempt (Profiles.journalBinding (profile.binding exe) (some op))
      let decision := (begin.toBaseIO (IO.mkRef (none : Option (Task (Except IO.Error Unit))) y).state).val
      Permits decision result ∧ (decision ≠ .ok .created → Stopped wire begin y t) ∧
      ∀ n outcome, result = .ok (.sealed n outcome) →
        Acknowledged handle.store attempt (Profiles.journalBinding (profile.binding exe) (some op)) n outcome := by
  obtain ⟨u, nonce, publication, telemetry, staging, cap, read, decoded⟩ := fileRead
  unfold execute at done
  erw [EST.bind_of_ok _ read] at done
  rw [decoded] at done
  have pureReq {α : Type} (a : α) (q : Token) : IO.ofExcept (Except.ok (ε := String) a) q = .ok a q := rfl
  erw [EST.bind_of_ok _ (pureReq _ u)] at done
  obtain ⟨provider, v, valid, done⟩ := EST.bind_ok.mp done
  obtain ⟨prepare, w, ready, done⟩ := EST.bind_ok.mp done
  dsimp only at done
  split at done
  case isFalse => cases done
  obtain ⟨_, x, removed, done⟩ := EST.bind_ok.mp done
  have parsed : JournalAuthority.parse id.val = .ok id := by
    simp [JournalAuthority.parse, id.property]
  rw [parsed] at done
  erw [EST.bind_of_ok _ (pureReq id x)] at done
  obtain ⟨handle, y, opened, done⟩ := EST.bind_ok.mp done
  erw [EST.bind_of_ok _ (show (pure _ : IO (_ × _)) y = .ok _ y from rfl)] at done
  obtain ⟨res, z, run, returned⟩ := EST.bind_ok.mp done
  cases returned
  unfold Handoff.source Handoff.attempt at run
  dsimp only at run
  have h := captured run
  simp only [operation_roundtrip, same_begin] at h
  erw [acknowledge_val] at h
  refine ⟨rfl, w, x, handle, y, removed, opened, h.1, fun missed => ⟨_, decoded, h.2 missed⟩, ?_⟩
  rintro n outcome rfl
  have ack := capture_seal run
  simp only [operation_roundtrip] at ack
  exact acknowledged_at (c := c) (id := id) (publication := publication) (key := profile.key)
    (cap := cap) rfl ack

/-- The protected owner consumes the supplied file and uses the selected
database for this attempt and the full attributed binding. On replay,
conflict or error the IO state is exactly the one after handling the begin
and closing out the observer, even if acknowledgement failed. -/
public theorem Authority.admission
    (fileRead : c.Supplied id file wire attempt profile exe op s)
    (done : execute file s = .ok (got, result) t) :
    got = attempt ∧ ∃ w x handle y,
      IO.FS.removeFile ⟨file⟩ w = .ok () x ∧
      SQLiteJournal.openProtected c.sqlite c.database id x = .ok handle y ∧
      let begin := handle.store.begin attempt (Profiles.journalBinding (profile.binding exe) (some op))
      let decision := (begin.toBaseIO (IO.mkRef (none : Option (Task (Except IO.Error Unit))) y).state).val
      Permits decision result ∧ (decision ≠ .ok .created → Stopped wire begin y t) := by
  obtain ⟨key, w, x, h, y, removed, opened, permits, stopped, _⟩ := owner fileRead done
  exact ⟨key, w, x, h, y, removed, opened, permits, stopped⟩

/-- A returned seal requires creation and an accepted terminal write on
the very same protected handle. An existing seal can answer the write.
The caller must establish journal continuity between the two transactions. -/
public theorem Authority.seal_acknowledged {n outcome}
    (fileRead : c.Supplied id file wire attempt profile exe op s)
    (done : execute file s = .ok (got, .ok (.sealed n outcome)) t) :
    got = attempt ∧ ∃ x handle y z,
      SQLiteJournal.openProtected c.sqlite c.database id x = .ok handle y ∧
      handle.store.begin attempt (Profiles.journalBinding (profile.binding exe) (some op))
        (IO.mkRef (none : Option (Task (Except IO.Error Unit))) y).state = .ok .created z ∧
      Acknowledged handle.store attempt (Profiles.journalBinding (profile.binding exe) (some op)) n outcome := by
  obtain ⟨eq, _, x, h, y, _, opened, allowed, _, accepted⟩ := owner fileRead done
  refine ⟨eq, x, h, y, ?_⟩
  unfold EIO.toBaseIO at allowed
  split at allowed
  · rename_i decision z begin
    cases decision <;> simp [Permits] at allowed
    exact ⟨z, opened, begin, accepted _ _ rfl⟩
  · simp [Permits] at allowed

/-- A sealed capture needs a fresh protected begin. It does not by itself
establish a successful launch, a manager join or a charge release. -/
public theorem Authority.sealed {n outcome}
    (fileRead : c.Supplied id file wire attempt profile exe op s)
    (done : execute file s = .ok (got, .ok (.sealed n outcome)) t) :
    got = attempt ∧ ∃ x handle y z,
      SQLiteJournal.openProtected c.sqlite c.database id x = .ok handle y ∧
      handle.store.begin attempt (Profiles.journalBinding (profile.binding exe) (some op))
        (IO.mkRef (none : Option (Task (Except IO.Error Unit))) y).state = .ok .created z := by
  obtain ⟨eq, x, h, y, z, opened, begin, _⟩ := Authority.seal_acknowledged fileRead done
  exact ⟨eq, x, h, y, z, opened, begin⟩

/-- Physical premise for the protected SQLite writer. Project the committed
begin and prelaunch requests at this attempt, in transaction order, to
their source bytes. The insert changes a row precisely on an empty prefix.
Neither the read-only probe nor the order of service submissions fixes this
prefix. -/
public def Authority.ReplyAt (c : Authority) (id : JournalAuthority.Id)
    (attempt : Attempt) (src : ByteArray) (y : Token) (prior : List ByteArray) : Prop :=
  let receipt := match prior with
    | [] => "created"
    | first :: _ => if first == src then "replayed" else "conflict"
  ∃ z, JournalAuthority.SQLite.transaction c.sqlite c.database (some id)
    (SQLiteJournal.beginSql attempt src) (write := true) (readOnly := false)
    (IO.mkRef (none : Observer) y).state = .ok receipt z

private theorem protected_begin {x y : Token} {h : SQLiteJournal.Protected id}
    (opened : SQLiteJournal.openProtected c.sqlite c.database id x = .ok h y) :
    h.store.begin = SQLiteJournal.beginAttempt c.sqlite c.database (some id) := by
  unfold SQLiteJournal.openProtected at opened
  obtain ⟨journal, _, gotJournal, wrapped⟩ := Hydra.EST.bind_ok.mp opened
  cases wrapped
  unfold SQLiteJournal.Protected.store
  rw [JournalAuthority.Box.get_wrap]
  unfold SQLiteJournal.openAt at gotJournal
  obtain ⟨_, _, _, ret⟩ := Hydra.EST.bind_ok.mp gotJournal
  cases ret
  rfl

/-- Extract the actual protected begin after file consumption. If SQLite
answers from any nonempty prefix, the owner stops at acknowledgement and
cleanup. The first source determines the response even if this owner was
submitted before the winning transaction. -/
public theorem Authority.after_binding
    (fileRead : c.Supplied id file wire attempt profile exe op s)
    (done : execute file s = .ok (got, result) t) :
    got = attempt ∧ ∃ w x h y,
      IO.FS.removeFile ⟨file⟩ w = .ok () x ∧
      SQLiteJournal.openProtected c.sqlite c.database id x = .ok h y ∧
      let src := Profiles.journalBinding (profile.binding exe) (some op)
      ∀ first rest, c.ReplyAt id attempt src y (first :: rest) →
        result = (if first == src then .ok .existing else .error .beginConflict) ∧
        Stopped wire (h.store.begin attempt src) y t := by
  obtain ⟨key, w, x, h, y, removed, opened, permitted, stop⟩ := Authority.admission fileRead done
  refine ⟨key, w, x, h, y, removed, opened, ?_⟩
  intro src first rest reply
  change Permits (((h.store.begin attempt src).toBaseIO (IO.mkRef (none : Observer) y).state).val) result at permitted
  suffices decision : ((h.store.begin attempt src).toBaseIO (IO.mkRef (none : Observer) y).state).val =
      .ok (if first == src then .replayed else .conflict) by
    rw [decision] at permitted
    constructor
    · split <;> rename_i test <;> simp [Permits, test] at permitted <;> exact permitted
    · apply stop
      rw [decision]
      split <;> simp
  obtain ⟨z, receipt⟩ := reply
  rw [protected_begin opened]
  unfold SQLiteJournal.beginAttempt EIO.toBaseIO
  erw [EST.bind_of_ok _ receipt]
  by_cases same : first == src <;> simp only [same, ↓reduceIte] <;> rfl

/-- Two completed owners of the same request. Place the actual transactions
at distinct positions of one retained history for this attempt. At least
one stops before running the backend, independently of listener order.
The history may also include prelaunch or an unrelated earlier source. -/
public theorem Authority.two_owners
    {file' wire' : String} {got' : Attempt} {result' : Profiles.CaptureResult}
    (left : c.Supplied id file wire attempt profile exe op s)
    (right : c.Supplied id file' wire' attempt profile exe op u)
    (done : execute file s = .ok (got, result) t)
    (done' : execute file' u = .ok (got', result') v) :
    got = attempt ∧ got' = attempt ∧ ∃ x h y x' h' y',
      SQLiteJournal.openProtected c.sqlite c.database id x = .ok h y ∧
      SQLiteJournal.openProtected c.sqlite c.database id x' = .ok h' y' ∧
      let src := Profiles.journalBinding (profile.binding exe) (some op)
      ∀ (log : List ByteArray) (i j : Nat), i ≠ j →
        log[i]? = some src → log[j]? = some src →
        c.ReplyAt id attempt src y (log.take i) →
        c.ReplyAt id attempt src y' (log.take j) →
        let answer : Profiles.CaptureResult :=
          if log.head? == some src then .ok .existing else .error .beginConflict
        (result = answer ∧ Stopped wire (h.store.begin attempt src) y t) ∨
        (result' = answer ∧ Stopped wire' (h'.store.begin attempt src) y' v) := by
  obtain ⟨key, _, x, h, y, _, opened, a⟩ := Authority.after_binding left done
  obtain ⟨key', _, x', h', y', _, opened', b⟩ := Authority.after_binding right done'
  refine ⟨key, key', x, h, y, x', h', y', opened, opened', ?_⟩
  intro src log i j distinct atI atJ first second
  cases log with
  | nil => simp at atI
  | cons original rest =>
    cases i with
    | succ i => exact .inl (a original (rest.take i) first)
    | zero =>
      cases j with
      | zero => exact (distinct rfl).elim
      | succ j => exact .inr (b original (rest.take j) second)

/-- With both begin transactions in one protected order, the sealed owner
must occupy the first position. A different valid operation on the same
attempt conflicts even if it arrived first at the service. -/
public theorem Authority.sealed_competitor {n outcome} {other : Profiles.Profile} {token : ByteArray}
    {file' wire' exe' : String} {got' : Attempt}
    (left : c.Supplied id file wire attempt profile exe op s)
    (right : c.Supplied id file' wire' attempt other exe' token u)
    (valid : Profiles.validOperation op) (valid' : Profiles.validOperation token)
    (changed : op ≠ token)
    (done : execute file s = .ok (got, .ok (.sealed n outcome)) t)
    (done' : execute file' u = .ok (got', result) v) :
    got = attempt ∧ got' = attempt ∧ ∃ x h y x' h' y',
      SQLiteJournal.openProtected c.sqlite c.database id x = .ok h y ∧
      SQLiteJournal.openProtected c.sqlite c.database id x' = .ok h' y' ∧
      let src := Profiles.journalBinding (profile.binding exe) (some op)
      let alternate := Profiles.journalBinding (other.binding exe') (some token)
      Acknowledged h.store attempt src n outcome ∧
      ∀ (log : List ByteArray) (i j : Nat), i ≠ j →
        log[i]? = some src → log[j]? = some alternate →
        c.ReplyAt id attempt src y (log.take i) →
        c.ReplyAt id attempt alternate y' (log.take j) →
        i = 0 ∧ result = .error .beginConflict ∧ Stopped wire' (h'.store.begin attempt alternate) y' v := by
  obtain ⟨key, x, h, y, z, opened, created, ack⟩ := Authority.seal_acknowledged left done
  obtain ⟨key', _, x', h', y', _, opened', later⟩ := Authority.after_binding right done'
  refine ⟨key, key', x, h, y, x', h', y', opened, opened', ?_⟩
  intro src alternate
  refine ⟨ack, ?_⟩
  intro log i j distinct atI atJ first second
  cases log with
  | nil => simp at atI
  | cons head rest =>
    cases i with
    | succ i =>
      obtain ⟨_, reply⟩ := first
      rw [protected_begin opened] at created
      unfold SQLiteJournal.beginAttempt at created
      erw [Hydra.EST.bind_of_ok _ reply] at created
      simp only [List.take_succ_cons] at created
      by_cases same : head == src <;> simp only [same, ↓reduceIte] at created <;> cases created
    | zero =>
      cases j with
      | zero => exact (distinct rfl).elim
      | succ j =>
        have same : head = src := Option.some.inj atI
        subst head
        obtain ⟨answer, stopped⟩ := later src (rest.take j) second
        refine ⟨rfl, ?_, stopped⟩
        rw [answer, ite_eq_right]
        intro equal
        exact changed (Profiles.journalBinding_attributed_eq valid valid' (eq_of_beq equal)).2

end Owner

end Hydra.Evaluator.ManagedIets.Detached
