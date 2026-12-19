module

public import HydraEvaluationLinux.ManagedIets.Detached
public import HydraEvaluationSQLite.Journal
import all HydraEvaluationLinux.ManagedIets.Detached
import all HydraEvaluationLinux.ManagedIets
import all HydraEvaluationApi.Capture
import all HydraEvaluationNixCache.DerivationPublication
import all HydraEvaluationSQLite.Journal
import all HydraEvaluationApi.JournalAuthority
import HydraFoundationProof.WP

/-! The detached callback checks an existing begin in the same protected
journal as the service handle. A matching source does not reveal whether a
producer or prelaunch refusal won. After a miss, the detached owner
checks the decision again at the protected begin. -/

namespace Hydra.Evaluator.ManagedIets.Detached

open Journal Hydra.WP Std.WP
local notation "Token" => ST.Internal.Void IO.RealWorld

set_option experimental.vcgen true

private theorem base_bind {α β} (f : BaseIO α) (g : α → BaseIO β) (q : Token) :
    (f >>= g) q = g (f q).val (f q).state := by
  cases hf : f q with
  | mk a u =>
    cases hg : g a u with
    | mk b v =>
      apply Triple.BaseIO_of
      vcgen
      all_goals simp_all

private theorem base_pure {α} (a : α) (q : Token) :
    (pure a : BaseIO α) q = ⟨a, q⟩ :=
  Triple.BaseIO_of (by vcgen)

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
  unfold beforeAppend at done
  dsimp only at done
  apply Triple.of_ok done
  vcgen
  all_goals
    rw [decoded] at *
    simp_all

private theorem lookup
    (opened : SQLiteJournal.openProtected authority.sqlite authority.database id o = .ok handle s)
    (read : handle.store.reader.readPage attempt 0 1 u = .ok (.page page) v) :
    SQLiteJournal.readBeginSource authority.sqlite authority.database (some id) attempt u =
      .ok (some page.source) v := by
  have hreader : handle.store.reader.readPage =
      SQLiteJournal.readPage authority.sqlite authority.database (some id) false := by
    apply Triple.of_ok opened
    unfold SQLiteJournal.openProtected SQLiteJournal.openAt SQLiteJournal.Protected
    vcgen
    subst_vars
    unfold SQLiteJournal.Protected.store
    rw [JournalAuthority.Box.get_wrap]
  rw [hreader] at read
  unfold SQLiteJournal.readBeginSource
  rw [EIO.bind_of_ok _ read]
  exact Triple.ok_of (by vcgen)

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
  rw [EIO.bind_of_ok _ generated]
  rw [EIO.bind_of_ok _ (lookup opened read)]
  simp only [Handoff.source, operation_roundtrip]
  exact Triple.ok_of (by vcgen)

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
  unfold Capture.runStream at ok
  simp only [base_bind] at ok
  generalize (store.begin attempt src).toBaseIO s = answer at ok
  rcases answer with ⟨(_ | (_ | _ | _)), u⟩ <;> simp only [base_bind, base_pure] at ok <;> try cases ok
  generalize (run _).toBaseIO _ = evaluated at ok
  generalize (ST.Ref.get (_ : IO.Ref (Option Capture.Error)) : BaseIO (Option Capture.Error)) _ = failed at ok
  rcases failed with ⟨(_ | _), v⟩ <;> simp only [base_bind, base_pure] at ok <;> try cases ok
  rcases evaluated with ⟨(_ | value), _⟩ <;> simp only [base_bind, base_pure] at ok <;> try cases ok
  cases marked : marker value with
  | none => simp only [marked, base_pure] at ok; cases ok
  | some bytes =>
    simp only [marked, base_bind] at ok
    generalize (ST.Ref.get (IO.mkRef 0 u).val : BaseIO Nat) v = counted at ok
    cases response : store.seal attempt ⟨counted.val, bytes⟩ counted.state with
    | error =>
      rw [EIO.toBaseIO_eq_error.mpr response] at ok
      simp only [base_pure] at ok
      cases ok
    | ok receipt b =>
      rw [EIO.toBaseIO_eq_ok.mpr response] at ok
      cases receipt <;> simp only [base_pure] at ok <;> cases ok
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
    (ok : (capture cfg store attempt src exe args telemetry provider prepare identity s).val =
      .ok (.sealed n outcome)) :
    Acknowledged store attempt src n outcome := by
  unfold capture Capture.run at ok
  simp only [base_bind] at ok
  generalize h : Capture.runStream store attempt src _ _ _ _ = answer at ok
  generalize (ST.Ref.get (_ : IO.Ref Observer) : BaseIO Observer) _ = task at ok
  rcases answer with ⟨(_ | (_ | ⟨_, value, unit⟩ | _)), _⟩ <;>
    rcases task with ⟨(_ | _), _⟩ <;>
    simp only [base_bind, base_pure] at ok <;>
    cases ok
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
    apply Triple.of_ok sealed
    unfold SQLiteJournal.withAdmission SQLiteJournal.admit
    rw [preserve]
    vcgen
    · rcases good with rfl | rfl <;> contradiction
    · subst_vars
      exact ⟨marker, bytes, _, _, _, observed, encoded, by assumption, good⟩

private theorem captured {cfg : Configuration} {store : Store ByteArray ByteArray ByteArray}
    {src args telemetry provider prepare identity}
    (run : capture cfg store attempt src exe args telemetry provider prepare identity s =
      .mk result t) :
    let observer := IO.mkRef (none : Observer) s
    let reply := (store.begin attempt src).toBaseIO observer.state
    Permits reply.val result ∧
      (reply.val ≠ .ok .created → (cleanup observer.val reply.state).state = t) := by
  have a : (capture cfg store attempt src exe args telemetry provider prepare identity s).val = result :=
    congrArg ST.Out.val run
  have b : (capture cfg store attempt src exe args telemetry provider prepare identity s).state = t :=
    congrArg ST.Out.state run
  dsimp only
  rw [← a, ← b]
  unfold capture Capture.run Capture.runStream
  simp only [base_bind]
  generalize (store.begin attempt src).toBaseIO (IO.mkRef (none : Observer) s).state = answer
  rcases answer with ⟨(_ | (_ | _ | _)), u⟩
  case ok.created => exact ⟨True.intro, fun h => (h rfl).elim⟩
  all_goals simp only [Permits, base_pure, cleanup, base_bind]
  all_goals
    cases ((ST.Ref.get (IO.mkRef (none : Observer) s).val : BaseIO Observer) u).val with
    | none =>
      dsimp only
      simp only [base_pure]
      exact ⟨rfl, fun _ => trivial⟩
    | some _ =>
      dsimp only
      rw [base_bind, base_pure]
      exact ⟨rfl, fun _ => rfl⟩

private theorem acknowledge_val (begin : IO BeginResult) (publish : BeginResult → IO Unit) (q : Token) :
    ((acknowledging begin publish).toBaseIO q).val = (begin.toBaseIO q).val := by
  have ht : Triple (acknowledging begin publish) (fun s => s = q)
      (fun r _ => Except.ok r = (begin.toBaseIO q).val)
      (fun e _ => Except.error e = (begin.toBaseIO q).val) := by
    unfold acknowledging
    vcgen
    all_goals
      first
      | rw [EIO.toBaseIO_eq_ok.mpr (by assumption)]
      | rw [EIO.toBaseIO_eq_error.mpr (by assumption)]
  have hwp := ht.le_wp q rfl
  rw [EIO.wp_apply_eq] at hwp
  cases ha : acknowledging begin publish q with
  | ok r u => rw [ha] at hwp; rw [EIO.toBaseIO_eq_ok.mpr ha]; exact hwp
  | error e u => rw [ha] at hwp; rw [EIO.toBaseIO_eq_error.mpr ha]; exact hwp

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
  generalize hresEq : result = resultOut
  subst result
  generalize hidEq : id = idParam
  subst id
  obtain ⟨u, nonce, publication, telemetry, staging, cap, read, decoded⟩ := fileRead
  have parsed : JournalAuthority.parse idParam.val = .ok idParam := by
    simp [JournalAuthority.parse, idParam.property]
  unfold execute at done
  rw [EIO.bind_of_ok _ read, decoded] at done
  let req : Handoff :=
    { authority := c, invocation := attempt.invocation, number := attempt.number,
      profile := profile, producerExecutable := exe, operation := op.data.map UInt8.toNat,
      nonce := nonce, publication := publication, journalAuthority := some idParam.val,
      telemetry := telemetry, inputStaging := staging, reportAdmissionBytes := cap }
  have pureReq : IO.ofExcept (Except.ok (ε := String) req) u = .ok req u :=
    Triple.ok_of (by vcgen; all_goals grind)
  rw [EIO.bind_of_ok _ pureReq] at done
  dsimp only [req] at done
  simp only [parsed] at done
  apply Triple.of_ok done
  vcgen
  · cases (by assumption : (_, _) = (got, resultOut))
    rfl
  · cases (by assumption : (_, _) = (got, resultOut))
    cases (by assumption : Except.ok idParam = Except.ok _)
    subst_vars
    have h := captured (by assumption)
    unfold Handoff.source Handoff.attempt at h
    dsimp only at h
    simp only [operation_roundtrip, same_begin] at h
    erw [acknowledge_val] at h
    refine ⟨_, _, _, _, by assumption, by assumption, h.1, fun missed => ⟨_, decoded, h.2 missed⟩, ?_⟩
    rintro n outcome rfl
    have ack := capture_seal (congrArg ST.Out.val (by assumption))
    unfold Handoff.source Handoff.attempt at ack
    dsimp only at ack
    simp only [operation_roundtrip] at ack
    exact acknowledged_at (c := c) (id := idParam) (publication := publication) (key := profile.key)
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
  cases hbeg : h.store.begin attempt (Profiles.journalBinding (profile.binding exe) (some op))
      (IO.mkRef (none : Option (Task (Except IO.Error Unit))) y).state with
  | error e z =>
    rw [EIO.toBaseIO_eq_error.mpr hbeg] at allowed
    simp [Permits] at allowed
  | ok decision z =>
    rw [EIO.toBaseIO_eq_ok.mpr hbeg] at allowed
    cases decision <;> simp [Permits] at allowed
    exact ⟨z, opened, rfl, accepted _ _ rfl⟩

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
  apply Triple.of_ok opened
  unfold SQLiteJournal.openProtected SQLiteJournal.openAt SQLiteJournal.Protected
  vcgen
  subst_vars
  unfold SQLiteJournal.Protected.store
  rw [JournalAuthority.Box.get_wrap]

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
  have hbegin : SQLiteJournal.beginAttempt c.sqlite c.database (some id) attempt src
      (IO.mkRef (none : Observer) y).state =
      .ok (if first == src then .replayed else .conflict) z := by
    apply Triple.ok_of
    unfold SQLiteJournal.beginAttempt
    vcgen
    all_goals grind
  rw [EIO.toBaseIO_eq_ok.mpr hbegin]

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
      apply Triple.of_ok created
      unfold SQLiteJournal.beginAttempt
      vcgen
      all_goals grind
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
