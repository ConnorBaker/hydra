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
  unfold Authority.start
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

private theorem captured {cfg : Configuration} {store : Store ByteArray ByteArray ByteArray}
    {src args telemetry provider prepare}
    (run : (liftM (capture cfg store attempt src exe args telemetry provider prepare) :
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
  refine ⟨rfl, w, x, handle, y, removed, opened, h.1, ?_⟩
  intro notCreated
  exact ⟨_, decoded, h.2 notCreated⟩

/-- A sealed capture needs a fresh protected begin. It does not by itself
establish a successful launch, a manager join or a charge release. -/
public theorem Authority.sealed {n outcome}
    (fileRead : c.Supplied id file wire attempt profile exe op s)
    (done : execute file s = .ok (got, .ok (.sealed n outcome)) t) :
    got = attempt ∧ ∃ x handle y z,
      SQLiteJournal.openProtected c.sqlite c.database id x = .ok handle y ∧
      handle.store.begin attempt (Profiles.journalBinding (profile.binding exe) (some op))
        (IO.mkRef (none : Option (Task (Except IO.Error Unit))) y).state = .ok .created z := by
  obtain ⟨eq, _, x, h, y, _, opened, allowed, _⟩ := Authority.admission fileRead done
  refine ⟨eq, x, h, y, ?_⟩
  unfold EIO.toBaseIO at allowed
  split at allowed
  · rename_i decision z begin
    cases decision <;> simp [Permits] at allowed
    exact ⟨z, opened, begin⟩
  · simp [Permits] at allowed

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
  have exactBegin : h.store.begin = SQLiteJournal.beginAttempt c.sqlite c.database (some id) := by
    unfold SQLiteJournal.openProtected at opened
    obtain ⟨journal, _, gotJournal, wrapped⟩ := Hydra.EST.bind_ok.mp opened
    cases wrapped
    unfold SQLiteJournal.Protected.store
    rw [JournalAuthority.Box.get_wrap]
    unfold SQLiteJournal.openAt at gotJournal
    obtain ⟨_, _, _, ret⟩ := Hydra.EST.bind_ok.mp gotJournal
    cases ret
    rfl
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
  rw [exactBegin]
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

end Owner

end Hydra.Evaluator.ManagedIets.Detached
