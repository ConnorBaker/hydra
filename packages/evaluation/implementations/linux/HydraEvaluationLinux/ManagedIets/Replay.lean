module

public import HydraEvaluationLinux.ManagedIets.Detached
public import HydraEvaluationSQLite.Journal
import all HydraEvaluationLinux.ManagedIets.Detached
import all HydraEvaluationSQLite.Journal
import all HydraEvaluation.JournalAuthority
import HydraFoundation.EST
import all Init.System.ST
import all Init.System.IO

/-! The detached callback checks an existing begin in the same protected
journal as the service handle. A matching source does not reveal whether a
producer or prelaunch refusal won. -/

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
    (telemetry : Option Telemetry.Config) (staging : Array InputStaging.Route)
    (operation : ByteArray) (profile : Profiles.Profile) (exe : String) :
    authority.start publication (some id) telemetry staging attempt profile exe operation t =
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
    (telemetry : Option Telemetry.Config) (staging : Array InputStaging.Route)
    (profile : Profiles.Profile) (exe : String) :
    authority.start publication (some id) telemetry staging attempt profile exe operation t =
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

end Hydra.Evaluator.ManagedIets.Detached
