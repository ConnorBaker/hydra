module

public import HydraEvaluationApi.Journal
public import HydraFoundationAlgebras.Opaque

/-! Generated authority identities for evaluator journals. An address may
change without changing the protected history. Copying an identifier cannot
exclude stale writers, restore lost receipts or distinguish a fork. -/

namespace Hydra.Evaluator.JournalAuthority

open Hydra.Opaque

/-- Reserved namespace for routes requiring a matching journal identity. -/
public def marker := "hydra-journal-v1:"

/-- A provisioned authority uses the complete generated identity on the wire. -/
@[expose] public def valid (authority : String) : Bool :=
  authority.startsWith marker && authority.length == marker.length + 64 &&
    (authority.drop marker.length).toString.toList.all ("0123456789abcdef".contains ·)

/-- The complete validated identity of one journal. Owning this value
alone grants no authority to read or mutate its history. -/
public abbrev Id := { value : String // valid value }

/-- Reject arbitrary labels before selecting a protected adapter. -/
public def parse (raw : String) : Except String Id :=
  if h : valid raw then .ok ⟨raw, h⟩ else .error "invalid provisioned evaluator journal authority"

/-- Distinguish the authority index by type. Adapters can wrap a reply;
truth of the binding is a separate obligation at the trusted endpoint. -/
public opaque box (_id : Id) (α : Type) : Representation α := .id α

/-- A reply validated for one journal authority by its adapter. -/
@[expose] public def Receipt (id : Id) (α : Type) := (box id α).carrier

/-- Observe the reply without changing its origin. -/
@[expose] public def Receipt.value {id : Id} {α : Type} (receipt : Receipt id α) : α :=
  (box id α).unwrap receipt

public opaque readerBox (_id : Id) (Source : Type := ByteArray) (Report : Type := ByteArray)
    (Outcome : Type := ByteArray) : Representation (Journal.Reader Source Report Outcome) := .id _

/-- A reader indexed by the intended authority. The adapter supplying `Reader.mk`
must check that authority atomically on every page; the index alone cannot. -/
@[expose] public def Reader (id : Id) (Source : Type := ByteArray) (Report : Type := ByteArray)
    (Outcome : Type := ByteArray) :=
  (readerBox id Source Report Outcome).carrier

public def Reader.mk {id : Id} {Source Report Outcome : Type}
    (raw : Journal.Reader Source Report Outcome) : Reader id Source Report Outcome :=
  (readerBox id Source Report Outcome).wrap raw

/-- Read through the original checked adapter. -/
@[expose] public def Reader.reader {id : Id} {Source Report Outcome : Type}
    (handle : Reader id Source Report Outcome) : Journal.Reader Source Report Outcome :=
  (readerBox id Source Report Outcome).unwrap handle

/-- Apply an additional page check to the answer of the selected reader.
The check can refuse a page but cannot replace its contents or origin. -/
public def checkPages {Source Report Outcome : Type}
    (raw : Journal.Reader Source Report Outcome)
    (check : Journal.Page Source Report Outcome → IO Unit) :
    Journal.Reader Source Report Outcome :=
  ⟨fun attempt start limit => do
    let answer ← raw.readPage attempt start limit
    if let .page page := answer then check page
    return answer⟩

/-- A rejection-only check preserves the original authority index. -/
public def Reader.checkPages {id : Id} {Source Report Outcome : Type}
    (handle : Reader id Source Report Outcome)
    (check : Journal.Page Source Report Outcome → IO Unit) :
    Reader id Source Report Outcome :=
  Reader.mk (JournalAuthority.checkPages handle.reader check)

/-- Restrict one qualified read to an independently expected page. Use
`id` for the exact bytes or supply a component fingerprint from the same
scheme as the evidence. The expected shape includes any terminal at this
observation, before the cursor combines it with an earlier marker. Other
statuses and transport errors pass through the original reader unchanged. -/
public def Reader.verifyPage {id : Id} (handle : Reader id) {α : Type} [DecidableEq α]
    (identify : ByteArray → α) (expected : Journal.Page α α α) : Reader id :=
  handle.checkPages fun page => do
    unless page.evidence identify = expected do
      throw (IO.userError "journal page differs from independent evidence")

/-- The restricted reader is exactly the original read followed by the
additional check, even when a read or the check itself fails. -/
public theorem Reader.reader_checkPages {id : Id} {Source Report Outcome : Type}
    (handle : Reader id Source Report Outcome)
    (check : Journal.Page Source Report Outcome → IO Unit) :
    (handle.checkPages check).reader = JournalAuthority.checkPages handle.reader check :=
  (readerBox id Source Report Outcome).unwrap_wrap _

/-- Allocate an independent 256-bit identity for a new journal. The storage
adapter must persist it before making it available to clients. -/
public def fresh : IO Id := do
  let bytes ← IO.getRandomBytes 32
  let digit := fun n : Nat => Char.ofNat (if n < 10 then n + 48 else n + 87)
  let id := bytes.foldl (init := marker) fun text byte =>
    (text.push (digit (byte.toNat / 16))).push (digit (byte.toNat % 16))
  IO.ofExcept (parse id)

end Hydra.Evaluator.JournalAuthority
