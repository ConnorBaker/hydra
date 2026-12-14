module

public import HydraEvaluationApi.Journal

/-! Generated authority identities for evaluator journals. An address may
change without changing the protected history. Copying an identifier cannot
exclude stale writers, restore lost receipts or distinguish a fork. -/

namespace Hydra.Evaluator.JournalAuthority

/-- Reserved namespace for routes requiring a matching journal identity. -/
public def marker := "hydra-journal-v1:"

/-- A provisioned authority uses the complete generated identity on the wire. -/
public def valid (authority : String) : Bool :=
  authority.startsWith marker && authority.length == marker.length + 64 &&
    (authority.drop marker.length).toString.toList.all ("0123456789abcdef".contains ·)

/-- The complete validated identity of one journal. Owning this value
alone grants no authority to read or mutate its history. -/
public abbrev Id := { value : String // valid value }

/-- Reject arbitrary labels before selecting a protected adapter. -/
public def parse (raw : String) : Except String Id :=
  if h : valid raw then .ok ⟨raw, h⟩ else .error "invalid provisioned evaluator journal authority"

-- Keep the representation opaque to ordinary clients, including tactics
-- that could otherwise construct a private structure by its field types.
private structure Box (α : Type) where
  carrier : Type
  wrap : α → carrier
  get : carrier → α
  get_wrap (a : α) : get (wrap a) = a

private opaque box (_id : Id) (α : Type) : Box α := ⟨α, id, id, fun _ => rfl⟩

/-- A reply validated for one journal authority by its adapter. -/
public def Receipt (id : Id) (α : Type) := (box id α).carrier

/-- Observe the reply without changing its origin. -/
public def Receipt.value {id : Id} {α : Type} (receipt : Receipt id α) : α :=
  (box id α).get receipt

private opaque readerBox (_id : Id) : Box (Journal.Reader ByteArray ByteArray ByteArray) :=
  ⟨_, id, id, fun _ => rfl⟩

/-- A reader tied to the authority checked on every page. Storage adapters
with access to the private constructor must enforce that check atomically. -/
public def Reader (id : Id) := (readerBox id).carrier

private def Reader.mk {id : Id} (raw : Journal.Reader ByteArray ByteArray ByteArray) : Reader id :=
  (readerBox id).wrap raw

/-- Read through the original checked adapter. -/
public def Reader.reader {id : Id} (handle : Reader id) : Journal.Reader ByteArray ByteArray ByteArray :=
  (readerBox id).get handle

/-- Allocate an independent 256-bit identity for a new journal. The storage
adapter must persist it before making it available to clients. -/
public def fresh : IO Id := do
  let bytes ← IO.getRandomBytes 32
  let digit := fun n : Nat => Char.ofNat (if n < 10 then n + 48 else n + 87)
  let id := bytes.foldl (init := marker) fun text byte =>
    (text.push (digit (byte.toNat / 16))).push (digit (byte.toNat % 16))
  IO.ofExcept (parse id)

end Hydra.Evaluator.JournalAuthority
