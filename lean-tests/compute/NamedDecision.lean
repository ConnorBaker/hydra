import HydraCompletionPostgres.ResourceReserved
import HydraCompletionPostgresLaws.Store
import HydraTestSupport.Assertions

open Hydra.Completion
open Hydra.Completion.ResourceReservation (Binding Limit)
open Hydra.Completion.ResourceReservedPostgres
open Hydra.TestSupport (reject)

private def limits : Array Limit := #[⟨"cpu", 4⟩, ⟨"gpu", 1⟩]

private def refuse (action : IO α) : IO Unit :=
  reject action "expected a failed named decision read"

def main (args : List String) : IO Unit := do
  let [phase, psql] := args | throw (IO.userError "expected phase and psql")
  let tx := Hydra.Sql.Postgres.transactionOn {cmd := psql}
  let store := (← ResourceReservedPostgres.openWith tx "pool" limits.reverse).authority
  let some pin := store.lineage | throw (IO.userError "missing pool lineage")
  let first : Decision.Call := ⟨⟨18446744073709551615, 7⟩, 0, ⟨42, none,
    ← IO.ofExcept (Binding.encode ⟨"old", #[⟨"cpu", 1⟩]⟩)⟩⟩
  let newer : Decision.Call := ⟨first.key, 1, ⟨13, some 0,
    ← IO.ofExcept (Binding.encode ⟨"next", #[⟨"cpu", 2⟩, ⟨"gpu", 0⟩]⟩)⟩⟩
  let rejected := {first with operation := 2}
  let check := fun (call : Decision.Call) (expected : Decision.View) => do
    let count ← IO.mkRef 0
    let actual ← Decision.read (fun sql readOnly => do
      unless readOnly do throw (IO.userError "decision requested a write")
      count.modify (· + 1)
      tx sql readOnly) pin "pool" limits call
    unless (← count.get) == 1 && decide (actual = expected) &&
        decide (actual.entry = (← store.authority call.key)) &&
        actual.receipt == (← store.lookupGrantReceipt call.key call.operation call.request) do
      throw (IO.userError "decision differed from the exact authority or receipt")
  let original : Decision.Grant := ⟨⟨first, 0, #[some 1, none]⟩, true⟩
  let latest : Decision.Grant := ⟨⟨newer, 1, #[some 2, some 0]⟩, true⟩
  let oldReceipt := some (GrantRecovery.Result.recorded (.granted 0))
  let currentReceipt := some (GrantRecovery.Result.recorded (.granted 1))
  let submit := fun (call : Decision.Call) => store.grant call.key call.operation call.request
  if phase == "seed" then
    check first ⟨.unknown, none, none, none⟩
    store.reserve first.key
    check first ⟨.pending none, none, none, none⟩
    let .grant (.recorded (.granted 0)) ← submit first | throw (IO.userError "missing operation zero")
    check first ⟨.pending (some 0), some original, oldReceipt, some true⟩
    let .grant (.recorded .rejected) ← submit rejected | throw (IO.userError "expected rejection")
    let .grant (.recorded (.granted 1)) ← submit newer | throw (IO.userError "missing replacement")
    check first ⟨.pending (some 1), some latest, oldReceipt, some true⟩
    let .committed ← store.resolve first.key newer.request.claimant 1 .succeeded
      | throw (IO.userError "missing decision")
  else unless phase == "recover" do throw (IO.userError "unexpected phase")
  let done : Authorized.Entry := .terminal 1 .succeeded
  check newer ⟨done, some latest, currentReceipt, some true⟩
  check first ⟨done, some latest, oldReceipt, some true⟩
  check rejected ⟨done, some latest, some (.recorded .rejected), none⟩
  check {first with operation := 3} ⟨done, some latest, none, none⟩
  check {first with key.generation := 8} ⟨.unknown, none, none, none⟩
  check {newer with request.claimant := 42} ⟨done, some latest, some .claimantMismatch, none⟩
  check {newer with request.expected := none} ⟨done, some latest, some .conflict, none⟩
  check {first with request.descriptor := newer.request.descriptor} ⟨done, some latest, some .conflict, none⟩
  refuse (Decision.read tx pin "elsewhere" limits first)
  refuse (Decision.read tx pin "pool" #[] newer)
  let other := {pin with identity := (if pin.identity.startsWith "0" then "1" else "0") ++
    (pin.identity.drop 1).toString}
  refuse (Decision.read tx other "pool" limits {first with key.generation := 8})
  if phase == "recover" then
    -- Release after the statement returns and before Lean decodes its answer.
    -- A second read inside the operation would cross the settlement.
    let before ← Decision.read (fun sql readOnly => do
      let answer ← tx sql readOnly
      unless ← store.release first.key 1 do throw (IO.userError "could not settle winner")
      return answer) pin "pool" limits newer
    unless decide (before = ⟨done, some latest, currentReceipt, some true⟩) do
      throw (IO.userError "mixed the two settlement cuts")
    let settled := {latest with held := false}
    check newer ⟨done, some settled, currentReceipt, some false⟩
    check first ⟨done, some settled, oldReceipt, some true⟩
    unless ← store.release first.key 0 do throw (IO.userError "could not settle superseded hold")
    check first ⟨done, some settled, oldReceipt, some false⟩
    discard <| tx s!"UPDATE {pin.domain}.slot_grants SET charges = ARRAY[1,0] WHERE operation = 0" false
    refuse (Decision.read tx pin "pool" limits first)
    check newer ⟨done, some settled, currentReceipt, some false⟩
    discard <| tx s!"UPDATE {pin.domain}.recoverable_requests SET winning_operation = 2" false
    refuse (Decision.read tx pin "pool" limits newer)
