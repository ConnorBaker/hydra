import HydraNotifications.Notifications

open Hydra.Controller.Notifications

private abbrev Notice := Occurrence Nat String String
private abbrev TestState := State Nat String String Nat
private abbrev TestStore := Store Nat String String Nat
private abbrev TestReceiver := Receiver Nat String String Nat

private def first : Notice := ⟨1, ⟨"queue", "first"⟩⟩
private def second : Notice := ⟨2, ⟨"queue", "second"⟩⟩
private def third : Notice := ⟨3, ⟨"queue", "third"⟩⟩

private def check (holds : Bool) (message : String) : IO Unit :=
  unless holds do throw (IO.userError message)

private def testStore (ledger : IO.Ref TestState) : TestStore where
  record := fun occurrence => ledger.modifyGet fun state => state.record occurrence.id occurrence.binding
  acknowledge := fun occurrence receipt => do
    let result ← ledger.modifyGet fun state => state.acknowledge occurrence.id occurrence.binding receipt
    if occurrence.id == 2 && result == .recorded then
      throw (IO.userError "acknowledgement committed before reply loss")
    return result
  lookup := fun id => (· id) <$> ledger.get
  pending := do
    let state ← ledger.get
    return [first, second, third].filter fun occurrence =>
      (state occurrence.id).any fun entry =>
        entry.binding == occurrence.binding && entry.receipt.isNone

private def testReceiver (attempts : IO.Ref (List Nat)) (effects : IO.Ref (List Notice)) :
    TestReceiver where
  deliver := fun occurrence => do
    attempts.modify (· ++ [occurrence.id])
    let existing ← effects.modifyGet fun observed =>
      match observed.find? (·.id == occurrence.id) with
      | some prior => (some prior, observed)
      | none => (none, observed ++ [occurrence])
    if let some prior := existing then
      return if prior == occurrence then some occurrence.id else none
    if occurrence.id == 1 then throw (IO.userError "effect applied before receipt loss")
    return some occurrence.id
  verify := fun occurrence receipt => pure (receipt == occurrence.id)

def main : IO Unit := do
  let ledger ← IO.mkRef (fun _ => none : TestState)
  let effects ← IO.mkRef []
  let attempts ← IO.mkRef []
  let store := testStore ledger
  let receiver := testReceiver attempts effects
  for occurrence in [first, second, third] do
    check ((← store.record occurrence) == .recorded) "fresh notification was refused"
  let changed := { first with binding := { first.binding with destination := "other queue" } }
  check ((← store.record changed) == .conflict) "same key was reused at a different destination"
  check ((← store.acknowledge changed 1) == .conflict)
    "an acknowledgement with a changed binding was accepted"
  let unavailable := { store with pending := throw (IO.userError "inventory unavailable") }
  let .error _ ← reconcile unavailable receiver [1]
    | throw (IO.userError "a hint replaced an unavailable authoritative inventory")
  check (← attempts.get).isEmpty "inventory error allowed the destination to be called"
  match ← reconcile store receiver [2, 2, 99] with
  | .ok [(2, .error _), (1, .error _), (3, .ok (.acknowledgement .recorded))] => pure ()
  | _ => throw (IO.userError "reconciliation lost a row or stopped at an uncertain effect")
  check ((← store.pending).map Occurrence.id == [1])
    "a committed acknowledgement was lost or an unacknowledged effect disappeared"
  match ← reconcile store receiver [] with
  | .ok [(1, .ok (.acknowledgement .recorded))] => pure ()
  | _ => throw (IO.userError "a missed wake-up prevented recovery of the remaining occurrence")
  check ((← store.acknowledge first 1) == .replayed) "exact receipt replay was refused"
  check ((← store.acknowledge first 7) == .conflict) "a conflicting receipt was accepted"
  check ((← store.lookup first.id).bind (·.receipt) == some 1)
    "the first accepted receipt changed"
  check ((← store.record first) == .replayed) "exact occurrence replay was refused"
  match ← reconcile store receiver [1, 2, 1, 77] with
  | .ok [] => pure ()
  | _ => throw (IO.userError "stale or unknown hints created new obligations")
  check ((← attempts.get) == [2, 1, 3, 1]) "delivery attempts had the wrong order or multiplicity"
  check ((← effects.get).map Occurrence.id == [2, 1, 3]) "receiver replay created a duplicate effect"
