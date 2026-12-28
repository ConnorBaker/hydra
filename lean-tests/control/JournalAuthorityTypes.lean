import HydraQueue.NamedEvaluationConsumer
import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraEvaluationSQLite.Journal
import HydraEvaluationNixCache.DerivationPublication.Repair

/-! Ordinary clients keep the authority index across reads, mutations and repair.
The adapter must still validate the provisioned identity and protect its history.
No transport, database or cache effects run during these checks. -/

open Hydra.Transport.Grpc (CallError)

open Hydra.Controller.RemoteEvaluationWork
open Hydra.Evaluator
open Hydra.Evaluator.JournalAuthority (Receipt)

section Repair

open Hydra.Evaluator.DerivationPublication

variable (a b : JournalAuthority.Id) (reader : JournalAuthority.Reader a) (secondReader : JournalAuthority.Reader b)
  (citation : Repair.Citation a) (other : Repair.Citation b)
  (config : Config) (executable : String) (profile : Profiles.Profile)

example : IO Unit := Repair.run config executable profile reader citation
example : IO Unit := Repair.run config executable profile secondReader other

-- The report and profile can agree byte for byte while the journal differs.
#guard_msgs (drop info) in
#check_failure Repair.run config executable profile reader other

-- Erasing the reader's index loses the capability required by repair.
#guard_msgs (drop info) in
#check_failure Repair.run config executable profile reader.reader citation

-- Reusing the decoded fields also requires their original validation proof.
example : Repair.Citation a := by constructor; exact citation.valid
#guard_msgs (drop info) in
set_option linter.unusedTactic false in
#check_failure (show Repair.Citation b from by constructor; exact citation.valid)

end Repair

section Controller

variable {e : Type} (a b : JournalAuthority.Id) (left : Protected e a)
  (right : Protected e b) (alternate : Protected e a) (ordinary : Legacy e)

-- A caller may change its physical route within one authority.
example : Protected e a := { left with reader := alternate.reader }
example : Protected e a := { left with start := alternate.start }
example : Protected e a := { left with prelaunch := alternate.prelaunch }

#guard_msgs (drop info) in
#check_failure (show Protected e a from { left with reader := right.reader })
#guard_msgs (drop info) in
#check_failure (show Protected e a from { left with start := right.start })
#guard_msgs (drop info) in
#check_failure (show Protected e a from { left with prelaunch := right.prelaunch })
#guard_msgs (drop info) in
#check_failure (show Protected e a from { left with start := ordinary.start })

-- Once validated, the descriptor identifies exactly one authority, even across replicas.
example (work : Descriptor)
    (required : work.requiresAuthority = true ∨ work.authority.startsWith JournalAuthority.marker = true)
    (checked : Checked e work) :
    ∃! id : JournalAuthority.Id, work.authority = id.val ∧ Nonempty (Protected e id) := by
  obtain ⟨id, route, exactId, _⟩ := checked.bound_of_protected required
  exact ⟨id, ⟨exactId, ⟨route⟩⟩, fun _ h => Subtype.ext (h.1.symm.trans exactId)⟩

variable (decode : ExecutionDecoder) (store : Hydra.Completion.ResourceReservation.Store) (old : GrantCall) (token : ByteArray)

example : IO Hydra.Completion.Authorized.Assignment :=
  Hydra.Controller.NamedEvaluationConsumer.replace decode store left old 0 1 2 token

#guard_msgs (drop info) in
#check_failure Hydra.Controller.NamedEvaluationConsumer.replace decode store ordinary old 0 1 2 token

end Controller

section Journal

variable (a b : JournalAuthority.Id) (sqlite database : System.FilePath)

example : IO (SQLiteJournal.Protected a) := SQLiteJournal.openProtected sqlite database a
example : IO (JournalAuthority.Reader a) := SQLiteJournal.openReader sqlite database a

#guard_msgs (drop info) in
#check_failure (show IO (SQLiteJournal.Protected b) from SQLiteJournal.openProtected sqlite database a)
#guard_msgs (drop info) in
#check_failure (show IO (JournalAuthority.Reader b) from SQLiteJournal.openReader sqlite database a)

-- A reply whose payload contains a raw reader is still only a reply.
variable (wrapped : Receipt a (Journal.Reader ByteArray ByteArray ByteArray))

example : Journal.Reader ByteArray ByteArray ByteArray := wrapped.value
#guard_msgs (drop info) in
#check_failure (show JournalAuthority.Reader a from wrapped)

end Journal

-- A private structure constructor alone still permits the constructor tactic.
-- Here the first tactic must fail, so its continuation is deliberately unused.
section Opaque
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable (a b : JournalAuthority.Id) (reader : JournalAuthority.Reader a)
  (receipt : Receipt a Profiles.Admission) (handle : SQLiteJournal.Protected a)

#guard_msgs (drop info) in
#check_failure (show JournalAuthority.Reader b from by constructor; exact reader.reader)
#guard_msgs (drop info) in
#check_failure (show Receipt b Profiles.Admission from by constructor; exact receipt.value)
#guard_msgs (drop info) in
#check_failure (show SQLiteJournal.Protected b from by
  constructor
  · exact handle.store
  · exact handle.prelaunch
  · exact handle.reportChunks)

end Opaque

section Transport

open Hydra.Evaluator.Grpc (readPageAtAuthority)
open Hydra.Evaluator.Grpc.Start (startAtAuthorityOn prelaunchOn)

variable (a b : JournalAuthority.Id) (transport : Hydra.Evaluator.Grpc.Endpoint)
  (request : Profiles.Request) (binding operation : ByteArray) (stop : Prelaunch.Request)

example : Protected CallError a := Protected.grpc a 17 transport
example : IO (Except CallError (Receipt a Profiles.Admission)) :=
  startAtAuthorityOn transport a request binding operation
example : IO (Except CallError (Receipt a Journal.PrelaunchResult)) :=
  prelaunchOn transport a stop

private abbrev PageResult := Journal.ReadResult ByteArray ByteArray ByteArray

example : IO (Except CallError (Receipt a PageResult)) :=
  readPageAtAuthority transport a request.attempt 0 1

-- Change only the journal index, keeping the exact request and transport.
#guard_msgs (drop info) in
#check_failure (show IO (Except CallError (Receipt b Profiles.Admission)) from
  startAtAuthorityOn transport a request binding operation)
#guard_msgs (drop info) in
#check_failure (show IO (Except CallError (Receipt b Journal.PrelaunchResult)) from
  prelaunchOn transport a stop)
#guard_msgs (drop info) in
#check_failure (show IO (Except CallError (Receipt b PageResult)) from
  readPageAtAuthority transport a request.attempt 0 1)

end Transport

-- Tags 9 and 11 cannot be interpreted as the first two fields of a page.
open Hydra.Transport.Proto.ProtoSchema (denseKinds)
example : denseKinds hydra_evaluator_v1.PageRequest.schema = #[.text, .text, .text, .uint32] := rfl
#guard_msgs (drop info) in
#check_failure denseKinds hydra_evaluator_v1.AuthorityPageReply.schema
