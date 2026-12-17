module

public import HydraDelivery.NamedDelivery.Publication.Managed
public import HydraSqlPostgres.Transaction
import all HydraDelivery.NamedDelivery.Acknowledgement
import HydraSql.Batch

/-! Shared publication records and read-only access for managed gateways.
Check the complete protected issuance against the independently selected
dispatch and artifact before returning the first confirmation. The caller
must still authenticate the receiver and request a fresh observation. -/

namespace Hydra.Controller.NamedDelivery.Postgres

open Lean Sql Hydra.Controller.NamedDelivery.Publication

/-- One writer history pinned independently of the current connection. -/
public structure Journal where
  /-- Transaction provider for the current endpoint. -/
  run : Sql.Postgres.Transaction
  /-- Original provisioning result. Keep this outside the sender. -/
  identity : String

namespace Journal

/-- Authorization from the caller, independent of the journal and sender. -/
public structure Scope where
  /-- Original occurrence, complete registration and successful grant. -/
  query : Query
  /-- Authorized receiver registry. -/
  directory : String
  /-- Full artifact from the protected terminal result. -/
  artifact : Store.PublicationEvidence.Artifact

private def bytes (s : String) := s!"decode('{Sql.encodeBlob s.toUTF8}', 'hex')"

private def history (j : Journal) :=
  s!"FROM hydra_named_publication.history h WHERE convert_to(h.id::text, 'UTF8') = {bytes j.identity}"

-- The hash only narrows the search. Check the complete issue after every conflict.
private def slot (q : Query) := s!"sha256({bytes (toJson (q.selection, q.receiver)).compress})"

private def encode [ToJson α] (a : α) := Sql.encodeBlob (toJson a).compress.toUTF8

private def decode [FromJson α] [ToJson α] (s : String) : IO α := do
  let some txt := (Sql.decodeBlob s).bind String.fromUTF8?
    | throw (IO.userError "invalid named publication bytes")
  let a : α ← IO.ofExcept (Json.parse txt >>= fromJson?)
  unless encode a == s do throw (IO.userError "noncanonical named publication")
  return a

/-- The occurrence and protected result needed by both writer and reader.
JSON, citation and registration comparisons use the publication codec. -/
public def agrees (scope : Scope) (event : Issuance.Stored) (winner : Issue.Winner) : Bool :=
  let q := scope.query
  q.attempt == 0 && q.selection == event.request.selection &&
    q.receiver == event.request.receiver && scope.directory == event.request.directory &&
    q.citation == event.citation && q.evidence == event.evidence &&
    q.registration == event.registration? && event.winner? == some winner &&
    q.winner == handle winner &&
    q.workerPath == some winner.path && Publication.Managed.permits scope.artifact event.order

/-- Check a protected issue before either sending or attributing a confirmation. -/
public def validate (scope : Scope) (event : Issuance.Stored) :
    IO { winner // agrees scope event winner } := do
  let winner ← Command.validateEvent event.order event
  if ok : agrees scope event winner then return ⟨winner, ok⟩
  else throw (IO.userError "wrong named publication issue")

/-- The validated reservation and its optional first confirmation. -/
public structure State (scope : Scope) where
  /-- Exact original issue, including the exported order. -/
  event : Issuance.Stored
  /-- Validated original dispatch and observation. -/
  winner : Issue.Winner
  /-- Revalidated at this read, including the full terminal root. -/
  checked : agrees scope event winner
  /-- Missing until a confirmed delivery commits. -/
  first : Option Json

/-- Read both immutable records at one database snapshot. -/
public def load (j : Journal) (scope : Scope) : IO (Option (State scope)) := do
  let row ← j.run s!"
SELECT COALESCE(encode(event, 'hex'), '') || ':' || COALESCE(encode(report, 'hex'), '')
FROM (SELECT 1 {history j}) pinned
LEFT JOIN hydra_named_publication.issues i ON i.slot = {slot scope.query}
LEFT JOIN hydra_named_publication.confirmations c ON c.slot = i.slot" true
  if row == ":" then return none
  let [data, ack] := row.splitOn ":" | throw (IO.userError "wrong named publication history")
  let event ← decode data
  let winner ← validate scope event
  let first ← if ack.isEmpty then pure none else do
    let report : Json ← decode ack
    discard <| IO.ofExcept (event.order.checkReport report)
    pure (some report)
  return some ⟨event, winner.val, winner.property, first⟩

/-- Even after loss of local sender state the loaded reservation must
match the complete occurrence, assignment, receiver and checked root. -/
public theorem State.bound {scope : Scope} (state : State scope) :
    scope.query.attempt = 0 ∧ scope.query.selection = state.event.request.selection ∧
    scope.query.receiver = state.event.request.receiver ∧
    scope.directory = state.event.request.directory ∧
    (scope.query.citation == state.event.citation) = true ∧
    (scope.query.evidence == state.event.evidence) = true ∧
    (scope.query.registration == state.event.registration?) = true ∧
    (state.event.winner? == some state.winner) = true ∧
    scope.query.winner = handle state.winner ∧ scope.query.workerPath = some state.winner.path ∧
    ∃ claim, state.event.order.check = .ok claim ∧ claim.root = scope.artifact := by
  have ok := state.checked
  simp only [agrees, Bool.and_eq_true, beq_iff_eq, Publication.Managed.permits_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, w⟩, h⟩, i⟩, k⟩ := ok
  exact ⟨a, b, c, d, e, f, g, w, h, i, k⟩

/-- Supply only the protected issue and first confirmation to the existing
reader. Positive answers require a separate pinned receiver observation. -/
public def lookup (j : Journal) (directory : String) (artifact : Store.PublicationEvidence.Artifact)
    (q : Query) : IO (Option Entry) := do
  let some state ← j.load ⟨q, directory, artifact⟩ | return none
  return state.first.map fun first =>
    ⟨state.event.toRecord, state.winner, first, state.event.registration?⟩

end Journal
end Hydra.Controller.NamedDelivery.Postgres
