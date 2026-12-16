module

public import HydraDelivery.NamedDelivery
public import HydraDelivery.NamedDelivery.Acknowledgement
public import HydraStore.NamedReceipt.Probe
import all HydraStore.NamedReceipt
import all HydraStore.Retention

/-! The receiving authority serves one locally provisioned order. Keep its
registry and order record together across restarts. A first confirmation
pins the receiving reference. Later calls can only observe it. -/

namespace Hydra.Store.NamedReceipt.Receiver

open Lean Retention Controller.NamedDelivery

private def record (order : Order) (report : Json) : String :=
  (Json.mkObj [("order", toJson order), ("report", report)]).compress

private def withOrder (order : Order) (claim : Claim) (registry : Registry)
    (create : Bool) (act : System.FilePath → Option String → IO α) : IO α := do
  let path := registry.directory / (claim.key ++ ".delivery.json")
  IO.FS.withFile (registry.directory / (claim.key ++ ".delivery.lock")) .append fun lock => do
    lock.lock
    try
      let some info ← absentOr path.symlinkMetadata | do
        unless create && (← registry.lookupReference claim.key).isNone do
          throw (IO.userError "missing receiving order")
        writeRecord path (record order .null)
        return ← act path none
      unless info.type == .file do throw (IO.userError "expected a regular receiving order")
      let raw ← IO.FS.readFile path
      let report ← IO.ofExcept (Json.parse raw >>= (·.getObjVal? "report"))
      unless raw == record order report do throw (IO.userError "conflicting receiving order")
      if report == .null then act path none
      else act path (some (← IO.ofExcept (checkReport claim order.directory report)))
    finally lock.unlock

-- A saved confirmation or explicit reference permits observation only.
-- An install rechecks both the order and the registry after staging.
private def localStep (order : Order) (claim : Claim) (registry : Registry)
    (expected : Option String) (staged : Option PublicationEvidence.Receipt) :
    IO (Option Json) :=
  withOrder order claim registry false fun path saved => do
    if let some reference := expected then
      unless saved.all (· == reference) do throw (IO.userError "changed receiving reference")
    let known := saved <|> expected
    let save (report : Json) : IO (Option Json) := do
      let reference ← IO.ofExcept (checkReport claim order.directory report)
      unless known.all (· == reference) do throw (IO.userError "unexpected receiving reference")
      if saved.isNone then writeRecord path (record order report)
      return some report
    if let some report ← probe claim registry known then return ← save report
    let some evidence := staged | return none
    let result ← checked registry none do
      confirm claim (← registry.ensure claim.key evidence)
    save (← IO.ofExcept (encode result.retained))

private def run (order : Order) (claim : Claim) (registry : Registry) (transfer : Transfer)
    (action : Action) : IO Outcome := do
  let expected := match action with | .observe ref => some ref | _ => none
  if let some report ← localStep order claim registry expected none then
    return .confirmed report
  match action with
  | .probe => return .need
  | .observe _ => return .refused
  | .install =>
    let evidence ← stage claim registry transfer (← freshTag)
    let some report ← localStep order claim registry none (some evidence) | return .refused
    return .confirmed report

/-- Provision the transfer locally for one order. The request cannot
choose the route. Only an unresolved installation attempts transfer. -/
public def openCallWith (order : Order) (registry : Registry) (transfer : Transfer) :
    IO Call := do
  let claim ← IO.ofExcept order.check
  unless registry.destination == claim.destination && registry.directory.toString == order.directory do
    throw (IO.userError "delivery order names a different registry")
  withOrder order claim registry true fun _ _ => pure ()
  return fun q => do
    unless q.order == order do return ⟨q, .refused⟩
    let .ok _ := q.check | return ⟨q, .refused⟩
    return ⟨q, ← run order claim registry transfer q.action⟩

/-- Serve one order using the configured Nix cache. -/
public def openCall (order : Order) (registry : Registry) (origin : Nix.Client) : IO Call :=
  openCallWith order registry (cacheTransfer registry.nix origin registry.client)

/-- One approved scheduled selection. The first output and the remaining
names specify the complete order independently of any sender files. -/
public structure FamilySelection where
  /-- Registered occurrence, job and first selected output. -/
  first : Issuance.Selection
  /-- Other outputs in the authorized order. -/
  remaining : List String
  /-- Launch document shared by this occurrence. -/
  registration : Json
  /-- Terminal derivation shared by the selected outputs. -/
  derivation : String
  /-- Authority history of the winning dispatches. -/
  history : String
  /-- Launch scope in that history. -/
  scope : String
  /-- Logical destination of the whole family. -/
  receiver : String

/-- Provision the local ACK file and receiving registry independently
of its contents. The query comes from the appointed successful dispatch. -/
public structure FamilyRow where
  /-- Citation and successful dispatch for this output. -/
  query : Publication.Query
  /-- Original delivery order supplied by the issuing authority. -/
  authorized : Order
  /-- Provisioned sender state for this occurrence and output. -/
  ack : System.FilePath
  /-- Receiving registry for the source-specific destination. -/
  registry : Registry

/-- Compare the current query with the independently approved selection. -/
public def FamilySelection.matchesRow (family : FamilySelection) (row : FamilyRow) : Bool :=
  let q := row.query
  decide (q.selection = {family.first with output := q.selection.output}) &&
    q.receiver == family.receiver && q.registration == some family.registration &&
    q.citation.derivation == family.derivation && q.citation.history == family.history &&
    q.citation.scope == family.scope

private def readRow (row : FamilyRow) : IO (Publication.Entry × FamilyMember) := do
  let some event ← Publication.loadAck row.ack | throw (IO.userError "missing confirmed publication")
  let some (order, reference) := Publication.bindEntry row.query event
    | throw (IO.userError "conflicting scheduled publication")
  let claim ← IO.ofExcept order.check
  let handle ← IO.ofExcept (Handle.decodeReference reference.toUTF8)
  unless (order == row.authorized) = true ∧ row.query.workerPath = some claim.root.path ∧
      row.registry.directory.toString = order.directory ∧
      row.registry.destination = claim.destination ∧ handle.key = claim.key ∧
      handle.reference = reference.toUTF8 do
    throw (IO.userError "unexpected scheduled receiving reference")
  let saved ← withOrder order claim row.registry false fun _ known => pure known
  unless saved = some reference do throw (IO.userError "missing matching receiver confirmation")
  return (event, ⟨row.registry, handle, claim.root⟩)

private def readRows : List FamilyRow → IO (List (Publication.Entry × FamilyMember))
  | [] => pure []
  | row :: rest => do
    let first ← readRow row
    return first :: (← readRows rest)

/-- A local retention capability, separate from the wire Observe operation.
Check the immutable sender and receiver histories before taking the common
registry lock. Keep those associations stable across the lock boundaries.
The exact ordered entries accompany the independent family binding. -/
public def retainScheduled (registry : Registry) (key : String) (family : FamilySelection)
    (rows : List FamilyRow) (tag : String) : IO (Option (Retained × FamilySource)) := do
  let outputs := family.first.output :: family.remaining
  unless (family.registration == .null) = false ∧ registry.destination = family.receiver ∧
      rows.map (·.query.selection.output) = outputs ∧ outputs.Nodup ∧
      rows.all family.matchesRow = true do return none
  Command.checkAckPaths (rows.map (·.ack.toString)).toArray
  let checked ← readRows rows
  let attachment := (toJson (checked.map Prod.fst)).compress
  registry.retainFamily key (checked.map Prod.snd).toArray tag (some attachment)

end Hydra.Store.NamedReceipt.Receiver
