module

public import HydraDelivery.NamedDelivery
public import HydraDeliveryFiles.NamedDelivery.Acknowledgement
import HydraDeliveryFiles.NamedDelivery.Files
public import HydraStore.NamedReceipt.Probe
import HydraFoundation.Config
public import HydraFoundationAlgebras.NonEmpty
import HydraStore.NamedReceipt
import HydraStore.Retention

/-! The receiving authority serves one locally provisioned order. Keep its
registry and order record together across restarts. A first confirmation
pins the receiving reference. Later calls can only observe it. -/

namespace Hydra.Store.NamedReceipt.Receiver

open Lean Retention Controller.NamedDelivery

private structure OrderRecord where
  order : Order
  report : Json

private instance : FromJson OrderRecord where
  fromJson? json := Hydra.Config.decodeObj json fun fields =>
    OrderRecord.mk <$>
      Hydra.Config.field fields "order" <*>
      Hydra.Config.field fields "report"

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
      let stored : OrderRecord ← IO.ofExcept (Json.parse raw >>= fromJson?)
      let report := stored.report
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

-- The first report is immutable. Read the atomically published marker
-- without entering the writer path, even for a missing or pending record.
private def confirmedMarker (order : Order) (claim : Claim) (registry : Registry) :
    IO (String × String) := do
  let path := registry.directory / (claim.key ++ ".delivery.json")
  unless (← Command.regular path) && (← Command.regular (registry.directory / ".lock")) do
    throw (IO.userError "missing confirmed receiving history")
  let raw ← IO.FS.readFile path
  let stored : OrderRecord ← IO.ofExcept (Json.parse raw >>= fromJson?)
  let report := stored.report
  unless raw == record order report && report != .null do
    throw (IO.userError "expected the confirmed receiving order")
  let reference ← IO.ofExcept (checkReport claim order.directory report)
  return (raw, reference)

/-- Recover one confirmed order. The protected history supplies the first
reference. Every probe or observation checks the identical marker and
retained closure again. This route cannot stage or install. -/
public def resumeOnly (order : Order) (registry : Registry) : IO Call := do
  let claim ← IO.ofExcept order.check
  unless registry.destination == claim.destination && registry.directory.toString == order.directory do
    throw (IO.userError "delivery order names a different registry")
  let saved ← confirmedMarker order claim registry
  discard <| observe claim registry saved.2
  return fun q => do
    unless q.order == order && q.check.isOk &&
        (q.action == .probe || q.action == .observe saved.2) do
      return ⟨q, .refused⟩
    unless (← confirmedMarker order claim registry) == saved do
      throw (IO.userError "changed confirmed receiving history")
    let result ← observe claim registry saved.2
    return ⟨q, .confirmed (← IO.ofExcept (encode result.retained))⟩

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

/-- Authorized output names in order, guaranteed non-empty. -/
@[expose] public def FamilySelection.outputs (f : FamilySelection) : Hydra.NonEmpty String :=
  ⟨f.first.output, f.remaining⟩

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
  /-- When provisioned, require the complete original issuer event at the ACK. -/
  original? : Option Issuance.Stored := none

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
  let issued : Issuance.Stored := ⟨event.issued, some event.winner, event.registration?⟩
  unless row.original?.all (fun e => toJson e == toJson issued) = true ∧
      (order == row.authorized) = true ∧ row.query.workerPath = some claim.root.path ∧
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
  let outputs := family.outputs.toList
  unless (family.registration == .null) = false ∧ registry.destination = family.receiver ∧
      rows.map (·.query.selection.output) = outputs ∧ outputs.Nodup ∧
      rows.all family.matchesRow = true do return none
  Command.checkAckPaths (rows.map (·.ack.toString)).toArray
  let checked ← readRows rows
  let attachment := (toJson (checked.map Prod.fst)).compress
  registry.retainFamily key (checked.map Prod.snd).toArray tag (some attachment)

/-- Independently approved issuer record and corresponding protected sender path. -/
public structure FamilyInput where
  /-- Complete original event from the issuer, including selection and winner. -/
  issued : Issuance.Stored
  /-- Local ACK with its publication and lock companions. -/
  ack : String
  deriving FromJson, ToJson

/-- Immutable operator policy for one receiving family. The list of approved
issuances fixes the complete output order independently of sender files. -/
public structure FamilyPolicy where
  /-- Dedicated retention key in the receiving registry. -/
  key : String
  /-- Canonical directory of the existing receiving authority. -/
  directory : String
  /-- Logical label on all approved orders. -/
  receiver : String
  /-- First authorized output. -/
  first : FamilyInput
  /-- Remaining outputs for this same occurrence and job. -/
  remaining : List FamilyInput
  deriving FromJson, ToJson

/-- Authorized inputs in order, guaranteed non-empty. -/
@[expose] public def FamilyPolicy.inputs (p : FamilyPolicy) : Hydra.NonEmpty FamilyInput :=
  ⟨p.first, p.remaining⟩

/-- Selection fixed by the first approved occurrence and all its output names. -/
public def FamilyPolicy.selection (p : FamilyPolicy) : FamilySelection :=
  let e := p.first.issued
  ⟨e.request.selection, p.remaining.map (·.issued.request.selection.output),
    e.registration?.getD .null, e.citation.derivation, e.request.history, e.request.scope, p.receiver⟩

private def provision (registry : Registry) (input : FamilyInput) : IO FamilyRow := do
  let e := input.issued
  let some winner := e.winner? | throw (IO.userError "missing authorized family winner")
  let claim ← IO.ofExcept e.order.check
  let (member, _) ← openLocal registry.nix registry.client registry.directory
    claim.destination registry.storeDir
  let query : Publication.Query := ⟨e.request.selection, 0, e.citation, e.evidence,
    Publication.handle winner, e.request.receiver, some winner.path, e.registration?⟩
  return ⟨query, e.order, input.ack, member, some e⟩

/-- Read the exact regular policy under its own lock. -/
public def readFamilyPolicy (file : System.FilePath) : IO FamilyPolicy := Command.withLock file do
  unless ← Command.regular file do throw (IO.userError "missing family policy")
  Command.readExact file

/-- Distinguish the protected member check from verification of the independent hold. -/
public def familyReport (pin : Retained) (source : FamilySource) : Except String Json := do
  let origin := match source with | .members => "members" | .existing => "existing"
  return Json.mkObj [("source", toJson origin), ("receipt", ← encode pin)]

/-- Retain or recheck the configured family at the appointed local store.
Keep the policy, ACK pairs and their lock names protected and disjoint
from the registry. Never use an incoming order to choose these paths. -/
public def runFamily (nix : System.FilePath) (client : Nix.Client)
    (file : System.FilePath) (key : String) : IO Json := do
  let reserved := #[file.toString, file.toString ++ ".new", file.toString ++ ".lock"]
  Command.checkAckPaths #[] reserved
  let policy ← readFamilyPolicy file
  unless policy.key = key do throw (IO.userError "unexpected receiving family key")
  let inputs := policy.inputs.toList
  let acks := (inputs.map (·.ack)).toArray
  Command.checkAckPaths acks (reserved.push policy.directory)
  unless (reserved ++ acks).all (fun p => p != policy.directory &&
      !p.startsWith (policy.directory ++ "/")) do
    throw (IO.userError "family inputs overlap the receiving registry")
  unless (← IO.FS.realPath policy.directory).toString == policy.directory do
    throw (IO.userError "expected canonical family registry")
  let (registry, _) ← openLocal nix client policy.directory policy.receiver "/nix/store"
  let rows ← inputs.mapM (provision registry)
  let tag ← freshTag
  let some (pin, source) ← retainScheduled registry key policy.selection rows tag
    | throw (IO.userError "receiving family unavailable")
  IO.ofExcept (familyReport pin source)

end Hydra.Store.NamedReceipt.Receiver
