module

public import HydraDeliveryFiles.NamedDelivery.Acknowledgement
public import HydraDeliveryNix.NamedDelivery.Publication.Managed
public import HydraDeliveryPostgres.NamedDelivery.Journal.Group
public import HydraEvaluationApi.JournalAuthority
public import HydraFoundation.Config
public import HydraSqlPostgres.Service
public import HydraTransport.Grpc
public import HydraWeb.Jobsets.NamedPublication
public import HydraWeb.Jobsets.Remote
public import HydraWebLocal.Command

/-! Named-publication receiver configuration and shared managed-route
validation helpers that stay inside `hydra-lib-web`'s declared dependencies. -/

public section

namespace Hydra.Web.Runtime.NamedPublication

open Lean Hydra.Web
open Hydra.Controller.NamedDelivery
open Hydra.Web.Jobsets.NamedPublication (SelectionKey AckPaths indexedReader indexedCall)

private structure Acknowledgement where
  project : String
  jobset : String
  invocation : String
  job : List String
  output : String
  path : String
  deriving FromJson

private def Acknowledgement.key (ack : Acknowledgement) : SelectionKey :=
  (ack.project, ack.jobset, ack.invocation, ack.job, ack.output)

private structure RemoteArchive where
  host : String
  port : Nat
  maxBytes : Nat
  deriving FromJson

private structure SharedJournal where
  postgres : Hydra.Sql.Postgres.ServiceTarget
  identity : String
  directory : String
  deriving FromJson

private structure Config where
  receiver : String
  host : String
  port : Nat
  deadlineMs : Nat
  maxBytes : Nat
  acknowledgements : Option (Array Acknowledgement)
  archive : Option RemoteArchive
  journal : Option SharedJournal
  deriving FromJson

abbrev Expected := Option Hydra.Store.PublicationEvidence.Artifact

structure Receiver where
  name : String
  deadlineMs : Nat
  reader : Expected → Nat → Publication.Reader
  journalDirectory : Option String

def validHostPortBytes (host : String) (port maxBytes : Nat) : Bool :=
  !host.trimAscii.isEmpty && !host.contains '\x00' &&
    0 < port && port < UInt16.size && 0 < maxBytes && maxBytes < UInt32.size

/-- Bind one authenticated receiver to exactly one source for its
protected issuance records. Transport RPC and archive lookup callbacks are
supplied by the service entrypoint so `hydra-lib-web` stays independent of
`hydra-lib-delivery-rpc`. -/
def openConfigWith (json : Json) (managed : Option Jobsets.RemoteConfig)
    (rpcClient : Hydra.Transport.Grpc.Endpoint → Nat → Call)
    (archiveLookup : Hydra.Transport.Grpc.Endpoint → Nat → Nat →
      Publication.Query → IO (Option Publication.Entry)) : IO Receiver := do
  let config : Config ← IO.ofExcept (fromJson? json)
  unless !config.receiver.trimAscii.isEmpty && !config.receiver.contains '\x00' &&
      validHostPortBytes config.host config.port config.maxBytes && 0 < config.deadlineMs do
    throw (IO.userError "invalid remote.namedPublication receiver or endpoint")
  let client := fun (expected : Expected) (remaining : Nat) (request : Request) => do
    unless expected.all (fun root => Publication.Managed.permits root request.order) do
      throw (IO.userError "wrong named publication artifact")
    rpcClient ⟨config.host, config.port.toUInt16, remaining⟩ config.maxBytes request
  let timedReader := fun (lookup : Expected → Nat → Publication.Query → IO (Option Publication.Entry))
      (expected : Expected) (remaining : Nat) (query : Publication.Query) => do
    if remaining == 0 then return .unavailable
    let deadline := (← IO.monoMsNow) + min remaining config.deadlineMs
    Publication.reader (lookup expected deadline) (indexedCall (client expected) deadline) query
  let reader : Expected → Nat → Publication.Reader ←
      match config.acknowledgements, config.archive, config.journal with
  | some acks, none, none =>
    Command.checkAckPaths (acks.map (·.path))
    let mut paths : AckPaths := {}
    for ack in acks do
      unless ack.invocation.toNat?.any (fun n => n < UInt64.size && toString n == ack.invocation) do
        throw (IO.userError "named publication acknowledgements require a canonical invocation")
      if paths.contains ack.key then
        throw (IO.userError "duplicate named publication selection")
      paths := paths.insert ack.key (System.FilePath.mk ack.path)
    pure fun expected => indexedReader paths config.deadlineMs (client expected)
  | none, some archive, none =>
    unless validHostPortBytes archive.host archive.port archive.maxBytes do
      throw (IO.userError "invalid named publication archive endpoint")
    let lookup := archiveLookup ⟨archive.host, archive.port.toUInt16, config.deadlineMs⟩ archive.maxBytes
    pure (timedReader fun _ => lookup)
  | none, none, some journal =>
    let some remote := managed | throw (IO.userError "publication journal requires managedWarmQueue")
    let .postgres (some psql) _ _ := remote.registry
      | throw (IO.userError "publication journal requires an explicit PostgreSQL client")
    unless !journal.identity.trimAscii.isEmpty && journal.directory.startsWith "/" do
      throw (IO.userError "invalid publication history or receiving directory")
    let service := journal.postgres.connection psql
    service.validate
    pure fun expected remaining query => do
      let some root := expected | return .unavailable
      timedReader (fun _ deadline =>
        let shared : Postgres.Journal :=
          ⟨Hydra.Sql.Postgres.readOnlyTx "publication journal requires a read-only query"
            (service.readUntil deadline), journal.identity⟩
        shared.lookup journal.directory root) expected remaining query
  | _, _, _ => throw (IO.userError "choose exactly one named publication source")
  return ⟨config.receiver, config.deadlineMs, reader, config.journal.map (·.directory)⟩

def observeArtifact (receiver : Receiver)
    (artifact : Hydra.Store.PublicationEvidence.Artifact)
    (query : Publication.Query) (deadline : Nat) :
    BaseIO (Option Hydra.Jobset.Publication) := do
  let remaining := deadline - (← IO.monoMsNow)
  if remaining == 0 then return none
  let .observed root ← receiver.reader (some artifact) remaining query | return none
  unless root == artifact do return none
  return some ⟨receiver.name, true, none⟩

def rejectNestedManagedKeys (options : Hydra.Config.JsonObj) : IO Unit := do
  if options.contains "managedSuccessor" then throw (IO.userError "set managedSuccessor at the top level")
  if options.contains "groupedManaged" then throw (IO.userError "set groupedManaged at the top level")

def journalBackedPub (pub : Option Json) : Bool :=
  pub.all fun p => p == .null ||
    (Hydra.Config.decodeObj p (Hydra.Config.optField (α := Json) · "journal")).toOption.join.isSome

structure ManagedSuccessor where
  id : Hydra.Evaluator.JournalAuthority.Id
  route : Option Jobsets.RemoteEvaluator := none

def parseManagedSuccessor (fields : Hydra.Config.JsonObj) :
    Hydra.Config.Validate String (Option ManagedSuccessor) :=
  match fields.get? "managedSuccessor" with
  | none => .ok none
  | some peer =>
    (Hydra.Config.fieldD fields "groupedManaged" false).andThen fun grouped =>
      if !grouped then .fail "managedSuccessor requires groupedManaged"
      else match peer.getObj? with
      | .error err => .fail err
      | .ok options =>
        let fieldCheck := Hydra.Config.checkFields options
          #["authority", "host", "port", "maxConcurrent", "deadlineMs", "reportReconstructionBytes"]
          (fun _ => "unexpected managedSuccessor field")
        let authCheck := (Hydra.Config.field (α := String) options "authority").andThen fun authority =>
          Hydra.Config.Validate.ofExcept (Hydra.Evaluator.JournalAuthority.parse authority)
        let routeCheck :=
          (fun host port maxConc deadline recon => (host, port, maxConc, deadline, recon)) <$>
            Hydra.Config.optField (α := String) options "host" <*>
            Hydra.Config.optField (α := Nat) options "port" <*>
            Hydra.Config.optField (α := Nat) options "maxConcurrent" <*>
            Hydra.Config.optField (α := Nat) options "deadlineMs" <*>
            Hydra.Config.optField (α := Nat) options "reportReconstructionBytes"
        (fieldCheck *> Prod.mk <$> authCheck <*> routeCheck).andThen
          fun (id, (host?, port?, maxConc?, deadline?, recon?)) =>
            let checks :=
              Hydra.Config.Validate.guard (maxConc?.all fun mc => 0 < mc && mc ≤ 256)
                "invalid managedSuccessor maxConcurrent" *>
              Hydra.Config.Validate.guard (deadline?.all (0 < ·))
                "invalid managedSuccessor deadlineMs" *>
              Hydra.Config.Validate.guard (recon?.all fun bytes => 0 < bytes && bytes < UInt32.size)
                "invalid managedSuccessor reportReconstructionBytes"
            let builtRoute := match host?, port? with
              | none, none => .ok none
              | some host, some port =>
                Hydra.Config.Validate.ensure
                  (Hydra.Transport.Grpc.validClientHost host && 0 < port && port < UInt16.size)
                  "invalid managedSuccessor host or port"
                  (some ⟨id.val, host, port, none⟩)
              | _, _ => .fail "managedSuccessor route requires both host and port"
            (checks *> builtRoute).map fun route => some ⟨id, route⟩

end Hydra.Web.Runtime.NamedPublication
