module

public import HydraNotifications.Notifications.BuildDecisions
public import Lean.Data.Json
import HydraFoundation.Hex

/-! Version one of the persisted build decision format. The full event,
including its kind, identifies the occurrence. Preserve arbitrary historical
kind and decision strings when reading and writing retained receipts. -/

namespace Hydra.Controller.Notifications.BuildDecisions.V1

open Lean

deriving instance FromJson, ToJson for Subscriber, Event, Payload

/-- A journal's durable identity and the local file to exclude from the
source registry, if any. Remote locations can change on replacement. -/
public inductive Pin where
  | sqlite (database : System.FilePath) (identity : String)
  | remote (provider identity : String)

public def Pin.file : Pin → Option System.FilePath
  | .sqlite database _ => some database
  | .remote .. => none

public def Pin.identity : Pin → String
  | .sqlite _ id | .remote _ id => id

-- Existing SQLite histories keep their exact binding bytes. Changing the
-- provider cannot transfer authority to a copied prefix with the same id.
private def Pin.binding : Pin → String
  | .sqlite _ id => id
  | .remote provider id => provider ++ ":" ++ id

/-- Validate the sender and ordered roster and preserve the original
binding bytes across source adapters. Exclude any local registry path. -/
public def rosterBinding (database : Option System.FilePath) (sender : Pin)
    (subscribers : Array (Subscriber × Pin)) : Except String ByteArray := do
  let mut paths := database.toArray
  let mut identities := #[]
  for journal in #[sender] ++ subscribers.map Prod.snd do
    if let some path := journal.file then
      unless path.isAbsolute && !paths.contains path do
        throw "notifications require distinct absolute journal paths and pinned identities"
      paths := paths.push path
    unless journal.identity.utf8ByteSize == 64 && journal.identity == journal.identity.toLower &&
        (Hydra.Hex.decode journal.identity).isSome &&
        !identities.contains journal.identity do
      throw "notifications require distinct absolute journal paths and pinned identities"
    identities := identities.push journal.identity
  unless !subscribers.isEmpty && subscribers.all (fun r => !r.1.name.trimAscii.isEmpty) &&
      (subscribers.map (·.1.name)).toList.eraseDups.length == subscribers.size do
    throw "notifications require a nonempty roster of distinct named subscribers"
  let routes := subscribers.map fun (sub, inbox) => (sub, inbox.binding)
  return (toJson (sender.binding, routes)).compress.toUTF8

@[expose] public def inboxScope := "build-decisions-v1"

public def outboxScope (history : String) (subscriber : Subscriber) : String :=
  (toJson (inboxScope, history, subscriber)).compress

end Hydra.Controller.Notifications.BuildDecisions.V1
