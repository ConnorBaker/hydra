module

import HydraDeliveryFiles.NamedDelivery.Acknowledgement
import HydraDeliveryFiles.NamedDelivery.Files
import HydraDeliveryRpc.NamedDelivery.Archive
import HydraFoundation.Cli
import Std.Data.HashMap.Basic

/-! Serve one protected receiver's historical issuance and first confirmation.
The operator authorizes the full selection and path together. Keep the
listener behind a separately authenticated channel to trusted readers. -/

open Lean Hydra.Controller.NamedDelivery

private structure Location where
  selection : Issuance.Selection
  path : String
  deriving FromJson, ToJson

private structure Config where
  receiver : String
  port : Nat
  maxBytes : Nat
  acknowledgements : Array Location
  deriving FromJson, ToJson

private def usage := "usage: hydra-publication-archive CONFIG"

private def serveArchive (file : String) : IO Unit := do
  let c : Config ← Command.readExact file
  unless !c.receiver.trimAscii.isEmpty && !c.receiver.contains '\x00' &&
      0 < c.port && c.port < UInt16.size && !c.acknowledgements.isEmpty do
    throw (IO.userError "invalid publication archive receiver, port or index")
  Command.checkAckPaths (c.acknowledgements.map (·.path)) #[file]
  let mut paths : Std.HashMap String System.FilePath := {}
  for row in c.acknowledgements do
    let id := row.selection.invocation
    unless id.toNat?.any (fun n => n < UInt64.size && toString n == id) do
      throw (IO.userError "expected canonical publication invocation")
    let key := (toJson row.selection).compress
    if paths.contains key then throw (IO.userError "duplicate publication selection")
    paths := paths.insert key row.path
  Archive.serve "127.0.0.1" c.port.toUInt16 c.maxBytes fun selection receiver =>
    if receiver == c.receiver then paths[(toJson selection).compress]? else none

public def main : List String → IO Unit :=
  Hydra.Cli.dispatchUnit usage (Hydra.Cli.parseSingleArg usage) serveArchive
