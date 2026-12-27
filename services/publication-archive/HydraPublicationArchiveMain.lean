module

import HydraDeliveryFiles.NamedDelivery.Acknowledgement
import HydraDeliveryFiles.NamedDelivery.Files
import HydraDeliveryRpc.NamedDelivery.Archive
import HydraFoundationIo.ServiceCli
import Std.Data.ExtTreeMap

/-! Serve one protected receiver's historical issuance and first confirmation.
The operator authorizes the full selection and path together. Keep the
listener behind a separately authenticated channel to trusted readers. -/

open Cli Lean Hydra.ServiceCli Hydra.Controller.NamedDelivery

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

private def runArchive (p : Parsed) : IO UInt32 := do
  let file := p.positionalArg! "config" |>.as! System.FilePath
  let c : Config ← Command.readExact file
  unless !c.receiver.trimAscii.isEmpty && !c.receiver.contains '\x00' &&
      0 < c.port && c.port < UInt16.size && !c.acknowledgements.isEmpty do
    throw (IO.userError "invalid publication archive receiver, port or index")
  Command.checkAckPaths (c.acknowledgements.map (·.path)) #[file.toString]
  let mut paths : Std.ExtTreeMap String System.FilePath compare := {}
  for row in c.acknowledgements do
    let id := row.selection.invocation
    unless id.toNat?.any (fun n => n < UInt64.size && toString n == id) do
      throw (IO.userError "expected canonical publication invocation")
    let key := (toJson row.selection).compress
    if paths.contains key then throw (IO.userError "duplicate publication selection")
    paths := paths.insert key row.path
  Archive.serve "127.0.0.1" c.port.toUInt16 c.maxBytes fun selection receiver =>
    if receiver == c.receiver then paths[(toJson selection).compress]? else none
  return 0

private def cmd : Cmd := `[Cli|
  "hydra-publication-archive" VIA runArchive;
  "Serve historical publication issuance and first confirmations."

  ARGS:
    config : System.FilePath; "Path to canonical JSON archive configuration."
]

public def main (args : List String) : IO UInt32 :=
  runWithCleanup (pure ()) cmd args
