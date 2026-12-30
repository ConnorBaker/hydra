module

public import HydraEvaluationNixCache.IetsInventoryJournal

/-! Run the opt-in Iets collector as a headless direct producer. Retain its
original mixed rows under the process command and caller-attested context. -/

namespace Hydra.Evaluator.IetsInventoryLive

open Lean
open Journal (Attempt Writer)
open ShardPlanner (Geometry)

/-- Pass one bound source after the collector options. -/
public inductive Source where
  /-- An input file or an evaluator-supported source reference. -/
  | file (path : String)
  /-- A UTF-8 expression passed without shell interpretation. -/
  | expression (text : String)

private def Source.arguments : Source → Except String (Array String)
  | .file path =>
    if path.isEmpty || path.startsWith "-" || path.contains '\x00' then
      .error "invalid Iets inventory source argument"
    else .ok #[path]
  | .expression text =>
    if text.contains '\x00' then .error "Iets inventory expression contains NUL"
    else .ok #["--expr", text]

private def checkOptions (options : Array String) : Except String Unit := do
  let reserved := #["--", "--emit-branch-inventory", "--chunks", "--chunk", "--chunk-depth",
    "--worker", "--worker-args-from-pipe", "--constituents", "--expr", "-E"]
  let mut memory := false
  for (arg, index) in options.zipIdx do
    if arg.contains '\x00' || reserved.any (fun flag => arg == flag || arg.startsWith (flag ++ "=")) ||
        arg.startsWith "--max-memory-size=" || arg.startsWith "-E" then
      throw "caller options override the bound Iets collector command"
    if arg == "--max-memory-size" then
      if memory then throw "duplicate Iets collector memory option"
      memory := true
      let some value := options[index + 1]? | throw "missing Iets collector memory size"
      let some size := value.toNat? | throw "invalid Iets collector memory size"
      unless size > 0 && size < UInt64.size && toString size == value do
        throw "Iets inventory needs a positive collector memory size"

/-- A command configured for one exact collector partition. -/
public structure Command (geometry : Geometry) where
  private mk ::
  private chunk : Fin geometry.count
  private executable : String
  private arguments : Array String
  private controlled : Option IetsContext.Launch

/-- Compile the opt-in collector arguments without altering the caller's
attestation or the journal binding chosen by the profile authority. -/
public def prepareCommand {geometry : Geometry} (chunk : Fin geometry.count) (executable : System.FilePath)
    (source : Source) (options : Array String := #[]) (controlled : Option IetsContext.Launch := none) :
    Except String (Command geometry) := do
  unless executable.isAbsolute && !executable.toString.contains '\x00' do
    throw "Iets inventory needs an absolute collector executable"
  checkOptions options
  let source ← source.arguments
  let args := #["--emit-branch-inventory"] ++ geometry.flags chunk ++ options ++ source
  if let some launch := controlled then
    unless launch.matches executable.toString args do
      throw "Iets inventory command differs from the verified launch"
  return ⟨chunk, executable.toString, args, controlled⟩

/-- One exact opt-in launch and the journal identity derived from it. -/
public structure Launch (geometry : Geometry) where
  private mk ::
  /-- The authority, attempt, and command binding of this collector. -/
  invocation : IetsInventoryJournal.Invocation geometry
  private command : Command geometry

/-- Bind the executable and all arguments, including the inventory feature
and partition, before a fresh journal can launch. The deployment supplies a
trusted collector and attests the actual source contents and evaluation context. -/
public def prepare {geometry : Geometry} (authority : String) (attempt : Attempt)
    (chunk : Fin geometry.count) (executable : System.FilePath) (source : Source)
    (context : ByteArray) (options : Array String := #[]) : Except String (Launch geometry) := do
  unless !authority.trimAscii.isEmpty && !context.isEmpty do
    throw "Iets inventory needs a bound authority and evaluation context"
  let command ← prepareCommand chunk executable source options
  let binding := (toJson ("hydra.iets.branch-inventory.v1", authority, command.executable, command.arguments,
    context.data.map UInt8.toNat)).compress.toUTF8
  return ⟨⟨⟨authority, attempt, binding⟩, chunk⟩, command⟩

/-- Capture a fresh collector using the ordinary Iets process lifecycle. Each
accepted row is committed before the callback returns. The limit applies to
all physical rows, including diagnostics and inventories. If exceeded, the
previously committed prefix remains available without a terminal marker. -/
public def Command.capture {geometry : Geometry} (command : Command geometry) (store : Writer ByteArray ByteArray ByteArray)
    (producer : IetsInventory.Producer) (rowLimit : Nat) (processes : Option Iets.Processes := none) :
    BaseIO (Except Capture.Error (Capture.Result (Except Iets.RunError Unit))) :=
  IetsInventoryJournal.capture store ⟨producer, command.chunk⟩ fun append => do
    let accepted ← IO.mkRef 0
    Iets.runRaw command.executable command.arguments (fun row => do
      let count ← accepted.get
      if count == rowLimit then throw (IO.userError "Iets inventory row limit exhausted")
      append row
      accepted.set (count + 1)) processes command.controlled

/-- Capture with the binding created for the headless launch. -/
public def capture {geometry : Geometry} (store : Writer ByteArray ByteArray ByteArray)
    (launch : Launch geometry) (rowLimit : Nat) (processes : Option Iets.Processes := none) :
    BaseIO (Except Capture.Error (Capture.Result (Except Iets.RunError Unit))) :=
  launch.command.capture store launch.invocation.producer rowLimit processes

end Hydra.Evaluator.IetsInventoryLive
