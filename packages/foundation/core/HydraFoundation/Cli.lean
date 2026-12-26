module

public import HydraFoundation.Config
public import HydraFoundation.Config.Derive
public import Std.Async.Signal
public import Std.Async.Timer

/-! Shared command-line argument parsing, `--help` handling, usage reporting,
and JSON configuration loading for Hydra service entry points. -/

@[expose] public section

namespace Hydra.Cli

open Lean (FromJson Json fromJson?)

/-- Result of parsing CLI arguments before executing a command. -/
inductive Outcome (α : Type) where
  | help (usage : String)
  | parsed (value : α)
  deriving Repr, DecidableEq, Inhabited

/-- Return `true` for the standard `--help` and `-h` flags. -/
def isHelpFlag (arg : String) : Bool :=
  arg == "--help" || arg == "-h"

/-- Fail argument parsing with the given usage message. -/
def failUsage {α : Type} (usage : String) : Except String α :=
  .error usage

/-- Require `value` to be one of `allowed`, failing with `usage` otherwise. -/
def requireOneOf (usage : String) (allowed : Array String) (value : String) :
    Except String String :=
  if allowed.contains value then .ok value else .error usage

/-- Parse an optional trailing boolean flag from remaining arguments. -/
def parseOptionalFlag (usage flag : String) : List String → Except String Bool
  | [] => .ok false
  | [arg] => if arg == flag then .ok true else .error usage
  | _ => .error usage

/-- Parse a single positional argument. -/
def parseSingleArg (usage : String) : List String → Except String String
  | [arg] => .ok arg
  | _ => .error usage

/-- Handle `--help`/`-h` before delegating to `parse`. -/
def parseWithHelp (usage : String) (parse : List String → Except String α)
    (args : List String) : Except String (Outcome α) :=
  match args with
  | [arg] =>
    if isHelpFlag arg then .ok (.help usage)
    else .parsed <$> parse args
  | _ => .parsed <$> parse args

/-- Handle `--help`/`-h` both standalone and after `prefixCount` wrapper
arguments, delegating otherwise. -/
def parseWrappedHelpAt (prefixCount : Nat) (fullUsage wrappedUsage : String)
    (parse : List String → Except String α) (args : List String) :
    Except String (Outcome α) :=
  match args with
  | [arg] =>
    if isHelpFlag arg then .ok (.help fullUsage)
    else .parsed <$> parse args
  | _ =>
    if args.length == prefixCount + 1 then
      match args.drop prefixCount with
      | [arg] =>
        if isHelpFlag arg then .ok (.help wrappedUsage)
        else .parsed <$> parse args
      | _ => .parsed <$> parse args
    else .parsed <$> parse args

/-- Handle `--help`/`-h` both standalone and after a two-argument wrapper
prefix (such as tool paths injected by a Nix wrapper), delegating otherwise. -/
def parseWrappedHelp (fullUsage wrappedUsage : String)
    (parse : List String → Except String α) (args : List String) :
    Except String (Outcome α) :=
  parseWrappedHelpAt 2 fullUsage wrappedUsage parse args

/-- Execute a parsed CLI command returning an explicit exit code.
`--help`/`-h` prints usage to stdout and exits `0`; usage or parse errors
raise `IO.userError`. -/
def run (parse : List String → Except String (Outcome α))
    (action : α → IO UInt32) (args : List String) : IO UInt32 := do
  match parse args with
  | .ok (.help text) =>
    IO.println text
    return 0
  | .ok (.parsed value) => action value
  | .error err => throw (IO.userError err)

/-- Execute a parsed CLI command returning `Unit`.
`--help`/`-h` prints usage to stdout and returns cleanly; usage or parse errors
raise `IO.userError`. -/
def runUnit (parse : List String → Except String (Outcome α))
    (action : α → IO Unit) (args : List String) : IO Unit := do
  match parse args with
  | .ok (.help text) => IO.println text
  | .ok (.parsed value) => action value
  | .error err => throw (IO.userError err)

/-- Convenience runner combining `parseWithHelp` and `run`. -/
def dispatch (usage : String) (parse : List String → Except String α)
    (action : α → IO UInt32) (args : List String) : IO UInt32 :=
  run (parseWithHelp usage parse) action args

/-- Convenience runner combining `parseWithHelp` and `runUnit`. -/
def dispatchUnit (usage : String) (parse : List String → Except String α)
    (action : α → IO Unit) (args : List String) : IO Unit :=
  runUnit (parseWithHelp usage parse) action args

/-- Convenience runner combining `parseWrappedHelpAt` and `run` when the
same usage text applies with or without wrapper arguments. -/
def dispatchWrappedAt (prefixCount : Nat) (usage : String)
    (parse : List String → Except String α) (action : α → IO UInt32)
    (args : List String) : IO UInt32 :=
  run (parseWrappedHelpAt prefixCount usage usage parse) action args

/-- Convenience runner combining `parseWrappedHelpAt` and `runUnit` when the
same usage text applies with or without wrapper arguments. -/
def dispatchWrappedUnitAt (prefixCount : Nat) (usage : String)
    (parse : List String → Except String α) (action : α → IO Unit)
    (args : List String) : IO Unit :=
  runUnit (parseWrappedHelpAt prefixCount usage usage parse) action args

/-- Print `message` to stderr and return `code` (default `1`). -/
def exitError (message : String) (code : UInt32 := 1) : IO UInt32 := do
  IO.eprintln message
  return code

/-- Read and parse a JSON file without decoding to a specific type. -/
def parseJsonFile (path : System.FilePath) : IO Json := do
  let input ← IO.FS.readFile path
  IO.ofExcept (Json.parse input)

/-- Read and decode a JSON file with a custom `Except String` decoder,
prefixing parse or decode failures with `errorPrefix` when non-empty. -/
def readJsonWith {α : Type} (path : System.FilePath)
    (decode : Json → Except String α) (errorPrefix : String := "") : IO α := do
  let input ← IO.FS.readFile path
  match Json.parse input >>= decode with
  | .ok value => pure value
  | .error err =>
    let message := if errorPrefix.isEmpty then err else s!"{errorPrefix}: {err}"
    throw (IO.userError message)

/-- Read and decode a JSON configuration file, prefixing parse/decode failures
with `errorPrefix` when non-empty. -/
def readJsonFile {α : Type} [FromJson α] (path : System.FilePath)
    (errorPrefix : String := "") : IO α :=
  readJsonWith path fromJson? errorPrefix

/-- Read and validate a JSON object file whose keys belong to `allowed`. -/
def readStrictJsonObject (path : System.FilePath) (allowed : Array String)
    (formatKey : String → String := fun key => s!"unexpected field '{key}'")
    (errorPrefix : String := "") : IO Json :=
  readJsonWith path (fun json =>
    Hydra.Config.decodeObj json (fun obj =>
      Hydra.Config.checkFields obj allowed formatKey *> .ok json)) errorPrefix

/-- Poll `step` serially at `intervalMs` intervals until `step` returns `true`,
`SIGTERM`/`SIGINT` arrives, or the task is canceled.
Returns `true` if `step` signaled completion, `false` if interrupted or canceled.
Errors thrown by `step` are passed to `onError` and polling continues. -/
def pollWithSignals (intervalMs : Nat) (step : IO Bool)
    (onError : IO.Error → IO Unit)
    (invalidIntervalMsg : String := "expected a positive uint32 poll interval") :
    IO Bool := do
  unless 0 < intervalMs && intervalMs < UInt32.size do
    throw (IO.userError invalidIntervalMsg)
  let terminate ← Std.Async.Signal.Waiter.mk .sigterm false
  try
    let interrupt ← Std.Async.Signal.Waiter.mk .sigint false
    try
      let stop : Array (Std.Async.Selectable Bool) := #[
        .case terminate.selector fun () => pure true,
        .case interrupt.selector fun () => pure true]
      discard terminate.wait
      discard interrupt.wait
      (do
        let mut done := false
        let mut stopped := false
        while !done && !stopped do
          if ← IO.checkCanceled then
            stopped := true
            break
          if (← Std.Async.Selectable.tryOne stop).isSome then
            stopped := true
            break
          try
            done ← step
          catch cause =>
            onError cause
          if done then break
          if (← IO.checkCanceled) || (← Std.Async.Selectable.tryOne stop).isSome then
            stopped := true
            break
          let delay ← Std.Async.Selector.sleep (.ofNat intervalMs)
          stopped ← Std.Async.Selectable.one (stop.push (.case delay fun () => pure false))
        return done
        : Std.Async.Async Bool).block
    finally
      interrupt.stop
  finally
    terminate.stop

/-- Poll `pass` serially at `intervalMs` intervals until `SIGTERM`/`SIGINT`
arrives or the task is canceled. Errors thrown by `pass` are passed to `onError`. -/
def pollUnitWithSignals (intervalMs : Nat) (pass : IO Unit)
    (onError : IO.Error → IO Unit)
    (invalidIntervalMsg : String := "expected a positive uint32 poll interval") :
    IO Unit := do
  discard <| pollWithSignals intervalMs (pass *> pure false) onError invalidIntervalMsg

end Hydra.Cli
