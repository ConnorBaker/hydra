import HydraElasticitySystemd.WarmPool
import HydraElasticitySystemdLaws.WarmPool

/-! Independent processes drive an otherwise idle managed worker. The
fixture never grants work or opens its PostgreSQL launch gate. -/

open Lean (Json)
open Hydra.Controller.WarmPool

private def bit : String → IO Bool
  | "0" => pure false
  | "1" => pure true
  | _ => throw (IO.userError "expected zero or one")

def main (args : List String) : IO Unit := do
  let path :: rest := args | throw (IO.userError "missing fixture configuration")
  let c : Systemd.Config ← IO.ofExcept ((Json.parse (← IO.FS.readFile path)).bind Lean.fromJson?)
  match rest with
  | ["install"] => Systemd.install c
  | ["inspect"] => IO.println (← Systemd.inspect c)
  | ["acquire", token] => IO.println (← Systemd.acquire c token)
  | ["receipt", token, desired] => IO.println (← Systemd.acknowledged c token (← bit desired))
  | owner :: command =>
    let some epoch := owner.toNat? | throw (IO.userError "missing actuator owner")
    -- Manager state alone never advertises a ready worker.
    let api := Systemd.provider c epoch (fun _ => pure false) (fun _ => pure ())
    match command with
    | ["observe"] =>
      let view ← api.observe c.claimant
      unless view.serving.isNone do throw (IO.userError "unexpected serving worker")
      IO.println view.version
    | ["set", token, desired] => api.set c.claimant token (← bit desired)
    | _ => throw (IO.userError "expected observe or set")
  | _ => throw (IO.userError "missing actuator command")
