import Hydra.Evaluator.Profiles

open Lean Hydra.Evaluator.Profiles

private def readProfile (input : String) : Except String Profile :=
  (Json.parse input).bind fromJson?

def main : IO Unit := do
  let defaulted ← IO.ofExcept <| readProfile r#"{"key":"p","source":"./jobs.nix"}"#
  let explicit ← IO.ofExcept <| readProfile
    r#"{"key":"p","source":"./jobs.nix","evaluationArgs":[],"bindingDescriptor":null}"#
  let executable := "/nix/store/evaluator/bin/iets"
  unless defaulted.evaluationArgs.isEmpty && defaulted.bindingDescriptor.isNone &&
      (defaulted.binding executable).data == (explicit.binding executable).data do
    throw (IO.userError "omitting evaluator arguments must preserve the empty-argument profile binding")
  let configured ← IO.ofExcept <| readProfile
    r#"{"key":"p","source":"./jobs.nix","evaluationArgs":["--impure"],"bindingDescriptor":{"chunk":1}}"#
  unless configured.evaluationArgs == #["--impure"] &&
      configured.bindingDescriptor == some (Json.mkObj [("chunk", toJson (1 : Nat))]) do
    throw (IO.userError "explicit evaluator arguments and binding descriptor must be retained")
  let invalid := [
    r#"{"key":"p","source":"./jobs.nix","evaluationArgs":null}"#,
    r#"{"key":"p","source":"./jobs.nix","evaluationArgs":"--impure"}"#,
    r#"{"key":"p","source":"./jobs.nix","evaluationArgs":[1]}"#]
  for input in invalid do
    if (readProfile input).isOk then
      throw (IO.userError "a supplied evaluator argument list must be an array of strings")
