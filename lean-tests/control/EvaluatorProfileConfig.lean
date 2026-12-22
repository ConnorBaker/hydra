import Lean.Meta.Basic
import HydraEvaluationSession.Protocol.EvaluationPrelaunch
import HydraRegistryLaws.Protocol.EvaluationRecovery

open Lean Hydra.Evaluator Hydra.Evaluator.Profiles
open Hydra.Controller.RemoteEvaluationWork (Descriptor)

-- Check private imports too. The protocols and retained inputs should be
-- usable with a different producer and no local process or store adapter.
run_meta do
  let loaded := (← getEnv).header.moduleNames
  let providers := [`HydraEvaluation.Profiles, `HydraNix.Iets, `HydraEvaluation.IetsInventoryLive,
    `HydraEvaluation.NixEvalJobs, `HydraEvaluation.InputStaging, `HydraNix.Nix]
  let found := providers.filter (loaded.contains ·)
  unless found.isEmpty do throwError "Evaluation protocols imported producers: {found}"

-- Bytes from a retained ordinary grant and prelaunch operation before
-- separating the profile contract from the producer implementations.
private def checkRetained : IO Unit := do
  let profile : Profile := ⟨"p", "./jobs.nix", #["--argstr", "α"], some (Json.mkObj [("chunk", 1)])⟩
  let binding := r#"{"bindingDescriptor":{"chunk":1},"evaluationArgs":["--argstr","α"],"executable":"/tool","profile":"p","source":"./jobs.nix"}"#.toUTF8
  let work ← IO.ofExcept (Descriptor.decode r#"{"attempt":"4","authority":"ordinary","invocation":"31","operation":[9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9],"profile":"p","profileBinding":"{\"bindingDescriptor\":{\"chunk\":1},\"evaluationArgs\":[\"--argstr\",\"α\"],\"executable\":\"/tool\",\"profile\":\"p\",\"source\":\"./jobs.nix\"}","requiresAuthority":false}"#)
  let token := ByteArray.mk (Array.replicate 32 9)
  let source := ByteArray.empty.push 0 ++ "hydra.jobset-operation.v1".toUTF8 ++ token ++ binding
  unless profile.binding "/tool" == binding && work.source == source &&
      journalBinding binding none == binding do
    throw (IO.userError "retained profile or operation binding changed")
  let request : Prelaunch.Request := ⟨work.attempt, profile.key, binding, token⟩
  let commit : Journal.Prelaunch ByteArray ByteArray := fun attempt actual outcome => do
    unless attempt == work.attempt && actual == source && outcome == r#"{"prelaunchRejected":{"diagnostic":"Evaluation cancelled before journal admission"}}"#.toUTF8 do
      throw (IO.userError "prelaunch changed the retained journal operation")
    return .created
  let .created ← Prelaunch.apply commit request | throw (IO.userError "unexpected prelaunch decision")
  if { request with profile := "other" }.validate.isOk ||
      { request with operation := token.extract 0 31 }.validate.isOk then
    throw (IO.userError "prelaunch accepted a different profile or a truncated token")

private def readProfile (input : String) : Except String Profile :=
  (Json.parse input).bind fromJson?

def main : IO Unit := do
  checkRetained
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
