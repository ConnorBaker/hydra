import HydraWorkerFilesystem.ExecutionBoundary

open Hydra.Agent.ExecutionBoundary

-- A single direct child with no delegated work. Its only effect is one
-- append of the attempt token and its own PID to the fixture's log.
private def exercise (start : Bool) (program token : String) (root : System.FilePath) : IO Unit := do
  let directory := root / "execution"
  let log := root / "effects"
  let binding : Hydra.Agent.Control.DispatchHandle := ⟨⟨12, 3⟩, ⟨2, 9, 1, token⟩⟩
  let run := do
    let child ← IO.Process.spawn { cmd := program, args := #["child", token], cwd := some root }
    let status ← child.wait
    let expected := s!"{token} {child.pid}\n"
    unless status == 17 && (← IO.FS.readFile log) == expected do
      throw (IO.userError "child effect or exit status changed")
    return ((), some s!"{expected}{status}")
  if start then
    let boundary ← Boundary.openNew directory
    let some () ← boundary.runRetaining binding run
      | throw (IO.userError "initial launch refused")
    IO.Process.exit 75

  let boundary ← Boundary.reopen directory
  let effect ← IO.FS.readFile log
  let wrong := { binding with dispatch.descriptor := "other" }
  unless wrong.occurrence == binding.occurrence && (← boundary.recoverResult wrong).isNone do
    throw (IO.userError "mismatched binding recovered a result")
  for _ in [:2] do
    unless (← boundary.recoverResult binding) == some s!"{effect}17" do
      throw (IO.userError "retained child identity or status changed")
    unless (← boundary.runRetaining binding run).isNone && (← IO.FS.readFile log) == effect do
      throw (IO.userError "retry ran the child again")
  IO.println "Hydra recovered the retained child result twice with one effect."

def main : List String → IO Unit
  | ["start", program, token, root] => exercise true program token root
  | ["recover", program, token, root] => exercise false program token root
  | _ => throw (IO.userError "expected start|recover PROGRAM TOKEN ROOT")
