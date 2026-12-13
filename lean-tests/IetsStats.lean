import HydraEvaluationLaws.IetsStats

open Hydra.Evaluator

private def job := "\"attrPath\":[\"a.b\",\"job\"],\"drvPath\":\"/nix/store/example.drv\",\"outputs\":{\"out\":null}"
private def diagnostic := "\"attrPath\":[\"rejected\"],\"error\":\"fixture error\",\"fatal\":false"

private def reports : Array String := #[
  "{" ++ job ++ "}",
  "{" ++ job ++ ",\"stats\":{\"wallMs\":0,\"allocBytes\":12}}",
  "{" ++ diagnostic ++ ",\"stats\":{\"wallMs\":\"unsupported\",\"allocBytes\":18446744073709551615}}",
  "{" ++ job ++ ",\"stats\":{\"wallMs\":5,\"allocBytes\":0.125,\"futureCounter\":14}}",
  "{" ++ diagnostic ++ ",\"stats\":{\"wallMs\":-1,\"allocBytes\":18446744073709551616}}",
  "{" ++ job ++ ",\"stats\":null}"
]

def main : IO Unit := do
  let attempt : Journal.Attempt := ⟨7, 9⟩
  let source := "bound source and evaluation arguments"
  let start := 3
  let rows := reports.mapIdx fun index line => Journal.ReportAt.mk (start + index) line.toUTF8
  let terminal := some (Journal.Terminal.mk (start + rows.size) (IetsJournal.encodeTerminal .completed))
  let raw : Journal.Reader String ByteArray ByteArray :=
    ⟨fun _ _ _ => pure (.page ⟨attempt, source, start, rows, terminal⟩)⟩
  let reader := IetsJournal.unmanagedReader raw
  let .page page ← reader.readPage attempt start rows.size
    | throw (IO.userError "expected typed page")
  let expected : Array (IetsStats.Observation String) := #[
    ⟨attempt, source, 4, ["a.b", "job"], ⟨some 0, some 12⟩⟩,
    ⟨attempt, source, 5, ["rejected"], ⟨none, some 18446744073709551615⟩⟩,
    ⟨attempt, source, 6, ["a.b", "job"], ⟨some 5, none⟩⟩
  ]
  unless IetsStats.observations page = expected do
    throw (IO.userError "counter projection changed the report citation or mishandled optional fields")
  unless page.reports.map (fun row => row.report.2) == reports &&
      page.terminal == some ⟨start + rows.size, .completed⟩ do
    throw (IO.userError "optional counters must leave the report bytes and terminal unchanged")
  let .page replay ← reader.readPage attempt start rows.size
    | throw (IO.userError "expected exact page on replay")
  unless IetsStats.observations replay = expected do
    throw (IO.userError "replaying the page changed the samples")
  IO.println "Iets journal counter projection preserves report citations and handles missing counters"
