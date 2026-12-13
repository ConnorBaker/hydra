module

public import Hydra.Scheduler.Snapshot

/-! HiGHS proposes a finite placement from the offers in one Hydra snapshot.
The model maximizes the number of selected requests. The choice among equal
solutions is solver policy. Admission still belongs to the reservation
authority.
-/

namespace Hydra.Scheduler.Highs

/-- The two executables are supplied by the deployment. The solver time
limit leaves an additional second for producing the result before timeout
sends its first termination signal. -/
public structure Config where
  solver : System.FilePath
  timeout : System.FilePath
  solveTimeMs : Nat := 1000

/-- The solver's reported reason for stopping, independent of the candidate. -/
public inductive Termination where
  | emptyModel
  | optimal
  | timeLimit
  | iterationLimit
  | solutionLimit
  | infeasible
  | unbounded
  | unboundedOrInfeasible
  | processTimeout
  | other (status : String)
  deriving DecidableEq, Repr

/-- The reported stop reason as a short service diagnostic. -/
public def Termination.description : Termination → String
  | .emptyModel => "Empty model"
  | .optimal => "Optimal"
  | .timeLimit => "Time limit reached"
  | .iterationLimit => "Iteration limit reached"
  | .solutionLimit => "Solution limit reached"
  | .infeasible => "Infeasible"
  | .unbounded => "Unbounded"
  | .unboundedOrInfeasible => "Unbounded or infeasible"
  | .processTimeout => "Solver process timeout"
  | .other status => status

public inductive Error where
  | invalidSnapshot (reason : String)
  | outsideNumericDomain (resource : String)
  | invalidSolution (reason : String)
  | processFailure (reason : String)
  deriving Repr

/-- Every exposed candidate has passed the exact checker for the supplied
snapshot. A solve may finish without an incumbent, including at its time
limit. A checked empty candidate is a distinct result. -/
public inductive Outcome (snapshot : Snapshot) where
  /-- A candidate checked against the original observation. -/
  | candidate
      (plan : { plan : Snapshot.Plan // snapshot.validate plan = .ok () })
      (termination : Termination)
  /-- The reported termination did not supply a candidate. -/
  | noIncumbent (termination : Termination)

private def terminationOf : String → Termination
  | "Optimal" => .optimal
  | "Time limit reached" => .timeLimit
  | "Iteration limit reached" => .iterationLimit
  | "Solution limit reached" => .solutionLimit
  | "Infeasible" => .infeasible
  | "Unbounded" => .unbounded
  | "Unbounded or infeasible" => .unboundedOrInfeasible
  | status => .other status

private def column (index : Nat) : String := s!"x{index}"

private def columns (snapshot : Snapshot) : Array Snapshot.Selection :=
  snapshot.requests.flatMap fun request => request.alternatives.map fun alternative =>
    ⟨request.id, request.kind, alternative⟩

/-- Integers and row activity sums at or below this bound are exactly
representable in binary64. The solver can still use numerical tolerances. -/
private def maxExactUnits : Nat := 2^53 - 1

private def formatModel (snapshot : Snapshot) (offers : Array Snapshot.Selection) :
    Except Error String := do
  let mut rows := #[]
  let mut columnIndex := 0
  for (request, requestIndex) in snapshot.requests.zipIdx do
    unless request.alternatives.isEmpty do
      let terms := (List.range request.alternatives.size).map fun offset =>
        s!" + 1 {column (columnIndex + offset)}"
      rows := rows.push s!"r{requestIndex}:\n{String.intercalate "\n" terms} <= 1"
      columnIndex := columnIndex + request.alternatives.size
  let indexedOffers := offers.zipIdx
  for (resource, dimension) in snapshot.resources.zipIdx do
    let residual := resource.limit - resource.held
    let mut total := 0
    let mut terms := #[]
    for (offer, index) in indexedOffers do
      let charge := offer.alternative.charges[dimension]!
      if charge != 0 then
        total := total + charge
        terms := terms.push s!" + {charge} {column index}"
    unless terms.isEmpty do
      if residual > maxExactUnits || total > maxExactUnits then
        throw (.outsideNumericDomain resource.name)
      rows := rows.push s!"d{dimension}:\n{String.intercalate "\n" terms.toList} <= {residual}"
  let names := (List.range offers.size).map column
  let objective := String.intercalate "\n" (names.map (s!" + 1 {·}"))
  return s!"Maximize\n objective:\n{objective}\nSubject To\n{String.intercalate "\n" rows.toList}\nBinary\n {String.intercalate "\n " names}\nEnd\n"

private def checked (snapshot : Snapshot) (selected : Array Snapshot.Selection) :
    Except Error { plan : Snapshot.Plan // snapshot.validate plan = .ok () } :=
  let plan : Snapshot.Plan := ⟨snapshot.id, selected⟩
  match valid : snapshot.validate plan with
  | .ok () => .ok ⟨plan, valid⟩
  | .error reason => .error (.invalidSolution reason)

private def binaryValues (offers : Array Snapshot.Selection) (body : List String) :
    Except Error (Array Snapshot.Selection) := do
  let words := fun (line : String) => (line.splitOn " ").filter (!·.isEmpty)
  let fields := body.take offers.size
  unless (body[offers.size]?.any (·.startsWith "# Rows ")) do
    throw (.invalidSolution "truncated or excess HiGHS column values")
  let mut values : Array (Option Bool) := Array.replicate offers.size none
  for field in fields do
    let [name, value] := words field
      | throw (.invalidSolution s!"malformed HiGHS column value: {field}")
    let some index := (name.drop 1).toString.toNat?
      | throw (.invalidSolution s!"invalid HiGHS column name: {name}")
    unless name == column index && index < offers.size && (values[index]!).isNone do
      throw (.invalidSolution s!"unexpected or repeated HiGHS column: {name}")
    let selected ← match value with
      | "0" => pure false
      | "1" => pure true
      | _ => throw (.invalidSolution s!"HiGHS column is not exactly binary: {field}")
    values := values.set! index (some selected)
  return (offers.zip values).filterMap fun (offer, selected) =>
    if selected == some true then some offer else none

private def columnValues (offers : Array Snapshot.Selection) (lines : List String) :
    Except Error (Array Snapshot.Selection) := do
  let words := fun (line : String) => (line.splitOn " ").filter (!·.isEmpty)
  let objective :: report := lines
    | throw (.invalidSolution "missing HiGHS objective")
  -- The pinned MIP writer may include this pair after the objective.
  -- Searching for columns would cross into a later section on truncation.
  let columnsStart := match report with
    | bound :: gap :: tail =>
      if bound.startsWith "Objective_bound " && gap.startsWith "MIP_rel_gap " then tail
      else report
    | _ => report
  let heading :: body := columnsStart
    | throw (.invalidSolution "missing HiGHS column section")
  unless words heading == ["#", "Columns", toString offers.size] do
    throw (.invalidSolution "HiGHS column count does not match the model")
  let selected ← binaryValues offers body
  unless words objective == ["Objective", toString selected.size] do
    throw (.invalidSolution "HiGHS objective does not match the selected request count")
  return selected

private def checkSnapshot (snapshot : Snapshot) : Except Error Unit :=
  (snapshot.validate ⟨snapshot.id, #[]⟩).mapError .invalidSnapshot

/-- Interpret the pinned solver's raw solution format. Every column must
appear exactly once with a binary value in the primal section. Check
the unit objective against the number selected. Optimality remains
a solver report even after exact feasibility validation. -/
public def interpretSolution (snapshot : Snapshot) (raw : String) : Except Error (Outcome snapshot) := do
  checkSnapshot snapshot
  let lines := ((raw.splitOn "\n").map (·.trimAscii.toString)).filter (!·.isEmpty)
  let "Model status" :: modelStatus :: "# Primal solution values" :: availability :: body := lines
    | throw (.invalidSolution "malformed HiGHS solution header")
  if body.any (fun line => line == "Model status" || line == "# Primal solution values") then
    throw (.invalidSolution "repeated HiGHS solution header")
  let termination := terminationOf modelStatus
  match termination, availability with
  | .optimal, "Feasible" | .timeLimit, "Feasible" | .iterationLimit, "Feasible"
  | .solutionLimit, "Feasible" =>
    return .candidate (← checked snapshot (← columnValues (columns snapshot) body)) termination
  | .optimal, _ =>
    throw (.invalidSolution "HiGHS reported an optimum without a feasible incumbent")
  | _, "None" | _, "Infeasible" =>
    return .noIncumbent termination
  | _, _ =>
    throw (.invalidSolution s!"unexpected HiGHS primal status for {modelStatus}: {availability}")

private def duration (ms : Nat) : String :=
  let millis := (toString (1000 + ms % 1000)).drop 1
  s!"{ms / 1000}.{millis}"

private def run (config : Config) (snapshot : Snapshot) (lp : String) :
    IO (Except Error (Outcome snapshot)) :=
  IO.FS.withTempDir fun directory => do
    let model := directory / "placement.lp"
    let options := directory / "highs.options"
    let solution := directory / "solution.txt"
    IO.FS.writeFile model lp
    IO.FS.writeFile options <| String.intercalate "\n" [
      "solution_file = solution.txt",
      "write_solution_to_file = true",
      "write_solution_style = 0",
      "large_matrix_value = 10000000000000000",
      "threads = 1",
      "output_flag = false",
      s!"time_limit = {duration config.solveTimeMs}", ""]
    let process ← IO.Process.output {
      cmd := config.timeout.toString
      args := #["--kill-after=1s", s!"{duration (config.solveTimeMs + 1000)}s",
        config.solver.toString, "--model_file", "placement.lp", "--options_file", "highs.options"]
      cwd := some directory }
    if process.exitCode == 124 then return .ok (.noIncumbent .processTimeout)
    if process.exitCode != 0 then
      return .error (.processFailure s!"HiGHS process exited with {process.exitCode}: {process.stderr.trimAscii}")
    if !(← solution.pathExists) then
      return .error (.processFailure "HiGHS did not write a solution report")
    return interpretSolution snapshot (← IO.FS.readFile solution)

/-- Run the external solver for one finite snapshot. Candidate validation
uses the original natural-number quantities and complete offer identities. -/
public def solve (config : Config) (snapshot : Snapshot) : IO (Except Error (Outcome snapshot)) := do
  if let .error error := checkSnapshot snapshot then return .error error
  let offers := columns snapshot
  if offers.isEmpty then return (checked snapshot #[]).map (Outcome.candidate · .emptyModel)
  if !config.solver.isAbsolute || !config.timeout.isAbsolute || config.solveTimeMs == 0 then
    return .error (.processFailure "HiGHS requires absolute executable paths and a positive solve limit")
  match formatModel snapshot offers with
  | .error error => return .error error
  | .ok lp =>
    try run config snapshot lp
    catch error => return .error (.processFailure error.toString)

private theorem columnValues_prefix {offers selected : Array Snapshot.Selection} {lines : List String}
    (ok : columnValues offers lines = .ok selected) :
    ∃ objective report heading body, lines = objective :: report ∧
      (objective.splitOn " ").filter (!·.isEmpty) = ["Objective", toString selected.size] ∧
      (heading.splitOn " ").filter (!·.isEmpty) = ["#", "Columns", toString offers.size] ∧
      (report = heading :: body ∨ ∃ bound gap, report = bound :: gap :: heading :: body ∧
        bound.startsWith "Objective_bound " ∧ gap.startsWith "MIP_rel_gap ") := by
  unfold columnValues at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw] at ok
  split at ok <;> try contradiction
  rename_i objective report
  split at ok <;> try contradiction
  rename_i heading body start
  split at ok <;> try contradiction
  rename_i header
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i count
  cases ok
  refine ⟨objective, report, heading, body, rfl, eq_of_beq count, eq_of_beq header, ?_⟩
  split at start
  · rename_i bound gap tail
    split at start
    · rename_i diagnostics
      exact .inr ⟨bound, gap, by rw [start], Bool.and_eq_true _ _ |>.mp diagnostics⟩
    · exact .inl start
  · exact .inl start

/-- Candidate reports contain a feasible primal heading with the exact
selected count. The column heading follows immediately or after the two
MIP diagnostics. No bound, gap or optimality claim is verified. -/
public theorem candidate_primal {s : Snapshot} {raw : String} {termination : Termination}
    {plan : { plan : Snapshot.Plan // s.validate plan = .ok () }}
    (ok : interpretSolution s raw = .ok (.candidate plan termination)) :
    ∃ status objective report heading body,
      ((raw.splitOn "\n").map (·.trimAscii.toString)).filter (!·.isEmpty) =
        "Model status" :: status :: "# Primal solution values" :: "Feasible" :: objective :: report ∧
      (objective.splitOn " ").filter (!·.isEmpty) = ["Objective", toString plan.val.selected.size] ∧
      (heading.splitOn " ").filter (!·.isEmpty) = ["#", "Columns", toString (s.requests.flatMap (·.alternatives)).size] ∧
      (report = heading :: body ∨ ∃ bound gap, report = bound :: gap :: heading :: body ∧
        bound.startsWith "Objective_bound " ∧ gap.startsWith "MIP_rel_gap ") := by
  unfold interpretSolution at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i status availability lines header
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  all_goals try solve | cases ok
  all_goals
    split at ok <;> try contradiction
    rename_i values found
    split at ok <;> try contradiction
    rename_i answer passed
    cases ok
    obtain ⟨objective, report, heading, body, rfl, count, columns, layout⟩ :=
      columnValues_prefix found
    unfold checked at passed
    dsimp only at passed
    split at passed <;> cases passed
    refine ⟨status, objective, report, heading, body, header, count, ?_, layout⟩
    simpa [Highs.columns, Array.size_flatMap] using columns

end Hydra.Scheduler.Highs
