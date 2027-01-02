module

public import HydraPlacement.Snapshot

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
public def maxExactUnits : Nat := 2^53 - 1

private def formatObjectiveTerm (weight : Int) (name : String) : String :=
  if weight < 0 then s!" - {weight.natAbs} {name}"
  else s!" + {weight} {name}"

private def formatModel (snapshot : Snapshot) (offers : Array Snapshot.Selection)
    (weightOf : Snapshot.Request → Int := fun _ => 1) :
    Except Error String := do
  let mut rows := #[]
  let mut columnIndex := 0
  let mut objectiveTerms := #[]
  let mut objectiveBound : Nat := 0
  for (request, requestIndex) in snapshot.requests.zipIdx do
    let w := weightOf request
    unless request.alternatives.isEmpty do
      let terms := (List.range request.alternatives.size).map fun offset =>
        s!" + 1 {column (columnIndex + offset)}"
      rows := rows.push s!"r{requestIndex}:\n{String.intercalate "\n" terms} <= 1"
      if w != 0 then
        objectiveBound := objectiveBound + w.natAbs
        for offset in List.range request.alternatives.size do
          objectiveTerms := objectiveTerms.push (formatObjectiveTerm w (column (columnIndex + offset)))
      columnIndex := columnIndex + request.alternatives.size
  if objectiveBound > maxExactUnits then
    throw (.outsideNumericDomain "objective")
  let indexedOffers := offers.zipIdx
  for (resource, dimension) in snapshot.resources.zipIdx do
    let residual := resource.limit - resource.held
    let mut total := 0
    let mut terms := #[]
    for (offer, index) in indexedOffers do
      let some charge := offer.alternative.charges[dimension]?
        | throw (.invalidSnapshot "offer resource charge vector dimension mismatch")
      if charge != 0 then
        total := total + charge
        terms := terms.push s!" + {charge} {column index}"
    unless terms.isEmpty do
      if residual > maxExactUnits || total > maxExactUnits then
        throw (.outsideNumericDomain resource.name)
      rows := rows.push s!"d{dimension}:\n{String.intercalate "\n" terms.toList} <= {residual}"
  let names := (List.range offers.size).map column
  let objective := if objectiveTerms.isEmpty then " + 0 x0" else String.intercalate "\n" objectiveTerms.toList
  return s!"Maximize\n objective:\n{objective}\nSubject To\n{String.intercalate "\n" rows.toList}\nBinary\n {String.intercalate "\n " names}\nEnd\n"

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
    let some index := (name.drop 1).toNat?
      | throw (.invalidSolution s!"invalid HiGHS column name: {name}")
    unless name == column index && index < offers.size &&
        (match values[index]? with | some none => true | _ => false) do
      throw (.invalidSolution s!"unexpected or repeated HiGHS column: {name}")
    let selected ← match value with
      | "0" => pure false
      | "1" => pure true
      | _ => throw (.invalidSolution s!"HiGHS column is not exactly binary: {field}")
    values := values.setIfInBounds index (some selected)
  return (offers.zip values).filterMap fun (offer, selected) =>
    if selected == some true then some offer else none

private def selectedObjective (snapshot : Snapshot) (selected : Array Snapshot.Selection)
    (weightOf : Snapshot.Request → Int) : Int :=
  let requests := snapshot.requestLookup selected.size
  selected.foldl (init := 0) fun acc selection =>
    acc + (requests.get selection.requestId).elim 0 weightOf

private def columnValues (snapshot : Snapshot) (offers : Array Snapshot.Selection) (lines : List String)
    (weightOf : Snapshot.Request → Int := fun _ => 1) :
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
  let expected := selectedObjective snapshot selected weightOf
  unless words objective == ["Objective", toString expected] do
    throw (.invalidSolution "HiGHS objective does not match the selected request weight sum")
  return selected

-- A solver report belongs to the already checked input, not to a new snapshot.
private def interpretReport (snapshot : Snapshot) (_ : snapshot.check = .ok ())
    (raw : String) (weightOf : Snapshot.Request → Int) : Except Error (Outcome snapshot) := do
  let lines := ((raw.splitOn "\n").map (·.trimAscii.toString)).filter (!·.isEmpty)
  let "Model status" :: modelStatus :: "# Primal solution values" :: availability :: body := lines
    | throw (.invalidSolution "malformed HiGHS solution header")
  if body.any (fun line => line == "Model status" || line == "# Primal solution values") then
    throw (.invalidSolution "repeated HiGHS solution header")
  let termination := terminationOf modelStatus
  match termination, availability with
  | .optimal, "Feasible" | .timeLimit, "Feasible" | .iterationLimit, "Feasible"
  | .solutionLimit, "Feasible" =>
    let plan : Snapshot.Plan := ⟨snapshot.id, ← columnValues snapshot (columns snapshot) body weightOf⟩
    match valid : snapshot.validate plan with
    | .ok () => return .candidate ⟨plan, valid⟩ termination
    | .error reason => throw (.invalidSolution reason)
  | .optimal, _ =>
    throw (.invalidSolution "HiGHS reported an optimum without a feasible incumbent")
  | _, "None" | _, "Infeasible" =>
    return .noIncumbent termination
  | _, _ =>
    throw (.invalidSolution s!"unexpected HiGHS primal status for {modelStatus}: {availability}")

/-- Interpret the pinned solver's raw solution format. Every column must
appear exactly once with a binary value in the primal section. Check
the objective against the selected request weight sum. Optimality remains
a solver report even after exact feasibility validation. -/
public def interpretSolution (snapshot : Snapshot) (raw : String)
    (weightOf : Snapshot.Request → Int := fun _ => 1) : Except Error (Outcome snapshot) :=
  match schema : snapshot.check with
  | .error reason => .error (.invalidSnapshot reason)
  | .ok () => interpretReport snapshot schema raw weightOf

private def duration (ms : Nat) : String :=
  let millis := (toString (1000 + ms % 1000)).drop 1
  s!"{ms / 1000}.{millis}"

private def run (config : Config) (snapshot : Snapshot) (schema : snapshot.check = .ok ())
    (lp : String) (weightOf : Snapshot.Request → Int) : IO (Except Error (Outcome snapshot)) :=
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
    return interpretReport snapshot schema (← IO.FS.readFile solution) weightOf

/-- Run the external solver for one finite snapshot. Candidate validation
uses the original natural-number quantities and complete offer identities.
Optional `weightOf` assigns integer objective weights (default `1` per request);
the sum of absolute weights is bounded by `maxExactUnits`. -/
public def solve (config : Config) (snapshot : Snapshot)
    (weightOf : Snapshot.Request → Int := fun _ => 1) : IO (Except Error (Outcome snapshot)) := do
  match schema : snapshot.check with
  | .error reason => return .error (.invalidSnapshot reason)
  | .ok () =>
    let offers := columns snapshot
    if offers.isEmpty then
      return .ok (.candidate ⟨⟨snapshot.id, #[]⟩, snapshot.validate_empty.trans schema⟩ .emptyModel)
    if !config.solver.isAbsolute || !config.timeout.isAbsolute || config.solveTimeMs == 0 then
      return .error (.processFailure "HiGHS requires absolute executable paths and a positive solve limit")
    match formatModel snapshot offers weightOf with
    | .error error => return .error error
    | .ok lp =>
      try run config snapshot schema lp weightOf
      catch error => return .error (.processFailure error.toString)

end Hydra.Scheduler.Highs
