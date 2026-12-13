module

public import HydraNixExecution.LaunchDescriptor

/-!
A provisioned worker can accept new named derivations through one fixed
origin and target. The retained descriptor chooses the work. The worker's
scope is an eligibility check on that choice, including the system reported
by the provisioned origin's derivation query.
-/

namespace Hydra.Agent.LaunchScope

open Hydra.Agent.ExecutionAuthority (NixSelection)
open Hydra.Agent.LaunchDescriptor (Expected)
open Hydra.Evaluator

/-- The configured scope for exact work that need not be pre-enumerated. -/
public structure Scope where
  /-- The label identifying this provisioned scope in a launch descriptor. -/
  profile : String
  /-- The fixed origin from which derivations are observed and staged. -/
  origin : Store.Nix.Client
  /-- The fixed store in which the named output is to be realized. -/
  target : Store.Nix.Client
  /-- The logical path namespace shared by the two stores. -/
  storeDir : System.FilePath
  /-- The systems for which this scope accepts derivations. -/
  systems : Array String

/-- Reconstruct the admitted job for the descriptor's one selected output.
An unknown output path is retained as an unknown path in the request. -/
public def job (expected : Expected) : Iets.Job :=
  ⟨expected.derivationPath, #[(expected.outputName, expected.outputPath)]⟩

/-- A dispatch must state the full route for dynamic work. The configured
scope may confirm that route without filling in any omitted selection. -/
public def acceptsRoute (scope : Scope) (expected : Expected) : Prop :=
  expected.profile = scope.profile ∧ expected.originStore = some scope.origin.store ∧
    expected.targetStore = some scope.target.store ∧ expected.storeDir = some scope.storeDir.toString

instance (scope : Scope) (expected : Expected) : Decidable (acceptsRoute scope expected) := by
  unfold acceptsRoute
  infer_instance

/-- The exact dispatch fits a provisioned scope and designates one valid
derivation installable. This check does not consult either store. -/
public structure Launch (scope : Scope) (expected : Expected) where
  private mk ::
  /-- The requested route agrees with the provisioned route. -/
  route : acceptsRoute scope expected
  /-- The exact derivation and named output selected by the dispatch. -/
  request : DerivationEvidence.Request scope.storeDir (job expected) expected.outputName

/-- Refuse legacy aliases and descriptors with an omitted or changed route.
The launch fixes the evaluated derivation, output name, and optional path. -/
public def resolve (scope : Scope) (descriptor : String) :
    Except String (Σ expected : Expected, Launch scope expected) := do
  let .exact expected ← LaunchDescriptor.decode descriptor
    | throw "a provisioned realization scope requires an exact launch descriptor"
  if route : acceptsRoute scope expected then
    let request ← DerivationEvidence.request scope.storeDir (job expected) expected.outputName
    return ⟨expected, ⟨route, request⟩⟩
  else
    throw "the exact launch descriptor does not name this provisioned realization scope"

/-- On acceptance, the launch's expected work is exactly what the retained
descriptor decodes to. -/
public theorem resolve_exact {scope : Scope} {descriptor : String} {expected : Expected}
    {launch : Launch scope expected} (accepted : resolve scope descriptor = .ok ⟨expected, launch⟩) :
    LaunchDescriptor.decode descriptor = .ok (.exact expected) := by
  cases decoded : LaunchDescriptor.decode descriptor with
  | error message => simp [resolve, decoded, Bind.bind, Except.bind] at accepted
  | ok decodedValue =>
    cases decodedValue with
    | legacy profile => simp [resolve, decoded, Bind.bind, Except.bind] at accepted
    | exact retained =>
      by_cases matched : acceptsRoute scope retained
      · cases checked : DerivationEvidence.request scope.storeDir (job retained) retained.outputName with
        | error message =>
          simp [resolve, decoded, matched, checked, Bind.bind, Except.bind] at accepted
        | ok request =>
          simp only [resolve, decoded, Bind.bind, Except.bind, dite_eq_left matched, checked,
            Pure.pure, Except.pure, Except.ok.injEq] at accepted
          cases congrArg Sigma.fst accepted
          rfl
      · simp [resolve, decoded, matched, Bind.bind, Except.bind] at accepted

/-- Project the exact work for the realizing adapter from the checked launch. -/
public def Launch.selection {scope : Scope} {expected : Expected} (_ : Launch scope expected) :
    NixSelection :=
  ⟨scope.origin, scope.target, scope.storeDir, job expected, expected.outputName⟩

/-- Even across different scope policies, accepting the same descriptor
preserves the same store addresses, derivation, and selected output. The
deployment supplies the pinned Nix executables and physical store identity. -/
public theorem Launch.same_work {first second : Scope} {expected : Expected}
    (left : Launch first expected) (right : Launch second expected) :
    left.selection.origin.store = right.selection.origin.store ∧
    left.selection.target.store = right.selection.target.store ∧
    left.selection.storeDir = right.selection.storeDir ∧
    left.selection.job = right.selection.job ∧ left.selection.output = right.selection.output := by
  have toOrigin := (Option.some.inj (left.route.2.1.symm.trans right.route.2.1))
  have toTarget := (Option.some.inj (left.route.2.2.1.symm.trans right.route.2.2.1))
  have directory := (Option.some.inj (left.route.2.2.2.symm.trans right.route.2.2.2))
  exact ⟨toOrigin, toTarget, congrArg System.FilePath.mk directory, rfl, rfl⟩

/-- The exact launch and a checked derivation for an eligible system.
The scheduler may consult a provisioned replica before placement. -/
public structure Prepared (scope : Scope) (expected : Expected)
    (source : Store.Nix.Client := scope.origin) where
  private mk ::
  /-- The selected route and work. -/
  launch : Launch scope expected
  /-- The exact graph observed by the provisioned metadata client. -/
  observed : Agent.ObservedDerivation source launch.request
  /-- The graph's required system is in the scope's configured allowlist. -/
  eligible : observed.observation.derivation.system ∈ scope.systems

/-- Check the derivation and required system with a scoped reader. The
output and worker system check apply to each launch independently. -/
public def Launch.inspectUsing {scope : Scope} {expected : Expected} (launch : Launch scope expected)
    (read : Agent.DerivationReader) (source : Store.Nix.Client) : IO (Prepared scope expected source) := do
  let observed ← read source launch.request
  if eligible : observed.observation.derivation.system ∈ scope.systems then
    return ⟨launch, observed, eligible⟩
  else
    throw (IO.userError s!"the worker does not support {observed.observation.derivation.system}")

/-- Check the derivation and required system in a selected metadata store.
Identifying its observation with the worker origin requires separate evidence. -/
public def Launch.inspect {scope : Scope} {expected : Expected} (launch : Launch scope expected)
    (nix : System.FilePath) (source : Store.Nix.Client) : IO (Prepared scope expected source) :=
  launch.inspectUsing (Agent.observeDerivation nix) source

/-- Check a fresh launch against the provisioned origin before consuming a
launch permit. The eventual launch still requires the exact current grant.
Historical result recovery uses the recorded descriptor and retained evidence. -/
public def Launch.prepare {scope : Scope} {expected : Expected} (launch : Launch scope expected)
    (nix : System.FilePath) : IO (Prepared scope expected) :=
  launch.inspect nix scope.origin

end Hydra.Agent.LaunchScope
