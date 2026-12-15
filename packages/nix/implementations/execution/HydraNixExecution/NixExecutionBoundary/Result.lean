module

public import HydraNixExecution.ExecutionAuthority
public import HydraNixExecution.NativeResult
public import HydraWorker.Protocol.WorkerControl.ColdResult

/-! Replay a retained Nix result under the original selection. The worker
uses the same evidence projection for freshly returned and recovered bundles. -/

namespace Hydra.Agent.NixExecutionBoundary.Result

open Hydra.Agent.ExecutionAuthority (NixSelection)
open Hydra.Protocol.WorkerControl (Evidence)
open Hydra.Protocol.WorkerControl.ColdResult (Readback Request)
open Hydra.Store.Realization (Bundle)
open Hydra.WorkerExecution (Phase)

/-- The original Nix derivation document and build report retained together. -/
public structure Payload where
  /-- The derivation document read by the original executor. -/
  derivation : String
  /-- The build report from the original execution. -/
  report : String

/-- Interpret the original result under this exact Nix work selection. -/
public def Payload.interpret (payload : Payload) (selection : NixSelection) : Option Bundle :=
  (Agent.interpretRealization selection.target selection.storeDir selection.job selection.output
    payload.derivation payload.report).toOption

/-- Project the historical, single-output evidence carried by the worker. -/
public def Payload.check (payload : Payload) (selection : NixSelection) : Option Evidence :=
  (payload.interpret selection).bind NativeResult.evidenceOf

/-- The named result comes from the same bundle accepted by the native
interpreter under the original selection. -/
public theorem Payload.check_recovers_bundle (payload : Payload) (selection : NixSelection)
    {evidence : Evidence} (recovered : payload.check selection = some evidence) :
    ∃ bundle, Agent.interpretRealization selection.target selection.storeDir selection.job selection.output
        payload.derivation payload.report = .ok bundle ∧
      bundle.derivationPath = evidence.derivationPath ∧
      bundle.outputs.toList = [(evidence.outputName, evidence.outputPath)] := by
  obtain ⟨bundle, interpreted, observed⟩ := Option.bind_eq_some_iff.mp recovered
  have accepted : Agent.interpretRealization selection.target selection.storeDir selection.job
      selection.output payload.derivation payload.report = .ok bundle := by
    cases replayed : Agent.interpretRealization selection.target selection.storeDir selection.job
        selection.output payload.derivation payload.report with
    | error => simp [interpret, replayed, Except.toOption] at interpreted
    | ok => simpa [interpret, replayed, Except.toOption] using interpreted
  exact ⟨bundle, accepted, NativeResult.evidenceOf_exact observed⟩

open Hydra.Realization (Interpretation)
open Hydra.Evaluator

/-- The worker echo supplies the selected path in the target store and agrees
with any path fixed at admission. The origin needs separate evidence. -/
public theorem Payload.check_selection {payload : Payload} {s : NixSelection}
    {echo : Evidence}
    (ok : payload.check s = some echo) :
    echo.derivationPath = s.job.drvPath ∧ echo.outputName = s.output ∧
    Evaluator.Outputs.agrees s.job.outputs s.output echo.outputPath = true ∧
    ∃ bundle, payload.interpret s = some bundle ∧ bundle.client = s.target ∧
      bundle.storeDir = s.storeDir ∧
      bundle.interpretation.output s.job.drvPath s.output = some echo.outputPath := by
  obtain ⟨bundle, accepted, drv, outputs⟩ := Payload.check_recovers_bundle payload s ok
  obtain ⟨root, client, dir, path, single, agrees⟩ := interpretRealization_sound accepted
  simp [single] at outputs
  obtain ⟨name, rfl⟩ := outputs
  rw [← name]
  refine ⟨drv.symm.trans root, rfl, agrees, bundle, ?_, client, dir,
    (bundle.interpretation_output_iff _ _ _).mpr ⟨root.symm, ?_⟩⟩
  · simp [Payload.interpret, accepted, Except.toOption]
  · exact (Bundle.singleton_output_iff single _ _).mpr ⟨rfl, rfl⟩

/-- Two successful replays of the same selection admit a common interpretation
of their selected outputs exactly when they report the same path. This forgets
unselected siblings, provenance and artifact contents. -/
public theorem Payload.shared_iff {left right : Payload} {s : NixSelection}
    {x y : Evidence}
    (a : left.check s = some x) (b : right.check s = some y) :
    (∃ l r w, left.interpret s = some l ∧ right.interpret s = some r ∧
      l.interpretation.Extends w ∧ r.interpretation.Extends w) ↔ x.outputPath = y.outputPath := by
  obtain ⟨dx, nx, _, l, hl, _, _, lookL⟩ := Payload.check_selection a
  obtain ⟨dy, ny, _, r, hr, _, _, lookR⟩ := Payload.check_selection b
  constructor
  · rintro ⟨l', r', w, hl', hr', el, er⟩
    cases Option.some.inj (hl.symm.trans hl')
    cases Option.some.inj (hr.symm.trans hr')
    exact Option.some.inj (((Interpretation.extends_iff _ _).mp el _ _ _ lookL).symm.trans
      ((Interpretation.extends_iff _ _).mp er _ _ _ lookR))
  · intro equal
    obtain ⟨first, seen, dl, ol⟩ := Payload.check_recovers_bundle left s a
    obtain ⟨second, read, dr, oright⟩ := Payload.check_recovers_bundle right s b
    refine ⟨first, second, first.interpretation, ?_, ?_, ?_, ?_⟩
    · simp [Payload.interpret, seen, Except.toOption]
    · simp [Payload.interpret, read, Except.toOption]
    · exact (Interpretation.extends_iff _ _).mpr (fun _ _ _ h => h)
    · rw [Interpretation.extends_iff]
      intro d n p obs
      rw [second.interpretation_output_iff, Bundle.singleton_output_iff (Array.toList_inj.mp oright)] at obs
      rw [first.interpretation_output_iff, Bundle.singleton_output_iff (Array.toList_inj.mp ol)]
      simpa only [dl, dr, dx, dy, nx, ny, equal] using obs

/-- An evaluator literal suffices for agreement across successful replays. -/
public theorem Payload.literal_shared {left right : Payload} {s : NixSelection}
    {x y : Evidence}
    (a : left.check s = some x) (b : right.check s = some y)
    {p : String} (literal : Outputs.named s.job.outputs s.output = [some p]) :
    ∃ l r w, left.interpret s = some l ∧ right.interpret s = some r ∧
      l.interpretation.Extends w ∧ r.interpretation.Extends w := by
  apply (Payload.shared_iff a b).mpr
  have ax := (Payload.check_selection a).2.2.1
  have by' := (Payload.check_selection b).2.2.1
  simp [Outputs.agrees, literal] at ax by'
  exact ax.symm.trans by'

/-- Instantiating the cold observation with the native checker identifies the
exact retained binding and work as well as the Nix bundle supplying the reply. -/
public theorem observed_nix_result {Binding Work : Type} [DecidableEq Binding] [DecidableEq Work]
    (read : Readback Binding Work Payload) (request : Request Binding Work)
    (resolve : Work → NixSelection) {phase : Phase} {evidence : Evidence}
    (observed : (read.observe request (·.interpret (resolve request.work))).map
      (fun reply => (reply.1, reply.2.bind NativeResult.evidenceOf)) = some (phase, some evidence)) :
    let selection := resolve request.work
    ∃ transcript bundle,
      read.phase = some phase ∧ read.claim = some request.binding ∧
      read.terminal = .joined (some transcript) ∧ transcript.binding = request.binding ∧
      transcript.work = request.work ∧
      Agent.interpretRealization selection.target selection.storeDir selection.job selection.output
        transcript.payload.derivation transcript.payload.report = .ok bundle ∧
      bundle.derivationPath = evidence.derivationPath ∧
      bundle.outputs.toList = [(evidence.outputName, evidence.outputPath)] := by
  let selection := resolve request.work
  let check : Payload → Option Evidence := (·.check selection)
  have checkedReply : read.observe request check = some (phase, some evidence) :=
    (read.observe_bind request (·.interpret selection) NativeResult.evidenceOf).symm.trans observed
  obtain ⟨phaseRead, returned⟩ := (read.observed_success_iff request check phase evidence).mp checkedReply
  obtain ⟨_, transcript, _, terminal, _, _, claim, binding, work, checked⟩ :=
    (read.result_exact request check evidence).mp returned
  obtain ⟨bundle, interpreted, derivation, outputs⟩ := Payload.check_recovers_bundle _ selection checked
  exact ⟨transcript, bundle, phaseRead, claim, terminal, binding, work, interpreted, derivation, outputs⟩

end Hydra.Agent.NixExecutionBoundary.Result
