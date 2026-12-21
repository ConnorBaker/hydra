module

public import HydraStoreNixLaws.RealizationRefinement
public import HydraNix.Direct
public import HydraNix.Realization
public import HydraNixLaws.Direct
public import HydraNixLaws.Realization
import all HydraStoreNixLaws.RealizationRefinement
import all HydraStore.RealizationObservations
import all HydraNix.Direct
import all HydraNix.Realization
import all HydraNixLaws.Direct
import HydraStoreNixLaws.PublicationEvidence
public import HydraFoundationProof.WP
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic

/-! Which commands supplied a direct or dynamic realization? Keep the selected
target, evaluation source, optional activity collector and IO worlds
through interpretation. Physical store identity remains external. -/

namespace Hydra.Agent.NixInvocation

open Hydra.Store Hydra.Evaluator Hydra.Store.Realization
open Hydra.WP Std.WP
local notation "Trace" => Option NixActivities.Observer

/-- The worker invokes its configured Nix executable. The separate
nix-store executable in the client is for later store queries. -/
@[expose] public def command (nix : System.FilePath) (target : Nix.Client)
    (args : Array String) : IO.Process.SpawnArgs where
  cmd := nix.toString
  args := #["--store", target.store, "--extra-experimental-features", "nix-command"] ++ args

/-- Demand precisely this output, including when its path is unknown.
A distinct origin is the evaluation store for this build. -/
@[expose] public def arguments (origin target : Nix.Client) (job : Iets.Job)
    (output : String) (trace : Trace) : Array String :=
  #["build", "--no-link", "--json"] ++
    (if origin.store == target.store then #[] else #["--eval-store", origin.store]) ++
    (if trace.isSome then #["--log-format", "internal-json"] else #[]) ++
    #["--", s!"{job.drvPath}^{output}"]

/-- Collect the build report and exit code, draining the activity
stream when requested. The derivation query uses the plain branch. -/
@[expose] public def invoke (cmd : IO.Process.SpawnArgs)
    (trace : Option (System.FilePath × NixActivities.Observer)) : IO IO.Process.Output :=
  match trace with
  | none => IO.Process.output cmd
  | some (dir, observe) => NixActivities.output cmd dir observe

variable {nix dir : System.FilePath} {origin target : Nix.Client} {job : Iets.Job}
    {output : String} {trace : Trace} {s t : World} {result : Realization.Bundle}
    {args : Array String} {capture : Option (System.FilePath × NixActivities.Observer)}

section
set_option experimental.vcgen true

private theorem returned {text : String}
    (ok : runNix nix target args capture none none s = .ok text t) :
    ∃ reply, invoke (command nix target args) capture s = .ok reply t ∧
      reply.exitCode = 0 ∧ reply.stdout = text := by
  apply Triple.of_ok ok
  unfold runNix
  cases capture <;> dsimp only <;> vcgen
  all_goals subst_vars
  all_goals exact ⟨_, by assumption, eq_of_beq (by assumption), rfl⟩

/-- The client either failed to supply an output at all or returned a
nonzero status. Valid-looking stdout does not override the latter. -/
@[expose] public def Failed (cmd : IO.Process.SpawnArgs) (operation : String)
    (capture : Option (System.FilePath × NixActivities.Observer))
    (s t : World) (err : IO.Error) : Prop :=
  invoke cmd capture s = .error err t ∨
    ∃ reply, invoke cmd capture s = .ok reply t ∧ reply.exitCode ≠ 0 ∧
      let details := if reply.stderr.isEmpty then "" else "\n" ++ reply.stderr
      err = IO.userError s!"Nix {operation} exited with code {reply.exitCode}{details}"

private theorem failed {err : IO.Error}
    (bad : runNix nix target args capture none none s = .error err t) :
    Failed (command nix target args) (args[0]?.getD "command") capture s t err := by
  apply Triple.of_error bad
  unfold runNix
  cases capture <;> dsimp only <;> vcgen
  all_goals subst_vars
  all_goals try exact .inl (by assumption)
  all_goals exact .inr ⟨_, by assumption, fun h => (by assumption : ¬(_ == 0) = true) (by simp [h]), rfl⟩

/-- For different selectors, stage the derivation before querying the
target. Equal selectors skip copying even with different query tools. -/
@[expose] public def Staged (nix : System.FilePath) (origin target : Nix.Client)
    (job : Iets.Job) (s t : World) : Prop :=
  if origin.store == target.store then s = t
  else origin.copyDerivationTo nix target job.drvPath s = .ok () t

private theorem mapError_ok {α ε ε' : Type} {f : ε → ε'} {x : Except ε α} {a : α}
    (h : x.mapError f = .ok a) : x = .ok a := by
  cases x <;> cases h; rfl

private theorem mapBind_ok {α β ε ε' : Type} {f : ε → ε'} {x : Except ε α} {g : α → Except ε' β}
    {b : β} (h : (x.mapError f >>= g) = .ok b) : ∃ a, x = .ok a ∧ g a = .ok b :=
  let ⟨a, hx, hg⟩ := except_bind_ok h; ⟨a, mapError_ok hx, hg⟩

private theorem requested {selected : DerivationEvidence.Request dir job output}
    (ok : select dir job output s = .ok selected t) :
    DerivationEvidence.request dir job output = .ok selected ∧ s = t := by
  apply Triple.of_ok ok
  unfold select
  vcgen
  all_goals subst_vars
  · rename_i hreq
    exact mapError_ok hreq
  · rfl

private theorem checked {selected : DerivationEvidence.Request dir job output}
    {obs : ObservedDerivation target selected}
    (ok : observeDerivation nix target selected s = .ok obs t) :
    ∃ read, IO.Process.output (command nix target #["derivation", "show", "--", job.drvPath])
      none s = .ok read t ∧ read.exitCode = 0 ∧
      interpretDerivation target selected read.stdout = .ok obs := by
  apply Triple.of_ok ok
  unfold observeDerivation fetch
  vcgen
  subst_vars
  rename_i hcall _ hparse _ hdone
  obtain ⟨read, observed, zero, rfl⟩ := returned hcall
  exact ⟨read, observed, zero, by simpa [interpretDerivation, hparse, Bind.bind, Except.bind] using hdone⟩

/-- Successful selection and staging precede this checked target read.
The build begins at the world where the query finished. -/
public def Prepared (nix : System.FilePath) (origin target : Nix.Client)
    (dir : System.FilePath) (job : Iets.Job) (output : String) (s t : World)
    (read : IO.Process.Output) : Prop :=
  ∃ selected obs a,
    DerivationEvidence.request dir job output = .ok selected ∧ Staged nix origin target job s a ∧
    IO.Process.output (command nix target #["derivation", "show", "--", job.drvPath])
      none a = .ok read t ∧ read.exitCode = 0 ∧
    interpretDerivation target selected read.stdout = .ok obs

/-- The actual commands and successful observations for one call,
including the full target report before projecting the requested name. -/
@[expose] public def Built (nix : System.FilePath) (origin target : Nix.Client)
    (dir : System.FilePath) (job : Iets.Job) (output : String) (trace : Trace)
    (s t : World) (result : Realization.Bundle) : Prop :=
  ∃ read build u, Prepared nix origin target dir job output s u read ∧
    invoke (command nix target (arguments origin target job output trace))
      (trace.map (dir, ·)) u = .ok build t ∧ build.exitCode = 0 ∧
    interpretRealization target dir job output read.stdout build.stdout = .ok result

private theorem built {selected : DerivationEvidence.Request dir job output} {a : World}
    (request : DerivationEvidence.request dir job output = .ok selected)
    (staged : Staged nix origin target job s a)
    (ok : buildSelected nix origin target selected trace none none a = .ok result t) :
    Built nix origin target dir job output trace s t result := by
  apply Triple.of_ok ok
  unfold buildSelected
  vcgen
  subst_vars
  rename_i u hgot _ hran _ hacc
  obtain ⟨read, query, valid, parsed⟩ := checked hgot
  obtain ⟨build, process, zero, rfl⟩ := returned hran
  refine ⟨read, build, u, ⟨selected, observed, a, request, staged, query, valid, parsed⟩, process, zero, ?_⟩
  simpa only [interpretRealization, request, parsed, Bind.bind, Except.bind] using hacc

/-- The exact origin, target and demand are preserved through the IO
calls, including the target read after a cross-store copy. -/
public theorem realized
    (ok : realizeFrom nix origin target dir job output trace s = .ok result t) :
    Built nix origin target dir job output trace s t result := by
  apply Triple.of_ok ok
  unfold realizeFrom select
  vcgen
  all_goals subst_vars
  · rename_i hreq hsame _ _ hbuild
    exact built (mapError_ok hreq) (by simp [Staged, hsame]) hbuild
  · rename_i hreq hdiff _ _ hcopied _ _ hran
    exact built (mapError_ok hreq) (by simpa [Staged, hdiff] using hcopied) hran

/-- The selected path is a singleton under the target client, including
when neither the admitted job nor its declaration provided the path. -/
public theorem Built.selection (ok : Built nix origin target dir job output trace s t result) :
    result.derivationPath = job.drvPath ∧ result.client = target ∧ result.storeDir = dir ∧
      ∃ path, result.outputs = #[(output, path)] ∧ Outputs.agrees job.outputs output path = true := by
  obtain ⟨_, _, _, _, _, _, accepted⟩ := ok
  exact interpretRealization_sound accepted

/-- A failed target read either fails the exact command or rejects
the document returned by a zero-status command for this selection. -/
public def QueryFailed (nix : System.FilePath) (target : Nix.Client)
    {dir : System.FilePath} {job : Iets.Job} {output : String}
    (selected : DerivationEvidence.Request dir job output) (s t : World) (err : IO.Error) : Prop :=
  let cmd := command nix target #["derivation", "show", "--", job.drvPath]
  Failed cmd "derivation" none s t err ∨
    ∃ reply why, IO.Process.output cmd none s = .ok reply t ∧ reply.exitCode = 0 ∧
      interpretDerivation target selected reply.stdout = .error why ∧
      err = IO.userError (toString why)

private theorem queryFailed {selected : DerivationEvidence.Request dir job output} {err : IO.Error}
    (bad : observeDerivation nix target selected s = .error err t) :
    QueryFailed nix target selected s t err := by
  apply Triple.of_error bad
  unfold observeDerivation fetch
  vcgen
  all_goals subst_vars
  · rename_i hcall _ hparse _ hcheck
    obtain ⟨read, query, zero, rfl⟩ := returned hcall
    exact .inr ⟨read, _, query, zero,
      by simpa only [interpretDerivation, hparse, Bind.bind, Except.bind] using hcheck, rfl⟩
  · rename_i hcall _ hcheck
    obtain ⟨read, query, zero, rfl⟩ := returned hcall
    exact .inr ⟨read, _, query, zero, by simp only [interpretDerivation, hcheck, Bind.bind, Except.bind], rfl⟩
  · exact .inl (failed (by assumption))

/-- A worker error can precede the build, come from the command, or
follow a zero status whose output failed the selection checks. -/
@[expose] public def Rejected (nix : System.FilePath) (origin target : Nix.Client)
    (dir : System.FilePath) (job : Iets.Job) (output : String) (trace : Trace)
    (s t : World) (err : IO.Error) : Prop :=
  (∃ why, DerivationEvidence.request dir job output = .error why ∧ s = t ∧ err = IO.userError (toString (IO.userError why))) ∨
  ∃ selected, DerivationEvidence.request dir job output = .ok selected ∧
    ((origin.store ≠ target.store ∧ origin.copyDerivationTo nix target job.drvPath s = .error err t) ∨
     (∃ a, Staged nix origin target job s a ∧ QueryFailed nix target selected a t err) ∨
     ∃ read u, Prepared nix origin target dir job output s u read ∧
       let cmd := command nix target (arguments origin target job output trace)
       let collector := trace.map (dir, ·)
       Failed cmd ((arguments origin target job output trace)[0]?.getD "command") collector u t err ∨
       ∃ reply why, invoke cmd collector u = .ok reply t ∧ reply.exitCode = 0 ∧
         interpretRealization target dir job output read.stdout reply.stdout = .error why ∧
         err = IO.userError (toString why))

variable {err : IO.Error}

private theorem rejectedBuild {selected : DerivationEvidence.Request dir job output} {a : World}
    (request : DerivationEvidence.request dir job output = .ok selected)
    (staged : Staged nix origin target job s a)
    (bad : buildSelected nix origin target selected trace none none a = .error err t) :
    Rejected nix origin target dir job output trace s t err := by
  refine .inr ⟨selected, request, .inr ?_⟩
  apply Triple.of_error bad
  unfold buildSelected
  vcgen
  all_goals subst_vars
  · rename_i u hgot _ hran _ hrej
    obtain ⟨read, query, valid, parsed⟩ := checked hgot
    obtain ⟨reply, process, zero, rfl⟩ := returned hran
    exact .inr ⟨read, u, ⟨selected, observed, a, request, staged, query, valid, parsed⟩,
      .inr ⟨reply, _, process, zero,
        by simpa only [interpretRealization, request, parsed, Bind.bind, Except.bind] using hrej, rfl⟩⟩
  · rename_i u hgot _ _ hfault
    obtain ⟨read, query, valid, parsed⟩ := checked hgot
    exact .inr ⟨read, u, ⟨selected, observed, a, request, staged, query, valid, parsed⟩, .inl (failed hfault)⟩
  · exact .inl ⟨a, staged, queryFailed (by assumption)⟩

/-- Classify the actual failure boundary without inferring that the
worker left either store unchanged. -/
public theorem rejected
    (bad : realizeFrom nix origin target dir job output trace s = .error err t) :
    Rejected nix origin target dir job output trace s t err := by
  apply Triple.of_error bad
  unfold realizeFrom select
  vcgen
  all_goals subst_vars
  · rename_i hreq hsame _ _ hbad
    exact rejectedBuild (mapError_ok hreq) (by simp [Staged, hsame]) hbad
  · rename_i hreq hdiff _ _ hcopied _ _ hbad
    exact rejectedBuild (mapError_ok hreq) (by simpa [Staged, hdiff] using hcopied) hbad
  · rename_i hreq hdiff _ _ hfault
    exact .inr ⟨_, mapError_ok hreq, .inl ⟨by simpa using hdiff, hfault⟩⟩
  · rename_i hreq
    cases h : DerivationEvidence.request dir job output <;> simp [Except.mapError, h] at hreq
    subst hreq
    exact .inl ⟨_, h, rfl, rfl⟩

end

/-- For the worker's singleton projection, the existing observation table
accepts exactly the target scope with no conflicting prior path. This also
applies to a floating output discovered for the first time. -/
public theorem Built.accept_iff (ok : Built nix origin target dir job output trace s t result)
    (state : Realization.Observations) :
    (∃ next, state.accept result = .ok next) ↔
      target = state.client ∧ dir = state.storeDir ∧
      ∀ prior, state.interpretation.output job.drvPath output = some prior →
        result.outputs = #[(output, prior)] := by
  obtain ⟨root, client, namespaceEq, path, single, _⟩ := ok.selection
  constructor
  · rintro ⟨next, accepted⟩
    obtain ⟨_, _, same, dirEq⟩ := Realization.Observations.accept_scope accepted
    refine ⟨client.symm.trans same, namespaceEq.symm.trans dirEq, ?_⟩
    intro prior seen
    have old := (Realization.Observations.accept_output_iff accepted _ _ _).mpr (.inl seen)
    have new := (Realization.Observations.accept_output_iff accepted job.drvPath output path).mpr
      (.inr ⟨root.symm, by simp [single]⟩)
    rw [Option.some.inj (old.symm.trans new)]
    exact single
  · rintro ⟨same, dirEq, agree⟩
    simp only [Hydra.Realization.Interpretation.output_eq, Realization.Observations.interpretation,
      Option.bind_some] at agree
    cases known : state.paths[(job.drvPath, output)]? with
    | none =>
      simp [Realization.Observations.accept, single, root, client, namespaceEq, same, dirEq,
        Realization.addPath, known, List.foldlM_cons, Bind.bind, Except.bind, pure, Except.pure]
    | some prior =>
      simp [Realization.Observations.accept, agree prior known, root, client, namespaceEq, same,
        dirEq, Realization.addPath, known, List.foldlM_cons, Bind.bind, Except.bind, pure, Except.pure]

/-- Every sibling checked in a worker bundle comes from this invocation’s
own successful build stdout, interpreted using its target query. -/
public theorem Built.report (ok : Built nix origin target dir job output trace s t result) :
    ∃ read build u document full path,
      Prepared nix origin target dir job output s u read ∧
      invoke (command nix target (arguments origin target job output trace))
        (trace.map (dir, ·)) u = .ok build t ∧ build.exitCode = 0 ∧
      DerivationJson.parse read.stdout = .ok document ∧
      Realization.observeBuild target dir document job.drvPath build.stdout = .ok full ∧
      full.selectOutput? output = some (path, result) ∧ result.reportedOutputs = full.outputs := by
  obtain ⟨read, build, u, prepared, called, zero, checked⟩ := ok
  unfold interpretRealization at checked
  obtain ⟨_, _, checked⟩ := except_bind_ok checked
  obtain ⟨obs, parsed, checked⟩ := except_bind_ok checked
  obtain ⟨full, path, observed, chosen, _⟩ := interpretSelected_sound checked
  have doc : DerivationJson.parse read.stdout = .ok obs.document := by
    unfold interpretDerivation parseReply Reply.check at parsed
    split at parsed
    · cases parsed
    · rename_i document decoded
      simp only [Bind.bind, Except.bind] at parsed
      split at parsed <;> cases parsed
      exact decoded
  exact ⟨read, build, u, obs.document, full, path, prepared, called, zero, doc, observed,
    chosen, (Realization.Bundle.selectOutput_report chosen).trans (Realization.observeBuild_outputs observed)⟩

/-- The ordinary table always accepts two successful direct selections
of distinct names from this job. It only sees their projections, even
when neither underlying report would support the combined answer. -/
public theorem Built.distinct {other : String} {observer : Trace} {a b : World}
    {second : Realization.Bundle}
    (firstCall : Built nix origin target dir job output trace s t result)
    (secondCall : Built nix origin target dir job other observer a b second)
    (different : output ≠ other) :
    ∃ middle final, (Realization.Observations.empty target dir).accept result = .ok middle ∧
      middle.accept second = .ok final := by
  have absent : ∀ name path, (Realization.Observations.empty target dir).interpretation.output
      job.drvPath name ≠ some path := by
    simp [Realization.Observations.empty, Realization.Observations.interpretation,
      Hydra.Realization.Interpretation.output_eq]
  obtain ⟨middle, accepted⟩ := (firstCall.accept_iff _).mpr
    ⟨rfl, rfl, fun _ found => (absent _ _ found).elim⟩
  obtain ⟨client, namespaceEq, _⟩ := Realization.Observations.accept_scope accepted
  obtain ⟨_, _, _, path, single, _⟩ := firstCall.selection
  have next : ∃ final, middle.accept second = .ok final := by
    refine (secondCall.accept_iff middle).mpr ⟨client.symm, namespaceEq.symm, ?_⟩
    intro prior known
    rcases (Realization.Observations.accept_output_iff accepted _ _ _).mp known with old | ⟨_, member⟩
    · exact (absent _ _ old).elim
    · simp [single, Ne.symm different] at member
  exact ⟨middle, next.choose, accepted, next.choose_spec⟩

/-- After checking separate direct calls against a single generated
transcript, every demanded name has a real staged invocation at its
resolved path. The worker job here is the terminal derivation. The
caller attributes these calls to the demand and supplies its transcript. -/
public theorem coordinated {root : Realization.Bundle} {reports : List Realization.GeneratedReport}
    {chain : Realization.ChainObservation} {calls : List Realization.Bundle} {names : List String}
    (observed : Realization.observeGeneratedChain root reports = .ok chain)
    (returned : ∀ worker ∈ calls, ∃ name observer a b,
      realizeFrom nix origin target dir job name observer a = .ok worker b)
    (checked : chain.terminal.checkDemand names calls = true) :
    ∀ name ∈ names, ∃ worker ∈ calls, ∃ observer a b path,
      Built nix origin target dir job name observer a b worker ∧
      job.drvPath = chain.terminal.derivationPath ∧ target = chain.terminal.client ∧
      dir = chain.terminal.storeDir ∧ worker.outputs = #[(name, path)] ∧
      chain.observed.interpretation.resolveOutput chain.observed.asDerivation root.derivationPath
        (reports.map Realization.GeneratedReport.outputName) name = some path := by
  obtain ⟨agree, covered⟩ := Realization.Bundle.checkDemand_iff.mp checked
  intro name demanded
  obtain ⟨worker, included, found⟩ := covered name demanded
  obtain ⟨path, read⟩ := Option.isSome_iff_exists.mp found
  obtain ⟨output, observer, a, b, run⟩ := returned worker included
  have invoked := realized run
  obtain ⟨drv, client, directory, selected, single, _⟩ := invoked.selection
  have member := Realization.Bundle.output_mem read
  obtain ⟨same, scope, terminal, chosen, _⟩ := agree worker included
  have exactPath := (chosen name path member).2
  obtain ⟨rfl, rfl⟩ : name = output ∧ path = selected := by simpa [single] using member
  exact ⟨worker, included, observer, a, b, _, invoked, drv.symm.trans terminal,
    client.symm.trans same, directory.symm.trans scope, single,
    Realization.observeGeneratedChain_output observed exactPath⟩

section Generated

variable {name terminal : String} {additional : List String} {result : GeneratedResult}

private theorem oneStep {root : Bundle} {report : GeneratedReport} {chain : ChainObservation}
    (ok : observeGeneratedChain root [report] = .ok chain) :
    observeGeneratedBuild root report.outputName report.document report.report = .ok chain.terminal := by
  unfold observeGeneratedChain at ok
  obtain ⟨initial, _, ok⟩ := except_bind_ok ok
  simp only [observeChain] at ok
  obtain ⟨child, hChild, ok⟩ := except_bind_ok ok
  obtain ⟨_, _, ok⟩ := except_bind_ok ok
  cases ok
  exact hChild

/-- A staged producer, a query of its chosen child at the target, then
one nested build at that target. Each command starts where the last ended.
The synthetic child requests validate all terminal names against one child
document. They supply no second evaluation or execution authority. -/
public def Generated (nix : System.FilePath) (origin target : Nix.Client)
    (dir : System.FilePath) (job : Iets.Job) (name terminal : String)
    (s t : World) (result : GeneratedResult) (additional : List String := []) : Prop :=
  let child := result.chain.terminal.derivationPath
  let outputs := String.intercalate "," (terminal :: additional)
  ∃ a b read build,
    Built nix origin target dir job name none s a result.producer ∧
    result.producer.output? name = some child ∧
    IO.Process.output (command nix target #["derivation", "show", "--", child]) none a =
      .ok read b ∧ read.exitCode = 0 ∧
    (∃ selected : DerivationEvidence.Request dir ⟨child, #[(terminal, none)]⟩ terminal,
      ∃ obs : ObservedDerivation target selected,
        DerivationEvidence.request dir ⟨child, #[(terminal, none)]⟩ terminal = .ok selected ∧
        interpretDerivation target selected read.stdout = .ok obs ∧
        obs.document = result.report.document) ∧
    checkAdditionalOutputs dir child terminal additional result.report.document = .ok () ∧
    IO.Process.output (command nix target #["build", "--no-link", "--json", "--",
      s!"{job.drvPath}^{name}^{outputs}"]) none b = .ok build t ∧ build.exitCode = 0 ∧
    result.report.report = build.stdout ∧ result.report.outputName = name ∧
    observeGeneratedChain result.producer [result.report] = .ok result.chain ∧
    result.chain.terminal.output? terminal = some result.path ∧
    result.requested = terminal :: additional ∧
    ∀ n ∈ additional, (result.chain.terminal.output? n).isSome

section
set_option experimental.vcgen true

/-- A successful generated call identifies the actual three operations and
the one report supplying all selected terminal paths. -/
public theorem generated
    (ok : realizeGenerated nix origin target dir job name terminal additional s = .ok result t) :
    Generated nix origin target dir job name terminal s t result additional := by
  apply Triple.of_ok ok
  unfold realizeGenerated
  vcgen
  subst_vars
  rename_i a hReal _ hFound hReq queried hObs hUnit hMore nested hBuild hZero hTraced hAll _ hRes
  cases hUnit
  obtain ⟨read, query, zero, checkedDoc⟩ := checked hObs
  have same := Bundle.generatedDerivation_output (observeGeneratedBuild_sound (oneStep hTraced)).1
  have eq : _ = chain.terminal.derivationPath := Option.some.inj (hFound.symm.trans same)
  cases eq
  exact ⟨a, queried, read, _, realized hReal, hFound, query, zero,
    ⟨selected, observed, hReq, checkedDoc, rfl⟩, hMore, hBuild, eq_of_beq hZero, rfl, rfl,
    hTraced, by assumption, rfl, hRes⟩

end

/-- The single nested report itself identifies the producer, the name
used to reach the child and the generated path. Matching paths alone
cannot substitute for a different producer output. -/
public theorem Generated.nested (run : Generated nix origin target dir job name terminal s t result additional) :
    ∃ array row source, Lean.Json.parse result.report.report = .ok array ∧
      array.getArr? = .ok #[row] ∧ row.getObjVal? "drvPath" = .ok source ∧
      source.getObjValAs? String "drvPath" = .ok job.drvPath ∧
      source.getObjValAs? String "output" = .ok name ∧
      source.getObjValAs? String "outputPath" = .ok result.chain.terminal.derivationPath := by
  obtain ⟨_, _, _, _, producer, _, _, _, _, _, _, _, _, output, accepted, _⟩ := run
  have step := oneStep accepted
  unfold observeGeneratedBuild at step
  rw [(observeGeneratedBuild_sound step).1] at step
  obtain ⟨_, parsed, _⟩ := except_bind_ok step
  unfold checkGeneratedReport at parsed
  obtain ⟨row, single, parsed⟩ := except_bind_ok parsed
  obtain ⟨report, decoded, parsed⟩ := except_bind_ok parsed
  dsimp only at parsed; split at parsed
  case isFalse => cases parsed
  rename_i check; simp only [Bool.and_eq_true, beq_iff_eq] at check
  dsimp only [Lean.fromJson?] at decoded
  unfold instFromJsonGeneratedReport.fromJson at decoded
  obtain ⟨inner, hGetDrv, decoded⟩ := mapBind_ok decoded
  simp only [Pure.pure, Except.pure, Except.ok.injEq] at decoded
  cases decoded
  cases hSource : row.getObjVal? "drvPath" with
  | error =>
    simp only [Lean.Json.getObjValAs?, Lean.Json.getObjValD, Option.getD, Except.toOption,
      hSource, Lean.fromJson?, instFromJsonGeneratedDrvPath.fromJson] at hGetDrv
    simp [Lean.Json.getObjVal?, Lean.Json.getStr?, Bind.bind, Except.bind,
      Except.mapError, throw] at hGetDrv
  | ok source =>
    have hDrv' : instFromJsonGeneratedDrvPath.fromJson source = .ok inner := by
      simpa [Lean.Json.getObjValAs?, Lean.Json.getObjValD, Option.getD, Except.toOption,
        hSource, Lean.fromJson?] using hGetDrv
    unfold instFromJsonGeneratedDrvPath.fromJson at hDrv'
    obtain ⟨rPath, hPath, hDrv'⟩ := mapBind_ok hDrv'
    obtain ⟨rOut, hOut, hDrv'⟩ := mapBind_ok hDrv'
    cases hOutPath : source.getObjValAs? String "outputPath"
    · simp [hOutPath, Except.map, Except.mapError, Functor.map] at hDrv'
    · simp only [hOutPath, Except.mapError] at hDrv'
      cases hDrv'; cases parsed; dsimp only at check
      unfold readSingleReport at single
      obtain ⟨array, json, single⟩ := except_bind_ok single
      obtain ⟨rows, arr, single⟩ := except_bind_ok single
      rcases rows with ⟨_ | ⟨_, _ | _⟩⟩ <;> cases single
      exact ⟨array, _, source, json, arr, hSource,
        by simpa [check.1.1, producer.selection.1] using hPath,
        by simpa [check.1.2, output] using hOut,
        by simpa [check.2] using hOutPath⟩

/-- The target query and the producer's selected output identify the
terminal derivation in the joint table. The requested output lookup there
returns the path supplied by the nested command. -/
public theorem Generated.lookup (run : Generated nix origin target dir job name terminal s t result additional) :
    result.producer.generatedDerivation? name result.report.document =
      some result.chain.terminal.derivationPath ∧
    result.chain.terminal.client = target ∧ result.chain.terminal.storeDir = dir ∧
    result.chain.observed.interpretation.resolveOutput result.chain.observed.asDerivation
      job.drvPath [name] terminal = some result.path := by
  obtain ⟨_, _, _, _, producer, _, _, _, _, _, _, _, _, output, accepted, path, _⟩ := run
  obtain ⟨identified, client, directory⟩ := observeGeneratedBuild_sound (oneStep accepted)
  obtain ⟨root, scope, store, _⟩ := producer.selection
  rw [output] at identified
  refine ⟨identified, client.trans scope, directory.trans store, ?_⟩
  simpa only [root, List.map_cons, List.map_nil, output] using
    observeGeneratedChain_output accepted path

open Hydra.Realization Hydra.Realization.Acceptance

/-- The complete demand has one answer read from the nested report.
Under the resulting interpretation the joint answer is admissible exactly
when the evidence clears the input, root and policy checks. -/
public theorem Generated.joint_accepted_iff {I P : Type*}
    (run : Generated nix origin target dir job name terminal s t result additional)
    (policy : Policy (Evidence I String String String P)) (input : I)
    (e : Evidence I String String String P)
    (same : e.interpretation = result.chain.observed.interpretation) :
    let names : Set String := {n | n ∈ terminal :: additional}
    ∃ answer : names → String,
      (∀ n : names, result.chain.terminal.output? n = some (answer n)) ∧
      (answer ∈ admissibleResults (allowed policy input job.drvPath)
        result.chain.observed.asDerivation job.drvPath [name] names {e} ↔
        Accepts policy input job.drvPath e) := by
  obtain ⟨_, _, _, _, producer, _, _, _, _, _, _, _, _, output, accepted, path, _, complete⟩ := run
  let names : Set String := {n | n ∈ terminal :: additional}
  have present (n : names) : (result.chain.terminal.output? n).isSome := by
    rcases List.mem_cons.mp n.property with h | h
    · simp [h, path]
    · exact complete n h
  let answer (n : names) := (result.chain.terminal.output? n).get (present n)
  have read (n : names) : result.chain.terminal.output? n = some (answer n) :=
    (Option.some_get (present n)).symm
  refine ⟨answer, read, ?_⟩
  simpa only [producer.selection.1, List.map_cons, List.map_nil, output] using
    observeGeneratedChain_accepted_iff policy input e accepted same answer read

/-- For this actual invocation the exact requested terminal path is
supplied. Acceptance of its evidence still tests the original input,
producer root, validity, trust and freshness. -/
public theorem Generated.accepted_iff {I P : Type*}
    (run : Generated nix origin target dir job name terminal s t result additional)
    (policy : Policy (Evidence I String String String P)) (input : I)
    (e : Evidence I String String String P)
    (same : e.interpretation = result.chain.observed.interpretation) :
    (fun _ => result.path) ∈ admissibleResults (allowed policy input job.drvPath)
      result.chain.observed.asDerivation job.drvPath [name] {terminal} {e} ↔
      Accepts policy input job.drvPath e := by
  obtain ⟨_, _, _, _, producer, _, _, _, _, _, _, _, _, output, accepted, path, _⟩ := run
  have supplied := observeGeneratedChain_accepted_iff policy input e accepted same
    (names := {terminal}) (fun _ => result.path) (by
      rintro ⟨n, hn⟩
      rw [Set.mem_singleton_iff] at hn
      exact hn.symm ▸ path)
  simpa only [producer.selection.1, List.map_cons, List.map_nil, output] using supplied

end Generated

end Hydra.Agent.NixInvocation
