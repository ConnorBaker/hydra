module

public import HydraStoreLaws.RealizationRefinement
public import HydraNix.Direct
import all HydraStoreLaws.RealizationRefinement
import all HydraNix.Direct
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! Which commands supplied a direct realization? Keep the selected
target, evaluation source, optional activity collector and IO worlds
through interpretation. Physical store identity remains external. -/

namespace Hydra.Agent.NixInvocation

open Hydra.Store Hydra.Evaluator
local notation "Token" => ST.Internal.Void IO.RealWorld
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
    {output : String} {trace : Trace} {s t : Token} {result : Realization.Bundle}
    {args : Array String} {capture : Option (System.FilePath × NixActivities.Observer)}

private theorem returned {text : String}
    (ok : runNix nix target args capture none none s = .ok text t) :
    ∃ reply, invoke (command nix target args) capture s = .ok reply t ∧
      reply.exitCode = 0 ∧ reply.stdout = text := by
  unfold runNix at ok
  cases capture <;> dsimp only at ok
  all_goals
    obtain ⟨reply, _, got, ok⟩ := Hydra.EST.bind_ok.mp ok
    split at ok
    · rename_i zero
      cases ok
      exact ⟨reply, got, eq_of_beq zero, rfl⟩
    · obtain ⟨_, _, failed, _⟩ := Hydra.EST.bind_ok.mp ok
      cases failed

/-- The client either failed to supply an output at all or returned a
nonzero status. Valid-looking stdout does not override the latter. -/
@[expose] public def Failed (cmd : IO.Process.SpawnArgs) (operation : String)
    (capture : Option (System.FilePath × NixActivities.Observer))
    (s t : Token) (err : IO.Error) : Prop :=
  invoke cmd capture s = .error err t ∨
    ∃ reply, invoke cmd capture s = .ok reply t ∧ reply.exitCode ≠ 0 ∧
      let details := if reply.stderr.isEmpty then "" else "\n" ++ reply.stderr
      err = IO.userError s!"Nix {operation} exited with code {reply.exitCode}{details}"

private theorem failed {err : IO.Error}
    (bad : runNix nix target args capture none none s = .error err t) :
    Failed (command nix target args) (args[0]?.getD "command") capture s t err := by
  unfold runNix at bad
  cases capture <;> dsimp only at bad
  all_goals
    rcases Hydra.EST.bind_error.mp bad with fault | ⟨reply, _, got, rest⟩
    · exact .inl fault
    split at rest
    · cases rest
    · rename_i nonzero
      rcases Hydra.EST.bind_error.mp rest with fault | ⟨_, _, threw, _⟩
      · cases fault
        exact .inr ⟨reply, got, by simpa using nonzero, rfl⟩
      · cases threw

/-- For different selectors, stage the derivation before querying the
target. Equal selectors skip copying even with different query tools. -/
@[expose] public def Staged (nix : System.FilePath) (origin target : Nix.Client)
    (job : Iets.Job) (s t : Token) : Prop :=
  if origin.store == target.store then s = t
  else origin.copyDerivationTo nix target job.drvPath s = .ok () t

private theorem decoded {α : Type} {a : α} {raw : Except String α}
    (ok : IO.ofExcept raw s = .ok a t) : raw = .ok a ∧ s = t := by
  cases raw <;> cases ok
  exact ⟨rfl, rfl⟩

private theorem requested {selected : DerivationEvidence.Request dir job output}
    (ok : select dir job output s = .ok selected t) :
    DerivationEvidence.request dir job output = .ok selected ∧ s = t := by
  unfold select at ok
  cases req : DerivationEvidence.request dir job output <;> rw [req] at ok <;> cases ok
  exact ⟨rfl, rfl⟩

private theorem checked {selected : DerivationEvidence.Request dir job output}
    {obs : ObservedDerivation target selected}
    (ok : observeDerivation nix target selected s = .ok obs t) :
    ∃ read, IO.Process.output (command nix target #["derivation", "show", "--", job.drvPath])
      none s = .ok read t ∧ read.exitCode = 0 ∧
      interpretDerivation target selected read.stdout = .ok obs := by
  unfold observeDerivation at ok
  obtain ⟨reply, _, got, done⟩ := Hydra.EST.bind_ok.mp ok
  unfold fetch at got
  obtain ⟨text, _, call, parse⟩ := Hydra.EST.bind_ok.mp got
  obtain ⟨accepted, rfl⟩ := decoded done
  obtain ⟨parsed, rfl⟩ := decoded parse
  obtain ⟨read, observed, zero, rfl⟩ := returned call
  exact ⟨read, observed, zero, by simpa [interpretDerivation, parsed, Bind.bind, Except.bind] using accepted⟩

/-- Successful selection and staging precede this checked target read.
The build begins at the world where the query finished. -/
public def Prepared (nix : System.FilePath) (origin target : Nix.Client)
    (dir : System.FilePath) (job : Iets.Job) (output : String) (s t : Token)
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
    (s t : Token) (result : Realization.Bundle) : Prop :=
  ∃ read build u, Prepared nix origin target dir job output s u read ∧
    invoke (command nix target (arguments origin target job output trace))
      (trace.map (dir, ·)) u = .ok build t ∧ build.exitCode = 0 ∧
    interpretRealization target dir job output read.stdout build.stdout = .ok result

private theorem built {selected : DerivationEvidence.Request dir job output} {a : Token}
    (request : DerivationEvidence.request dir job output = .ok selected)
    (staged : Staged nix origin target job s a)
    (ok : buildSelected nix origin target selected trace none none a = .ok result t) :
    Built nix origin target dir job output trace s t result := by
  unfold buildSelected at ok
  obtain ⟨obs, u, got, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨text, _, ran, done⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨accepted, rfl⟩ := decoded done
  obtain ⟨read, query, valid, parsed⟩ := checked got
  obtain ⟨build, process, zero, rfl⟩ := returned ran
  refine ⟨read, build, u, ⟨selected, obs, a, request, staged, query, valid, parsed⟩, process, zero, ?_⟩
  simpa only [interpretRealization, request, parsed, Bind.bind, Except.bind] using accepted

/-- The exact origin, target and demand are preserved through the IO
calls, including the target read after a cross-store copy. -/
public theorem realized
    (ok : realizeFrom nix origin target dir job output trace s = .ok result t) :
    Built nix origin target dir job output trace s t result := by
  unfold realizeFrom at ok
  obtain ⟨selected, _, chose, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨request, rfl⟩ := requested chose
  split at ok
  · rename_i same
    exact built request (by simp [Staged, same]) ok
  · rename_i different
    obtain ⟨⟨⟩, _, copied, ran⟩ := Hydra.EST.bind_ok.mp ok
    exact built request (by simpa [Staged, different] using copied) ran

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
    (selected : DerivationEvidence.Request dir job output) (s t : Token) (err : IO.Error) : Prop :=
  let cmd := command nix target #["derivation", "show", "--", job.drvPath]
  Failed cmd "derivation" none s t err ∨
    ∃ reply why, IO.Process.output cmd none s = .ok reply t ∧ reply.exitCode = 0 ∧
      interpretDerivation target selected reply.stdout = .error why ∧
      err = IO.userError (toString why)

private theorem queryFailed {selected : DerivationEvidence.Request dir job output} {err : IO.Error}
    (bad : observeDerivation nix target selected s = .error err t) :
    QueryFailed nix target selected s t err := by
  unfold observeDerivation fetch at bad
  rcases Hydra.EST.bind_error.mp bad with fault | ⟨reply, _, got, done⟩
  · rcases Hydra.EST.bind_error.mp fault with failedRun | ⟨_, _, call, parse⟩
    · exact .inl (failed failedRun)
    obtain ⟨read, query, zero, rfl⟩ := returned call
    cases check : parseReply read.stdout <;> rw [check] at parse <;> cases parse
    exact .inr ⟨read, _, query, zero,
      by simp only [interpretDerivation, check, Bind.bind, Except.bind], rfl⟩
  · obtain ⟨_, _, call, parse⟩ := Hydra.EST.bind_ok.mp got
    obtain ⟨parsed, rfl⟩ := decoded parse
    obtain ⟨read, query, zero, rfl⟩ := returned call
    cases check : reply.check target selected <;> rw [check] at done <;> cases done
    exact .inr ⟨read, _, query, zero,
      by simpa only [interpretDerivation, parsed, Bind.bind, Except.bind] using check, rfl⟩

/-- A worker error can precede the build, come from the command, or
follow a zero status whose output failed the selection checks. -/
@[expose] public def Rejected (nix : System.FilePath) (origin target : Nix.Client)
    (dir : System.FilePath) (job : Iets.Job) (output : String) (trace : Trace)
    (s t : Token) (err : IO.Error) : Prop :=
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

private theorem rejectedBuild {selected : DerivationEvidence.Request dir job output} {a : Token}
    (request : DerivationEvidence.request dir job output = .ok selected)
    (staged : Staged nix origin target job s a)
    (bad : buildSelected nix origin target selected trace none none a = .error err t) :
    Rejected nix origin target dir job output trace s t err := by
  refine .inr ⟨selected, request, .inr ?_⟩
  unfold buildSelected at bad
  rcases Hydra.EST.bind_error.mp bad with fault | ⟨obs, u, got, rest⟩
  · exact .inl ⟨a, staged, queryFailed fault⟩
  obtain ⟨read, query, valid, parsed⟩ := checked got
  refine .inr ⟨read, u, ⟨selected, obs, a, request, staged, query, valid, parsed⟩, ?_⟩
  rcases Hydra.EST.bind_error.mp rest with fault | ⟨text, _, ran, done⟩
  · exact .inl (failed fault)
  obtain ⟨reply, process, zero, rfl⟩ := returned ran
  cases rejected : interpretSelected target dir obs.document job output selected.reportedPath reply.stdout
    <;> rw [rejected] at done <;> cases done
  exact .inr ⟨reply, _, process, zero,
    by simpa only [interpretRealization, request, parsed, Bind.bind, Except.bind] using rejected, rfl⟩

/-- Classify the actual failure boundary without inferring that the
worker left either store unchanged. -/
public theorem rejected
    (bad : realizeFrom nix origin target dir job output trace s = .error err t) :
    Rejected nix origin target dir job output trace s t err := by
  unfold realizeFrom at bad
  rcases Hydra.EST.bind_error.mp bad with fault | ⟨selected, _, chose, rest⟩
  · unfold select at fault
    cases req : DerivationEvidence.request dir job output <;> rw [req] at fault <;> cases fault
    exact .inl ⟨_, req, rfl, rfl⟩
  obtain ⟨request, rfl⟩ := requested chose
  split at rest
  · rename_i same
    exact rejectedBuild request (by simp [Staged, same]) rest
  · rename_i different
    rcases Hydra.EST.bind_error.mp rest with fault | ⟨⟨⟩, _, copied, ran⟩
    · exact .inr ⟨selected, request, .inl ⟨by simpa using different, fault⟩⟩
    exact rejectedBuild request (by simpa [Staged, different] using copied) ran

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
  cases request : DerivationEvidence.request dir job output with
  | error => simp [interpretRealization, request, Bind.bind, Except.bind] at checked
  | ok req =>
    cases parsed : interpretDerivation target req read.stdout with
    | error => simp [interpretRealization, request, parsed, Bind.bind, Except.bind] at checked
    | ok obs =>
      simp only [interpretRealization, request, parsed, Bind.bind, Except.bind] at checked
      obtain ⟨full, path, observed, chosen, _⟩ := interpretSelected_sound checked
      have doc : DerivationJson.parse read.stdout = .ok obs.document := by
        unfold interpretDerivation parseReply at parsed
        split at parsed
        · cases parsed
        · rename_i document decoded
          simp only [Bind.bind, Except.bind, Reply.check] at parsed
          split at parsed <;> cases parsed
          exact decoded
      exact ⟨read, build, u, obs.document, full, path, prepared, called, zero, doc, observed, chosen,
        (Realization.Bundle.selectOutput_report chosen).trans (Realization.observeBuild_outputs observed)⟩

/-- The ordinary table always accepts two successful direct selections
of distinct names from this job. It only sees their projections, even
when neither underlying report would support the combined answer. -/
public theorem Built.distinct {other : String} {observer : Trace} {a b : Token}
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

end Hydra.Agent.NixInvocation
