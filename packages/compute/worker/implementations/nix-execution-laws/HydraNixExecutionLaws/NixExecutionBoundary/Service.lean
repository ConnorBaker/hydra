module

public import HydraNixExecutionRecovery.Boundary
public import HydraNixExecutionLaws.NixExecutionBoundary.Retirement
import all HydraNixExecutionLaws.NixExecutionBoundary.Retirement
import all HydraManagedBuild.NixExecutionBoundary.Build
import all HydraNixExecutionRecovery.Boundary
import all HydraNixExecution.NixExecutionBoundary.Core
import all HydraWorkerFilesystem.ExecutionBoundary
public import HydraFoundationProof.WP

/-! Evidence from a local managed build. A successful invocation checks
the unit and report supplied by the configured manager. Containment,
manager honesty and lasting quiescence need separate deployment evidence. -/

namespace Hydra.Agent.NixExecutionBoundary

open Lean Hydra.Agent.ExecutionBoundary Hydra.WP Std.WP

/-- Invoke the configured service manager in wait mode for the whole group. -/
@[expose] public def buildService (manager helper : System.FilePath) (unit : String)
    (arguments : Array String) : IO.Process.SpawnArgs where
  cmd := manager.toString
  args := #["--quiet", "--wait", "--pipe", "--collect", "--property=Type=exec",
      s!"--unit={unit}"] ++
    #["--property=ExitType=cgroup", "--property=KillMode=control-group",
      "--property=ProtectControlGroups=yes", "--property=PrivateNetwork=yes",
      "--property=NoNewPrivileges=yes",
      "--property=InaccessiblePaths=-/nix/var/nix/daemon-socket -/run/dbus/system_bus_socket",
      "--property=UnsetEnvironment=PGPASSWORD NIX_CONFIG NIX_REMOTE NIX_STORE_DIR NIX_STATE_DIR NIX_USER_CONF_FILES NIX_CONF_DIR AWS_ACCESS_KEY_ID AWS_SECRET_ACCESS_KEY AWS_SESSION_TOKEN AWS_SHARED_CREDENTIALS_FILE AWS_CONFIG_FILE AWS_PROFILE AWS_DEFAULT_PROFILE AWS_CONTAINER_CREDENTIALS_FULL_URI AWS_CONTAINER_AUTHORIZATION_TOKEN_FILE AWS_WEB_IDENTITY_TOKEN_FILE AWS_ROLE_ARN"]
    ++ #["--", helper.toString] ++ arguments
  env := #[("PGPASSWORD", none)]

/-- The companion executable in packaged builds, the worker otherwise. -/
public def buildProgram (config : ExecutionConfig Ledger) : System.FilePath :=
  packagedBuildHelper.getD config.worker

/-- The selected helper mode, executable, service unit, installable and optional root. -/
@[expose] public def buildArguments (nix : System.FilePath) (unit installable : String)
    (mode : BuildMode) (outLink : Option System.FilePath) : Array String :=
  let helper := match mode, outLink with
    | .standard, none => "--run-managed-nix-build"
    | .floating, none => "--run-managed-nix-ca-build"
    | .standard, some _ => "--run-managed-nix-rooted-build"
    | .floating, some _ => "--run-managed-nix-rooted-ca-build"
  #[helper, nix.toString, unit, installable] ++
    (outLink.map (fun base => #[base.toString])).getD #[]

/-- The scoped provider starts the pinned helper in an empty environment.
The ordinary deployment retains its original transient build service. -/
@[expose] public def managedBuild (manager : ProcessManager) (program helper : System.FilePath)
    (unit : String) (args : Array String) : IO.Process.SpawnArgs :=
  match manager with
  | .systemd => buildService program helper unit args
  | .scoped => {cmd := program.toString, args := #["join", helper.toString] ++ args, inheritEnv := false}

/-- The manager command, the four-way helper dispatch and its typed reply.
The Nix exit status can be nonzero even when the manager succeeds. -/
@[expose] public def ManagerReply (config : ExecutionConfig Ledger) (unit installable : String)
    (mode : BuildMode) (link : Option System.FilePath) (observed : CommandExit)
    (s t : World) (manager : ProcessManager := .systemd) : Prop :=
  let args := buildArguments config.nix unit installable mode link
  ∃ output,
    buildHelper? args.toList = some (buildCommand config.nix unit installable mode link) ∧
    IO.Process.output (managedBuild manager config.systemdRun (buildProgram config) unit args) none s =
      .ok output t ∧ output.exitCode = 0 ∧
    (Json.parse output.stdout >>= fromJson?) = .ok observed ∧
    observed.unit = unit ∧ observed.exitCode < UInt32.size

/-- The local Nix child requested by the helper, including all routing and
isolation options. Its environment comes from the helper process. -/
@[expose] public def localBuild (nix : System.FilePath) (installable : String)
    (mode : BuildMode) (link : Option System.FilePath) : IO.Process.SpawnArgs where
  cmd := nix.toString
  args := #[
    "--store", "local",
    "--option", "experimental-features",
    if mode == .floating then "nix-command ca-derivations" else "nix-command",
    "--option", "plugin-files", "",
    "--option", "builders", "",
    "--option", "substitute", "false",
    "--option", "substituters", "",
    "--option", "sandbox", "true",
    "--option", "sandbox-fallback", "false",
    "--option", "sandbox-paths", "",
    "--option", "extra-sandbox-paths", "",
    "--option", "allowed-impure-host-deps", "",
    "--option", "pre-build-hook", "",
    "--option", "post-build-hook", "",
    "--option", "diff-hook", "",
    "--option", "use-cgroups", "false",
    "--option", "build-users-group", "nixbld"
  ] ++ #["build"] ++
    (match link with | none => #["--no-link"] | some path => #["--out-link", path.toString]) ++
    #["--json", "--", installable]

/-- A returned helper report gives the child status and stdout, even on
failure. Neither observation counts descendants or fences delayed starts. -/
public theorem buildCommand_child {nix : System.FilePath} {unit installable : String}
    {mode : BuildMode} {link : Option System.FilePath} {observed : CommandExit} {s t : World}
    (run : buildCommand nix unit installable mode link s = .ok observed t) :
    nix.isAbsolute ∧ (∀ path ∈ link, path.isAbsolute) ∧ ∃ child,
      IO.Process.output (localBuild nix installable mode link) none s = .ok child t ∧
      observed = ⟨unit, child.exitCode.toNat, child.stdout⟩ := by
  unfold buildCommand at run
  split at run
  case isFalse => rw [EIO.bind_throw_eq] at run; cases run
  rename_i absolute
  refine ⟨absolute, ?_⟩
  cases link with
  | none =>
    obtain ⟨_, _, prepared, rest⟩ := EIO.bind_ok run
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok prepared
    obtain ⟨child, _, call, done⟩ := EIO.bind_ok rest
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok done
    exact ⟨by simp, child, (by simpa [localBuild, buildOptions] using call), rfl⟩
  | some path =>
    dsimp only at run
    split at run
    case isFalse => rw [EIO.bind_throw_eq] at run; cases run
    rename_i rooted
    obtain ⟨_, _, prepared, rest⟩ := EIO.bind_ok run
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok prepared
    obtain ⟨child, _, call, done⟩ := EIO.bind_ok rest
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok done
    exact ⟨by simpa using rooted, child, (by simpa [localBuild, buildOptions] using call), rfl⟩

/-- The deployment links a manager interval to the actual selected helper
invocation that supplied its decoded result. Keep that link through the
child call. Changing only the service name leaves the child command unchanged. -/
public theorem ManagerReply.child {config : ExecutionConfig Ledger} {unit installable : String}
    {mode : BuildMode} {link : Option System.FilePath} {observed : CommandExit} {s t : World}
    (manager : ManagerReply config unit installable mode link observed s t)
    (linked : IO.Process.SpawnArgs → CommandExit → World → World → World → World → Prop)
    (supplies : let args := buildArguments config.nix unit installable mode link
      ∀ output, IO.Process.output (buildService config.systemdRun (buildProgram config) unit args)
        none s = .ok output t → output.exitCode = 0 →
        (Json.parse output.stdout >>= fromJson?) = .ok observed →
        ∃ a b action, linked (buildService config.systemdRun (buildProgram config) unit args)
          observed s t a b ∧ buildHelper? args.toList = some action ∧ action a = .ok observed b) :
    let args := buildArguments config.nix unit installable mode link
    ∃ a b child, linked (buildService config.systemdRun (buildProgram config) unit args)
      observed s t a b ∧
      IO.Process.output (localBuild config.nix installable mode link) none a = .ok child b ∧
      observed = ⟨unit, child.exitCode.toNat, child.stdout⟩ := by
  obtain ⟨output, selected, run, zero, decoded, _⟩ := manager
  obtain ⟨a, b, action, paired, chosen, returned⟩ := supplies output run zero decoded
  rw [selected] at chosen
  cases chosen
  obtain ⟨child, call, result⟩ := (buildCommand_child returned).2.2
  exact ⟨a, b, child, paired, call, result⟩

public theorem manager_reply {manager : ProcessManager} {config : ExecutionConfig Ledger} {identity : Recovery.ExecutionIdentity} {installable : String} {mode : BuildMode}
    {link : Option System.FilePath} {observed : CommandExit} {s t : World}
    (ok : config.joinBuild identity installable mode link manager s = .ok observed t) :
    ManagerReply config (buildUnitName identity) installable mode link
      observed s t manager := by
  unfold ExecutionConfig.joinBuild at ok
  obtain ⟨text, u, run, rest⟩ := EIO.bind_ok ok
  unfold ExecutionConfig.runService at run
  obtain ⟨output, v, command, success⟩ := EIO.bind_ok run
  dsimp only at success
  split at success
  · rename_i zero
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok success
    obtain ⟨reply, w, parsed, valid⟩ := EIO.bind_ok rest
    split at valid
    · rename_i checked
      obtain ⟨rfl, rfl⟩ := EIO.pure_ok valid
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at checked
      obtain ⟨hdec, rfl⟩ := IO.ofExcept_ok parsed
      refine ⟨output, ?_, by cases manager <;> exact command, eq_of_beq zero, hdec, checked⟩
      cases mode <;> cases link <;> simp [buildArguments, buildHelper?]
    · obtain ⟨_, _, thrown, _⟩ := EIO.bind_ok valid
      exact False.elim (EIO.throw_ok_absurd thrown)
  · rw [EIO.bind_throw_eq] at success; cases success

private def handed [FromJson Ledger] (json : Json) (handoff : Handoff Ledger) : Prop :=
  (fromJson? json = .ok handoff) ∨ ∃ rooted : ProtectedHandoff Ledger,
    fromJson? json = .ok rooted ∧ rooted.handoff = handoff

/-- Bind the service request to the configuration and complete dispatch
decoded at entry, including the protected output variant. -/
public def ServiceInput (request : String) (config : Configuration) (scope : String)
    (binding : Binding) : Prop :=
  ∃ json handoff, Json.parse request = .ok json ∧ handed json handoff ∧
    handoff.configuration = config ∧ handoff.scope = scope ∧
    binding = ⟨handoff.handle.key, handoff.handle.dispatch⟩

/-- The filesystem operation at the end of a successful detached execution.
The transcript in this version-two record carries the very report returned
to the caller. Preservation and replay require a protected directory. -/
public def JoinedWrite (dir : Boundary) (binding : Binding) (report : String)
    (rooted : Bool) (t : World) : Prop :=
  ∃ path a b c work derivation,
    dir.decisionFile binding a = .ok path b ∧
    let transcript : Transcript := ⟨work, derivation, report⟩
    let record : JoinedRecord := ⟨2, dir.name, binding.admission, some (transcript.encode rooted)⟩
    writeRecord (path.withExtension "quiescence") (toJson record).compress c = .ok () t

/-- The local entry point cannot attest a remote claim. -/
public def noReader : RemoteReader := fun _ _ _ _ _ _ _ =>
  throw (IO.userError "missing managed launch authority client")

/-- An observation by the configured detached executor. A retained claim
can already carry quiescence. It need not confer permission to start. -/
public def ClaimRead (ledger : LaunchLedger) (binding : Binding)
    (origin : Option (String × String)) (claim : Recovery.ManagedPermission) (s t : World)
    (remote : RemoteReader := noReader) (rooted : Bool := false) : Prop :=
  ledger.observeWithReader ⟨binding.key, binding.dispatch⟩ origin remote rooted s =
    .ok (.observed (some claim)) t

/-- SQLite uses the existing pinned lookup even for a delayed handoff. -/
public theorem ClaimRead.sqlite {executable database binding origin claim s t remote rooted}
    (read : ClaimRead (.sqlite executable database) binding origin claim s t remote rooted) :
    ∃ u, (LaunchLedger.sqlite executable database).readClaim
      ⟨binding.key, binding.dispatch⟩ origin u = .ok (some claim) t := by
  change (LaunchLedger.sqlite executable database).observeClaim ⟨binding.key, binding.dispatch⟩ origin s =
    .ok (.observed (some claim)) t at read
  unfold LaunchLedger.observeClaim at read
  obtain ⟨_, u, _, read⟩ := EIO.bind_ok read
  obtain ⟨_, _, got, done⟩ := EIO.bind_ok read
  obtain ⟨heq, rfl⟩ := EIO.pure_ok done
  cases heq
  exact ⟨u, got⟩

/-- A remote observation checks the exact history, claimant and protection
mode and calls the supplied reader with this dispatch and configured route. -/
public theorem ClaimRead.remote {history scope claimant host port timeoutMs binding origin claim s t remote rooted}
    (read : ClaimRead (.remoteNamed history scope claimant host port timeoutMs) binding origin claim
      s t remote rooted) :
    origin = some ("hydra_resource_reserved", history) ∧ binding.dispatch.claimant = claimant ∧
      rooted = true ∧ ∃ u, remote history scope claimant host port timeoutMs
        ⟨binding.key, binding.dispatch⟩ u = .ok (some claim) t := by
  unfold ClaimRead LaunchLedger.observeWithReader observeNamed at read
  dsimp only at read
  split at read
  case isFalse =>
    obtain ⟨_, _, impossible, _⟩ := EIO.bind_ok read
    exact False.elim (EIO.throw_ok_absurd impossible)
  rename_i pinned
  obtain ⟨_, _, got, done⟩ := EIO.bind_ok read
  obtain ⟨heq, rfl⟩ := EIO.pure_ok done
  cases heq
  simp only [Bool.and_eq_true, beq_iff_eq] at pinned
  exact ⟨pinned.1.1, pinned.1.2, pinned.2, _, got⟩

/-- Publish the exact binding at the resolved decision path and return
from the staging cleanup before beginning the selected action. -/
public def PublishedDecision (dir : Boundary) (grant : Binding) (path : System.FilePath)
    (k d : World) : Prop :=
  dir.decide path grant.admission.toUTF8 k = .ok true d

/-- The winning publication returns after staging cleanup. Its continuation
checks a derivation, reserves the output root when requested and hands that
same root and the observed mode to the manager at state `u`. -/
public def BuildEntry (config : ExecutionConfig Ledger) (mode : BuildMode)
    (link : Option System.FilePath) (u : World) (dir : Boundary) (binding : Binding)
    (path : System.FilePath) (k : World) : Prop :=
  ∃ (selected : ExecutionAuthority.NixSelection)
    (request : Evaluator.DerivationEvidence.Request selected.storeDir selected.job selected.output)
    (captured : ObservedDerivation selected.target request)
    (store : Option System.FilePath) (d r : World),
    PublishedDecision dir binding path k d ∧
    (liftM (Agent.observeDerivation config.nix selected.target request).toBaseIO : IO (Except IO.Error _)) d =
      .ok (.ok captured) r ∧
    mode = .ofDeclaration captured.observation.declaration ∧
    (store.mapM fun _ => OutputRoot.reserve config.directory (dir.identity binding)) r = .ok link u

/-- A completed admission published these exact bytes by exclusive link.
The link can precede the return of the decision's staging cleanup. -/
public theorem BuildEntry.linked {config : ExecutionConfig Ledger} {mode link u dir grant path k}
    (entry : BuildEntry config mode link u dir grant path k) : Linked dir grant path k := by
  obtain ⟨_, _, _, _, _, _, won, _⟩ := entry
  exact linked_of_decide won

/-- In a rooted invocation the derivation observation is followed by the
actual reservation for this execution. Its return state is the manager's
input state in the ordered entry theorem. -/
public theorem BuildEntry.rooted {config : ExecutionConfig Ledger} {mode root u dir grant path k}
    (entry : BuildEntry config mode (some root) u dir grant path k) :
    ∃ (selected : ExecutionAuthority.NixSelection)
      (request : Evaluator.DerivationEvidence.Request selected.storeDir selected.job selected.output)
      (captured : ObservedDerivation selected.target request) (d r : World),
      PublishedDecision dir grant path k d ∧
      (liftM (Agent.observeDerivation config.nix selected.target request).toBaseIO : IO (Except IO.Error _)) d =
        .ok (.ok captured) r ∧
      mode = .ofDeclaration captured.observation.declaration ∧
      OutputRoot.reserve config.directory (dir.identity grant) r = .ok root u := by
  obtain ⟨selected, request, captured, store, d, r, won, observed, same, link⟩ := entry
  cases store with
  | none => cases (EIO.pure_ok link).1
  | some _ =>
    obtain ⟨_, _, reserved, done⟩ := EIO.bind_ok link
    obtain ⟨hdone, rfl⟩ := EIO.pure_ok done
    cases hdone
    exact ⟨selected, request, captured, d, r, won, observed, same, reserved⟩

/-- A physical interpretation of this decision link at a linearization
cut. The deployment identifies the target even if the two clients see
different paths. `occupied` describes the shared namespace just before
and just after the atomic operation. -/
public def LinkEffect {Slot : Type} (occupied : Nat → Slot → Prop)
    (resolve : System.FilePath → Slot) (cut : Nat) (dir : Boundary) (grant : Binding)
    (path : System.FilePath) (k : World) : Prop :=
  Linked dir grant path k →
    ¬occupied cut (resolve path) ∧ occupied (cut + 1) (resolve path)

/-- Two distinct admissions of the same dispatch must have used distinct
physical targets if their successful link operations were serialized and
the name stayed occupied through the other cut. This concerns the link
operations even when the two manager calls overlap. Copied directories
can share scope and ledger bytes while resolving to different slots. -/
public theorem BuildEntry.distinct_targets {Slot : Type}
    {left right : ExecutionConfig Ledger} {mode mode' link link' u u' dir dir' grant path path' k k'}
    (first : BuildEntry left mode link u dir grant path k)
    (second : BuildEntry right mode' link' u' dir' grant path' k')
    {occupied : Nat → Slot → Prop} {a b : System.FilePath → Slot} {i j : Nat}
    (separate : i ≠ j)
    (firstCut : LinkEffect occupied a i dir grant path k)
    (secondCut : LinkEffect occupied b j dir' grant path' k')
    (retained : ∀ x m n, min i j < m → m ≤ n → n ≤ max i j →
      occupied m x → occupied n x) :
    a path ≠ b path' := by
  obtain ⟨empty, filled⟩ := firstCut first.linked
  obtain ⟨empty', filled'⟩ := secondCut second.linked
  intro shared
  rw [← shared] at empty' filled'
  rcases Nat.lt_or_gt_of_ne separate with earlier | later
  · exact empty' (retained _ (i + 1) j (by omega) earlier (by omega) filled)
  · exact empty (retained _ (j + 1) i (by omega) later (by omega) filled')

/-- The same decoded handoff, ledger pin, claim observation and local
decision used for a completed execution. The terminal write targets the
join file for the very decision reached from the claim read. -/
private def ClaimedJoinUsing [FromJson Ledger] (request : String) (config : ExecutionConfig Ledger)
    (dir : Boundary) (binding : Binding) (report : String) (rooted : Bool) (b t : World)
    (ops : LedgerOperations Ledger)
    (entry : Boundary → Binding → System.FilePath → World → Prop := Linked) : Prop :=
  ∃ json handoff origin claim path c e g k w derivation,
    Json.parse request = .ok json ∧ handed json handoff ∧
    handoff.configuration = config ∧ handoff.scope = dir.name ∧
    handoff.origin = origin ∧ binding = ⟨handoff.handle.key, handoff.handle.dispatch⟩ ∧
    dir.requireLedger origin b = .ok () c ∧
    ops.observe config.launches ⟨binding.key, binding.dispatch⟩ origin rooted e = .ok (.observed (some claim)) g ∧
    claim.identity = dir.identity binding ∧
    DecisionTarget dir binding g path k ∧ entry dir binding path k ∧
    let transcript : Transcript := ⟨handoff.work, derivation, report⟩
    let record : JoinedRecord := ⟨2, dir.name, binding.admission, some (transcript.encode rooted)⟩
    writeRecord (path.withExtension "quiescence") (toJson record).compress w = .ok () t

private structure ClaimedJoinWitness [FromJson Ledger] (request : String)
    (config : ExecutionConfig Ledger) (dir : Boundary) (binding : Binding)
    (report : String) (rooted : Bool) (b t : World) (ops : LedgerOperations Ledger)
    (entry : Boundary → Binding → System.FilePath → World → Prop) where
  json : Json
  handoff : Handoff Ledger
  origin : Option (String × String)
  claim : Recovery.ManagedPermission
  path : System.FilePath
  c : World
  e : World
  g : World
  k : World
  w : World
  derivation : String
  parsed : Json.parse request = .ok json
  handedJson : handed json handoff
  configEq : handoff.configuration = config
  scopeEq : handoff.scope = dir.name
  originEq : handoff.origin = origin
  bindingEq : binding = ⟨handoff.handle.key, handoff.handle.dispatch⟩
  pinned : dir.requireLedger origin b = .ok () c
  observed : ops.observe config.launches ⟨binding.key, binding.dispatch⟩ origin rooted e =
    .ok (.observed (some claim)) g
  claimId : claim.identity = dir.identity binding
  target : DecisionTarget dir binding g path k
  admitted : entry dir binding path k
  written :
    let transcript : Transcript := ⟨handoff.work, derivation, report⟩
    let record : JoinedRecord := ⟨2, dir.name, binding.admission, some (transcript.encode rooted)⟩
    writeRecord (path.withExtension "quiescence") (toJson record).compress w = .ok () t

private theorem claimedJoinWitness [FromJson Ledger] {request : String}
    {config : ExecutionConfig Ledger} {dir : Boundary} {binding : Binding}
    {report : String} {rooted : Bool} {b t : World} {ops : LedgerOperations Ledger}
    {entry : Boundary → Binding → System.FilePath → World → Prop}
    (joined : ClaimedJoinUsing request config dir binding report rooted b t ops entry) :
    Nonempty (ClaimedJoinWitness request config dir binding report rooted b t ops entry) := by
  obtain ⟨json, handoff, origin, claim, path, c, e, g, k, w, derivation,
    parsed, handedJson, configEq, scopeEq, originEq, bindingEq,
    pinned, observed, claimId, target, admitted, written⟩ := joined
  exact ⟨⟨json, handoff, origin, claim, path, c, e, g, k, w, derivation,
    parsed, handedJson, configEq, scopeEq, originEq, bindingEq,
    pinned, observed, claimId, target, admitted, written⟩⟩

/-- Specialize the managed join to the configured recovery provider. -/
public def ClaimedJoin (request : String) (config : Configuration) (dir : Boundary)
    (binding : Binding) (report : String) (rooted : Bool) (b t : World)
    (remote : RemoteReader := noReader) : Prop :=
  ClaimedJoinUsing request config dir binding report rooted b t (ledgerOperations remote)

/-- Extract the observation and the exclusive publication at its continuation.
A prior retirement for this dispatch cannot fence this successful entry.
The caller must justify the order and continuity of the decision history. -/
public theorem ClaimedJoin.entry {request config dir binding report rooted b t remote}
    (joined : ClaimedJoin request config dir binding report rooted b t remote) :
    ∃ origin claim path c e g k, dir.requireLedger origin b = .ok () c ∧
      ClaimRead config.launches binding origin claim e g remote rooted ∧ claim.identity = dir.identity binding ∧
      DecisionTarget dir binding g path k ∧ Linked dir binding path k ∧
      ∀ earlier q occupied i j, Observed earlier ⟨binding.key, binding.dispatch⟩ q →
        ¬ DecisionFence earlier ⟨binding.key, binding.dispatch⟩ q dir binding g occupied i j := by
  obtain ⟨jw⟩ := claimedJoinWitness joined
  refine ⟨jw.origin, jw.claim, jw.path, jw.c, jw.e, jw.g, jw.k,
    jw.pinned, jw.observed, jw.claimId, jw.target, jw.admitted, ?_⟩
  rintro earlier q occupied i j ⟨_, previous, seen⟩ fence
  exact fence.exclusive jw.path jw.k jw.target jw.admitted
    (fence.retained previous jw.path jw.k seen jw.target fence.ordered (fence.read previous seen))

private structure CompletedAdmissionWitness [FromJson Ledger] (request report : String)
    (s t : World) (ops : LedgerOperations Ledger) (manager : ProcessManager) where
  config : ExecutionConfig Ledger
  scope : String
  binding : Binding
  installable : String
  mode : BuildMode
  link : Option System.FilePath
  observed : CommandExit
  u : World
  v : World
  a : World
  b : World
  dir : Boundary
  reopened : Boundary.reopen config.directory a = .ok dir b
  sameScope : dir.name = scope
  trace : ClaimedJoinUsing request config dir binding report link.isSome b t ops
    (BuildEntry config mode link u)
  reply : ManagerReply config (buildUnitName ⟨scope, binding.occurrence⟩)
    installable mode link observed u v manager
  zero : observed.exitCode = 0
  reportEq : observed.report = report

set_option maxHeartbeats 1200000 in
/-- A completed invocation checked the ledger and observed the matching
claim before its exclusive admission. The resulting manager report and
terminal write belong to that same decoded handoff. -/
private theorem completed_admission_using [FromJson Ledger] [ToJson Ledger]
    {request report : String} {s t : World} {ops : LedgerOperations Ledger}
    {manager : ProcessManager} (ok : executeWith request ops manager s = .ok (.completed report) t) :
    Nonempty (CompletedAdmissionWitness request report s t ops manager) := by
  unfold executeWith at ok
  obtain ⟨json, _, parsed, ok⟩ := EIO.bind_ok ok
  split at ok
  case' isTrue =>
    obtain ⟨h, _, read, ok⟩ := EIO.bind_ok ok
    split at ok
    case isFalse => rw [EIO.bind_throw_eq] at ok; cases ok
    obtain ⟨value, _, forwarded, ok⟩ := EIO.bind_ok ok
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok forwarded
    let protectedInput := some h.nixStore
    let selected := h.handoff
    have raw : handed json h.handoff := .inr ⟨h, (IO.ofExcept_ok read).1, rfl⟩
  case' isFalse =>
    obtain ⟨h, _, read, ok⟩ := EIO.bind_ok ok
    obtain ⟨value, _, forwarded, ok⟩ := EIO.bind_ok ok
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok forwarded
    let protectedInput : Option System.FilePath := none
    let selected := h
    have raw : handed json h := .inl (IO.ofExcept_ok read).1
  all_goals
    obtain ⟨_, _, _, ok⟩ := EIO.bind_ok ok
    obtain ⟨boundary, _, reopened, ok⟩ := EIO.bind_ok ok
    split at ok
    case isFalse => rw [EIO.bind_throw_eq] at ok; cases ok
    rename_i sameScope
    obtain ⟨⟨⟩, _, pinned, ok⟩ := EIO.bind_ok ok
    dsimp +zetaDelta only at ok
    split at ok
    case isFalse => rw [EIO.bind_throw_eq] at ok; cases ok
    obtain ⟨work, _, _, ok⟩ := EIO.bind_ok ok
    split at ok
    case isFalse => rw [EIO.bind_throw_eq] at ok; cases ok
    obtain ⟨installable, _, _, ok⟩ := EIO.bind_ok ok
    obtain ⟨derivation, _, _, ok⟩ := EIO.bind_ok ok
    obtain ⟨claim, _, observedClaim, ok⟩ := EIO.bind_ok ok
    split at ok
    case h_2 => cases (EIO.pure_ok ok).1
    split at ok
    case h_2 => exact False.elim (EIO.throw_ok_absurd ok)
    split at ok
    case isFalse => rw [EIO.bind_throw_eq] at ok; cases ok
    rename_i matched
    obtain ⟨result, _, action, ok⟩ := EIO.bind_ok ok
    cases result with
    | none =>
      dsimp only at ok
      exact False.elim (EIO.throw_ok_absurd ok)
    | some result =>
      obtain ⟨text, _, returned, ok⟩ := EIO.bind_ok ok
      obtain ⟨htext, rfl⟩ := EIO.pure_ok ok
      cases htext
      obtain ⟨rfl, rfl⟩ := IO.ofExcept_ok returned
      unfold Boundary.runRetaining at action
      obtain ⟨decision, _, decisionRead, action⟩ := EIO.bind_ok action
      obtain ⟨_, _, admitted, action⟩ := EIO.bind_ok action
      split at action
      case isFalse => cases (EIO.pure_ok action).1
      rename_i won
      rw [won] at admitted
      obtain ⟨⟨output, kept⟩, _, action, endRun⟩ := EIO.bind_ok action
      obtain ⟨_, _, _, endRun⟩ := EIO.bind_ok endRun
      obtain ⟨⟨⟩, _, written, endRun⟩ := EIO.bind_ok endRun
      obtain ⟨hsum, rfl⟩ := EIO.pure_ok endRun
      cases hsum
      obtain ⟨capture, _, capturedAt, action⟩ := EIO.bind_ok action
      cases capture with
      | error =>
        dsimp only at action
        cases (EIO.pure_ok action).1
      | ok captured =>
        obtain ⟨link, _, linkRead, action⟩ := EIO.bind_ok action
        have linkMode : link.isSome = protectedInput.isSome := by
          first
          | obtain ⟨_, _, _, endLink⟩ := EIO.bind_ok linkRead
            obtain ⟨rfl, rfl⟩ := EIO.pure_ok endLink
            rfl
          | obtain ⟨rfl, rfl⟩ := EIO.pure_ok linkRead
            rfl
        obtain ⟨observed, _, joined, action⟩ := EIO.bind_ok action
        split at action
        case isTrue => cases (EIO.pure_ok action).1
        rename_i zero
        have good : observed.exitCode = 0 := by simpa using zero
        have reportEq : observed.report = report ∧
            kept = some (Transcript.encode ⟨selected.work, captured.json, report⟩ link.isSome) := by
          generalize interpretRealization _ _ _ _ _ _ = answer at action
          cases answer with
          | error => cases (EIO.pure_ok action).1
          | ok bundle =>
            cases enabled : link.isSome with
            | false =>
              rw [enabled] at action
              obtain ⟨hact, rfl⟩ := EIO.pure_ok action
              cases hact
              exact ⟨rfl, rfl⟩
            | true =>
              rw [enabled] at action
              rcases bundle with ⟨_, _, _, _, outputs⟩
              rcases outputs with ⟨_ | ⟨⟨name, path⟩, _ | _⟩⟩ <;>
                obtain ⟨_, _, checked, done⟩ := EIO.bind_ok action
              · exact False.elim (EIO.throw_ok_absurd checked)
              · obtain ⟨hdone, rfl⟩ := EIO.pure_ok done
                cases hdone
                exact ⟨rfl, rfl⟩
              · exact False.elim (EIO.throw_ok_absurd checked)
        have reply := manager_reply joined
        obtain ⟨returned, keptEq⟩ := reportEq
        subst kept
        refine ⟨⟨_, _, ⟨selected.handle.key, selected.handle.dispatch⟩, _, _, _, _, _, _, _, _, boundary,
          reopened, eq_of_beq sameScope,
          ⟨_, _, _, _, decision, _, _, _, _, _, captured.json, (IO.ofExcept_ok parsed).1, raw,
            rfl, (eq_of_beq sameScope).symm, rfl, rfl, pinned, by rw [linkMode]; exact observedClaim, matched,
            decisionRead, ?_, by simpa [selected] using written⟩, reply, good, returned⟩⟩
        refine ⟨selected.work.selection (protectedInput.getD selected.configuration.nix), _, captured,
          protectedInput, _, _, admitted, capturedAt, rfl, ?_⟩
        rw [← matched]
        exact linkRead

/-- The configured detached provider is a specialization of the common
admission and join path. -/
public theorem completed_admission_with_reader {request report : String} {s t : World}
    {remote : RemoteReader} (ok : executeWithReader request remote s = .ok (.completed report) t) :
    ∃ config scope binding installable mode, ∃ link : Option System.FilePath,
    ∃ observed u v a b, ∃ dir : Boundary,
      Boundary.reopen config.directory a = .ok dir b ∧
      dir.name = scope ∧ ClaimedJoin request config dir binding report link.isSome b t remote ∧
      let unit := buildUnitName ⟨scope, binding.occurrence⟩
      ManagerReply config unit installable mode link observed u v ∧
        observed.exitCode = 0 ∧ observed.report = report := by
  obtain ⟨cw⟩ := completed_admission_using (ops := ledgerOperations remote) ok
  obtain ⟨jw⟩ := claimedJoinWitness cw.trace
  exact ⟨cw.config, cw.scope, cw.binding, cw.installable, cw.mode, cw.link,
    cw.observed, cw.u, cw.v, cw.a, cw.b, cw.dir, cw.reopened, cw.sameScope,
    ⟨jw.json, jw.handoff, jw.origin, jw.claim, jw.path, jw.c, jw.e, jw.g, jw.k, jw.w, jw.derivation,
      jw.parsed, jw.handedJson, jw.configEq, jw.scopeEq, jw.originEq, jw.bindingEq,
      jw.pinned, jw.observed, jw.claimId, jw.target, jw.admitted.linked, jw.written⟩,
    cw.reply, cw.zero, cw.reportEq⟩

/-- Without a remote reader the same admission check still applies. -/
public theorem completed_admission {request report : String} {s t : World}
    (ok : execute request s = .ok (.completed report) t) :
    ∃ config scope binding installable mode, ∃ link : Option System.FilePath,
    ∃ observed u v a b, ∃ dir : Boundary,
      Boundary.reopen config.directory a = .ok dir b ∧
      dir.name = scope ∧ ClaimedJoin request config dir binding report link.isSome b t ∧
      let unit := buildUnitName ⟨scope, binding.occurrence⟩
      ManagerReply config unit installable mode link observed u v ∧
        observed.exitCode = 0 ∧ observed.report = report := by
  unfold execute at ok
  exact completed_admission_with_reader (remote := noReader) ok

/-- A completed detached execution received this exact report from a
successful manager command for the unit derived from the request and
wrote a matching joined transcript under the reopened boundary. -/
public theorem completed_service {request report : String} {s t : World}
    (ok : execute request s = .ok (.completed report) t) :
    ∃ config scope binding installable mode, ∃ link : Option System.FilePath,
    ∃ observed u v a b, ∃ dir : Boundary,
      ServiceInput request config scope binding ∧
      Boundary.reopen config.directory a = .ok dir b ∧
      dir.name = scope ∧ JoinedWrite dir binding report link.isSome t ∧
      let unit := buildUnitName ⟨scope, binding.occurrence⟩
      ManagerReply config unit installable mode link observed u v ∧
        observed.exitCode = 0 ∧ observed.report = report := by
  obtain ⟨config, scope, binding, installable, mode, link, observed, u, v, a, b, dir,
    reopened, same, joined, reply⟩ := completed_admission ok
  obtain ⟨jw⟩ := claimedJoinWitness joined
  exact ⟨config, scope, binding, installable, mode, link, observed, u, v, a, b, dir,
    ⟨jw.json, jw.handoff, jw.parsed, jw.handedJson, jw.configEq, jw.scopeEq.trans same, jw.bindingEq⟩,
    reopened, same,
    ⟨jw.path, jw.g, jw.k, jw.w, jw.handoff.work, jw.derivation, jw.target, jw.written⟩, reply⟩

/-- Matching the reported unit alone cannot identify the full dispatch.
These bindings disagree on operation, claimant and descriptor
while naming the same occurrence in any one scope. -/
public theorem same_unit (scope : String) :
    let left : Binding := ⟨⟨1, 2⟩, ⟨3, 4, 5, "a"⟩⟩
    let right : Binding := ⟨⟨1, 2⟩, ⟨66, 55, 5, "b"⟩⟩
    left.dispatch.operation ≠ right.dispatch.operation ∧
    left.dispatch.claimant ≠ right.dispatch.claimant ∧
    left.dispatch.descriptor ≠ right.dispatch.descriptor ∧
    buildUnitName ⟨scope, left.occurrence⟩ = buildUnitName ⟨scope, right.occurrence⟩ :=
  ⟨by decide, by decide, by decide, rfl⟩

end Hydra.Agent.NixExecutionBoundary
