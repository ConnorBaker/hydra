module

public import HydraElasticityKubernetesLaws.WarmPool.Readiness
public import HydraElasticityLaws.WarmPool.Contraction
import all HydraElasticityKubernetes.WarmPool
import all HydraElasticityKubernetesLaws.WarmPool.Readiness
public import HydraFoundationProof.WP

namespace Hydra.Controller.WarmPool.Kubernetes

open Lean
open Hydra.Agent (WorkerInstance)
open Hydra.WP Std.WP

set_option experimental.vcgen true

/-- In a serialized hot turn the Deployment observation consumed by the
write still denotes the desired replica. The caller supplies the reference
history from provider creation through this particular swap. -/
public def HotCache (allocated consumed : World) (version : String) : Prop :=
  ∀ (last : IO.Ref (Option Observation)) (before : Observation) u v,
    (do IO.mkRef none : IO (IO.Ref (Option Observation))) allocated = .ok last u →
    (do last.swap none : IO (Option Observation)) consumed = .ok (some before) v →
    before.view.version = version → before.view.desired = true

/-- The merge patch requests exactly one replica and carries the Deployment
UID and read version. No template is supplied. -/
public def Refresh (config : Config) (target : Target) (version revision : String)
    (reply : Json) (s t : World) : Prop :=
  ∃ exe args, config.client = .ok (exe, args) ∧
    let body := Json.mkObj [
      ("metadata", Json.mkObj [("uid", toJson target.uid), ("resourceVersion", toJson version),
        ("labels", Json.mkObj [("hydra.io/scale-revision", toJson revision)])]),
      ("spec", Json.mkObj [("replicas", toJson (1 : Nat))])]
    ∃ output, IO.Process.output { cmd := exe.toString, args := args ++ #["patch", "deployment/" ++ target.name, "--type=merge", "-p",
      body.compress] ++ #["-o", "json"] } none s = .ok output t ∧
      output.exitCode = 0 ∧ Json.parse output.stdout = .ok reply

/-- From the cached read to the saved acknowledgment for this turn.
The activation marker stays fixed and the Deployment version changes. -/
public def ReissuedAt (config : Config) (history scope : String) (target : Target)
    (version : String) (a b s t : World) (toVersion : String) : Prop :=
  toVersion ≠ version ∧
  ∃ (last : IO.Ref (Option Observation)) (pending : IO.Ref (Option (String × Observation)))
      (before ack : Observation), ∃ bytes revision reply r u x y,
    (do IO.mkRef none : IO (IO.Ref (Option Observation))) a = .ok last r ∧
    (do IO.mkRef none : IO (IO.Ref (Option (String × Observation)))) r = .ok pending b ∧
    (do last.swap none : IO (Option Observation)) s = .ok (some before) u ∧
    before.view.version = version ∧ before.view.desired = true ∧
    IO.getRandomBytes 16 u = .ok bytes x ∧
    revision = (if before.activation.isSome then "active-" ++ Hydra.Hex.encode bytes
                else Hydra.Hex.encode bytes) ∧
    Refresh config target version revision reply x y ∧
    inspect config history scope target reply (some revision) = .ok ack ∧
    ack.view.version = toVersion ∧ ack.view.desired = true ∧
    ack.activation = before.activation ∧ ack.generation ≥ before.generation ∧
    (do pending.set (some (revision, ack)) : IO Unit) y = .ok () t

/-- A hot reissue together with its returned Deployment version. -/
public def Reissued (config : Config) (history scope : String) (target : Target)
    (version : String) (a b s t : World) : Prop :=
  ∃ next, ReissuedAt config history scope target version a b s t next

variable {config : Config} {target : Target} {history scope : String}
  {p : Provider} {a b s t : World}

/-- The acknowledgment itself suffices to exclude older conditional
writes on this same Deployment. Pair both observed versions with their
cuts in one non-reusing history, before any subsequent readiness check. -/
public theorem ReissuedAt.separated {fromVersion toVersion : String} {version : Nat → String}
    {first later : Nat}
    (issued : ReissuedAt config history scope target fromVersion a b s t toVersion)
    (before : version first = fromVersion) (ack : version later = toVersion)
    (ordered : first ≤ later) (unique : History.NoABA version) :
    Contraction.Separated version first later := by
  have changed := issued.1
  exact (Contraction.separated_iff version).mpr unique first later ordered
    fun same => changed (ack.symm.trans (same.symm.trans before))

private theorem provider_ok {config : Config} {history scope : String} {target : Target} {a b : World}
    {p : Provider} (created : provider config history scope target a = .ok p b) :
    ∃ exe args, ∃ (last : IO.Ref (Option Observation)),
      ∃ (pending : IO.Ref (Option (String × Observation))), ∃ r,
      config.client = .ok (exe, args) ∧
      (do IO.mkRef none : IO (IO.Ref (Option Observation))) a = .ok last r ∧
      (do IO.mkRef none : IO (IO.Ref (Option (String × Observation)))) r = .ok pending b ∧
      p.set = (fun claimant version desired => do
        let some before ← last.swap none | throw (IO.userError "missing worker observation")
        unless target.claimant == claimant && before.view.version == version do
          throw (IO.userError "wrong claimant or worker resourceVersion")
        let rotate := desired && !before.view.desired
        let revision ← if rotate then do
          unless before.current do throw (IO.userError "worker drain not yet observed")
          let pods ← IO.ofExcept (inventory (← selected exe args target "pods") false)
          unless pods.isEmpty do throw (IO.userError "worker Pods still present")
          pure (activationRevision before.generation)
        else do
          let nonce := Hydra.Hex.encode (← IO.getRandomBytes 16)
          pure (if before.activation.isSome then activePrefix ++ nonce else nonce)
        let body := patch target version revision desired rotate
        let json ← invoke exe args #["patch", "deployment/" ++ target.name, "--type=merge", "-p", body.compress]
        let ack ← IO.ofExcept (inspect config history scope target json (some revision) none)
        let expected := nextActivation before.activation before.view.desired desired revision
        unless ack.view.version != version && ack.view.desired == desired && ack.activation == expected &&
            ack.generation ≥ before.generation do
          throw (IO.userError "unconfirmed worker Deployment change")
        if desired then pending.set (some (revision, ack))) := by
  apply Triple.of_ok created
  unfold provider providerFor
  vcgen
  subst_vars
  exact ⟨exe, args, last, pending, _, ‹_›,
    BaseIO.toEIO_eq_ok.mpr ‹IO.mkRef none a = _›,
    BaseIO.toEIO_eq_ok.mpr ‹IO.mkRef none _ = _›, rfl⟩

/-- A hot write must consume the cached version. -/
public theorem refresh {claimant : UInt64} {version : String}
    (created : provider config history scope target a = .ok p b)
    (hot : HotCache a s version)
    (write : p.set claimant version true s = .ok () t) :
    target.claimant = claimant ∧ Reissued config history scope target version a b s t := by
  obtain ⟨exe, args, last, pending, r, configured, allocated, saved, hset⟩ := provider_ok created
  rw [hset] at write
  clear hset
  obtain ⟨seen, _, pop, rest⟩ := EIO.bind_ok write
  cases seen with
  | none => apply Triple.of_ok rest; vcgen
  | some before =>
    dsimp only at rest
    split at rest
    case isFalse => apply Triple.of_ok rest; vcgen
    rename_i hsame
    simp only [Bool.and_eq_true, beq_iff_eq] at hsame
    have desired := hot last before _ _ allocated pop hsame.2
    simp only [desired, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at rest
    apply Triple.of_ok rest
    unfold invoke
    vcgen
    all_goals try grind
    subst_vars
    have valid := ‹(_ && _) = true›
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at valid
    rename_i bytes _ hnonce _ hran hzero hparsed hchecked _ _ hsetP
    exact ⟨_, valid.1.1.1, last, pending, before, ack, bytes, _, json, r, _, _, _,
      allocated, saved, pop, hsame.2, desired, hnonce, rfl,
      ⟨exe, args, configured, result, hran, beq_iff_eq.mp hzero, hparsed⟩,
      hchecked, rfl, valid.1.1.2, valid.1.2, valid.2,
      by rw [ST.Ref.set_IO_eq]; exact BaseIO.toIO_eq_ok.mpr hsetP⟩

variable {ledger : Ledger} {worker : Worker} {clock : IO Nat} {since : Option Idle}
  {grace now : Nat} {d : Demand} {first : View} {i : WorkerInstance} {u v w : World}

/-- A charged activation after a change of Pod. Read the first and last
inventories separately, with the versioned reissue in between. Only the
second serving Pod is passed to the launch gate. -/
public theorem charged_rebind {idle : Option Idle}
    (created : provider config history scope target a = .ok p b)
    (demand : ledger.observe worker.claimant s = .ok d u)
    (tick : clock u = .ok now v) (read : p.observe worker.claimant v = .ok first w)
    (charged : d.charged = true) (serving : first.serving = some i)
    (different : d.admitted ≠ some i)
    (hot : HotCache a w first.version)
    (ok : reconcile ledger p grace clock worker since s = .ok (idle, .activated) t) :
    target.claimant = worker.claimant ∧
    ∃ doc rev list x fresh y next revision pods j,
      Reads config target doc list rev v w ∧
      decode config history scope target doc rev (some list) = .ok first ∧
      Eligible config target list i ∧
      p.set worker.claimant first.version true w = .ok () x ∧
      Reissued config history scope target first.version a b w x ∧
      p.observe worker.claimant x = .ok fresh y ∧
      Reads config target next pods revision x y ∧
      decode config history scope target next revision (some pods) = .ok fresh ∧
      fresh.desired = true ∧ fresh.version ≠ first.version ∧
      Eligible config target pods j ∧ fresh.serving = some j ∧
      ledger.reopen worker.claimant j y = .ok () t := by
  obtain ⟨key, doc, rev, list, previous, decoded, eligible⟩ := observed created read serving
  rw [Contraction.charged_retry demand tick read charged serving different] at ok
  apply Triple.of_ok ok
  vcgen
  all_goals try grind
  subst_vars
  rename_i hwrite _ got _ active changed _ _ hreopen _
  obtain ⟨_, next, revision, pods, docs, parsed, ready⟩ := observed created got active
  simp only [Bool.and_eq_true, bne_iff_ne] at changed
  exact ⟨doc, rev, list, _, _, _, next, revision, pods, _,
    previous, decoded, eligible, hwrite, (refresh created hot hwrite).2,
    got, docs, parsed, changed.1, changed.2, ready, active, hreopen⟩

/-- The read cache survives to the idle close, and nonce allocation succeeds.
This premise identifies the cache by the provider's allocation, independently
of the outcome of the subsequent command. -/
public def ZeroCache (allocated consumed issued : World) (version revision : String)
    (activation : Option String) (generation : Nat) : Prop :=
  ∀ (last : IO.Ref (Option Observation)) r,
    (do IO.mkRef none : IO (IO.Ref (Option Observation))) allocated = .ok last r →
    ∃ before u bytes,
      (do last.swap none : IO (Option Observation)) consumed = .ok (some before) u ∧
      before.view.version = version ∧ before.activation = activation ∧
      before.generation = generation ∧ IO.getRandomBytes 16 u = .ok bytes issued ∧
      revision = (if activation.isSome then "active-" ++ Hydra.Hex.encode bytes
                  else Hydra.Hex.encode bytes)

/-- Command and reply at the process boundary for a conditional scale-down. -/
public def zeroReply (exe : System.FilePath) (args : Array String) (target : Target)
    (version revision : String) : IO Json := do
  let body := Json.mkObj [
    ("metadata", Json.mkObj [("uid", toJson target.uid), ("resourceVersion", toJson version),
      ("labels", Json.mkObj [("hydra.io/scale-revision", toJson revision)])]),
    ("spec", Json.mkObj [("replicas", toJson (0 : Nat))])]
  let command := #["patch", "deployment/" ++ target.name, "--type=merge", "-p", body.compress]
  let result ← IO.Process.output { cmd := exe.toString, args := args ++ command ++ #["-o", "json"] }
  unless result.exitCode == 0 do
    throw (IO.userError s!"Kubernetes command failed with exit code {result.exitCode}")
  IO.ofExcept (Json.parse result.stdout)

/-- Exact conditional scale-down, including the reply checks. No template
or activation label appears in the merge patch. -/
public def sendZero (exe : System.FilePath) (args : Array String) (config : Config)
    (history scope : String) (target : Target) (version revision : String)
    (activation : Option String) (generation : Nat) : IO Unit := do
  let json ← zeroReply exe args target version revision
  let ack ← IO.ofExcept (inspect config history scope target json (some revision))
  unless ack.view.version != version && ack.view.desired == false && ack.activation == activation &&
      ack.generation ≥ generation do
    throw (IO.userError "unconfirmed worker Deployment change")
  pure ()

/-- The client and its options are those of the configured provider. -/
public def ConfiguredClient (config : Config) (exe : System.FilePath) (args : Array String) : Prop :=
  config.client = .ok (exe, args)

variable {revision : String} {activation : Option String} {generation : Nat} {x : World}

/-- The installed idle turn has this continuation even when the PATCH
commits and the client subsequently reports an error. -/
public theorem closing_zero
    (created : provider config history scope target a = .ok p b)
    (key : target.claimant = worker.claimant)
    (turn : Contraction.Closing ledger p grace clock worker since s w d first)
    (cached : ZeroCache a w x first.version revision activation generation) :
    ∃ exe args, ConfiguredClient config exe args ∧
      reconcile ledger p grace clock worker since s =
        (sendZero exe args config history scope target first.version revision activation generation
          >>= fun _ => pure (none, Action.scaledDown) : IO _) x := by
  rw [turn.result]
  obtain ⟨exe, args, last, _, _, configured, allocated, _, hset⟩ := provider_ok created
  obtain ⟨before, u, bytes, pop, same, rfl, rfl, nonce, rfl⟩ := cached last _ allocated
  refine ⟨exe, args, configured, ?_⟩
  rw [hset, bind_assoc, EIO.bind_of_ok _ pop]
  simp only [key, same, beq_self_eq_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [bind_assoc, EIO.bind_of_ok _ nonce]
  simp only [pure_bind, invoke, sendZero, zeroReply, patch, activePrefix, nextActivation, bind_assoc]
  rfl

/-- The original command retains its read version across scaler replacement.
A later checked write for the same target separates that precondition from
every subsequent comparison in the same non-reusing provider history. -/
public theorem fenced_zero {fromVersion toVersion : String} {version : Nat → String}
    {read start later : Nat} {a' b' s' t' : World}
    (created : provider config history scope target a = .ok p b)
    (key : target.claimant = worker.claimant)
    (turn : Contraction.Closing ledger p grace clock worker since s w d first)
    (cached : ZeroCache a w x first.version revision activation generation)
    (issued : ReissuedAt config history scope target fromVersion a' b' s' t' toVersion)
    (inspected : version read = first.version) (old : read ≤ start)
    (before : version start = fromVersion) (ack : version later = toVersion)
    (ordered : start ≤ later) (unique : History.NoABA version) :
    ∃ exe args, ConfiguredClient config exe args ∧
      reconcile ledger p grace clock worker since s =
        (sendZero exe args config history scope target first.version revision activation generation
          >>= fun _ => pure (none, Action.scaledDown) : IO _) x ∧
      ∀ commit ≥ later, first.version ≠ version commit := by
  obtain ⟨exe, args, configured, exactCall⟩ := closing_zero created key turn cached
  have apart := issued.separated before ack ordered unique
  exact ⟨exe, args, configured, exactCall, (turn.fenced inspected old apart).2⟩

/-- For one pinned Deployment, both scale and installation read a version
before testing their issuing ledger. A stale writer that passes that test
cannot commit against its read version after the successor changes the
label. A later read cannot pass the same ledger test. The install and
commit cuts refer to provider effects, even if the replies are lost. -/
public theorem stale_after_takeover {epoch : Nat → Nat} {version : Nat → String}
    {owner read check install ack commit : Nat}
    (ordered : read ≤ check) (epochs : Monotone epoch)
    (newer : owner < epoch install)
    (updated : install ≤ ack) (changed : version install ≠ version ack)
    (later : ack ≤ commit) (unique : History.NoABA version) :
    epoch check ≠ owner ∨ version read ≠ version commit := by
  by_cases current : epoch check = owner
  · right
    have prior : check < install := by
      by_contra! after
      exact newer.not_ge ((epochs after).trans_eq current)
    intro same
    exact changed ((unique read install commit (ordered.trans prior.le)
      (updated.trans later) same).trans (unique read ack commit
        (ordered.trans (prior.le.trans updated)) later same).symm)
  · exact .inl current

end Hydra.Controller.WarmPool.Kubernetes
