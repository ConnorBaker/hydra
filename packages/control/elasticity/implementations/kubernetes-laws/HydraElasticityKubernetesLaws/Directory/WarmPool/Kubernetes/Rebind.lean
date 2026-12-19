module

public import HydraElasticityKubernetesLaws.WarmPool.Readiness
public import HydraElasticityLaws.WarmPool.Contraction
import all HydraElasticityKubernetes.WarmPool
import all HydraElasticityKubernetesLaws.WarmPool.Readiness
import HydraFoundationProof.WP

namespace Hydra.Controller.WarmPool.Kubernetes

open Lean
open Hydra.Agent (WorkerInstance)
open Hydra.WP Std.WP

set_option experimental.vcgen true

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem eioBindOk {α β : Type} {x : IO α} {f : α → IO β} {b : β} {s t : Token}
    (h : (x >>= f) s = .ok b t) : ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok h
  vcgen
  rename_i a u hx _ _ hf hb ht
  subst hb ht
  exact ⟨a, u, hx, hf⟩

private theorem eioPureEq {α : Type} {a b : α} {s t : Token}
    (h : (pure a : IO α) s = .ok b t) : a = b ∧ s = t := by
  apply Triple.of_ok h
  vcgen
  · assumption
  · assumption

/-- In a serialized hot turn the Deployment observation consumed by the
write still denotes the desired replica. The caller supplies the reference
history from provider creation through this particular swap. -/
public def HotCache (allocated consumed : Token) (version : String) : Prop :=
  ∀ (last : IO.Ref (Option Observation)) (before : Observation) u v,
    (do IO.mkRef none : IO (IO.Ref (Option Observation))) allocated = .ok last u →
    (do last.swap none : IO (Option Observation)) consumed = .ok (some before) v →
    before.view.version = version → before.view.desired = true

/-- The merge patch requests exactly one replica and carries the Deployment
UID and read version. No template is supplied. -/
public def Refresh (config : Config) (target : Target) (version revision : String)
    (reply : Json) (s t : Token) : Prop :=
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
    (version : String) (a b s t : Token) (toVersion : String) : Prop :=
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
    (version : String) (a b s t : Token) : Prop :=
  ∃ next, ReissuedAt config history scope target version a b s t next

variable {config : Config} {target : Target} {history scope : String}
  {p : Provider} {a b s t : Token}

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

/-- A hot write must consume the cached version. -/
public theorem refresh {claimant : UInt64} {version : String}
    (created : provider config history scope target a = .ok p b)
    (hot : HotCache a s version)
    (write : p.set claimant version true s = .ok () t) :
    target.claimant = claimant ∧ Reissued config history scope target version a b s t := by
  unfold provider providerFor at created
  obtain ⟨⟨exe, args⟩, _, client, rest⟩ := eioBindOk created
  obtain ⟨configured, rfl⟩ := ofExcept_ok client
  dsimp only [Prod.fst, Prod.snd] at rest
  by_cases valid : (validName target.name && !target.uid.trimAscii.isEmpty) = true
  · rw [ite_eq_left valid] at rest
    obtain ⟨last, _, allocated, r1⟩ := eioBindOk rest
    obtain ⟨pending, _, saved, r2⟩ := eioBindOk r1
    obtain ⟨eqP, rfl⟩ := eioPureEq r2
    cases eqP
    dsimp only at write
    obtain ⟨seen, _, pop, r3⟩ := eioBindOk write
    cases seen with
    | none => apply Triple.of_ok r3; vcgen
    | some before =>
      dsimp only at r3
      split at r3
      · rename_i same
        simp only [Bool.and_eq_true, beq_iff_eq] at same
        have desired := hot last before _ _ allocated pop same.2
        simp only [desired, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at r3
        obtain ⟨bytes, x, nonce, r4⟩ := eioBindOk r3
        obtain ⟨revision, z, rev, r4⟩ := eioBindOk r4
        obtain ⟨reply, y, patchCall, r5⟩ := eioBindOk r4
        obtain ⟨revEq, rfl⟩ := eioPureEq rev
        unfold invoke at patchCall
        obtain ⟨output, _, ran, returned⟩ := eioBindOk patchCall
        have zero : output.exitCode = 0 := by
          split at returned
          · exact beq_iff_eq.mp (by assumption)
          · apply Triple.of_ok returned; vcgen
        rw [ite_eq_left (beq_iff_eq.mpr zero)] at returned
        obtain ⟨parsed, rfl⟩ := ofExcept_ok returned
        obtain ⟨ack, _, checked, r6⟩ := eioBindOk r5
        obtain ⟨decoded, rfl⟩ := ofExcept_ok checked
        split at r6
        · rename_i valid
          simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at valid
          exact ⟨same.1, _, valid.1.1.1, last, pending, before, ack, bytes, revision, reply, _, _, _, _, allocated,
            saved, pop, same.2, desired, nonce, revEq.symm, ⟨exe, args, configured, output, ran, zero, parsed⟩,
            decoded, rfl, valid.1.1.2, valid.1.2, valid.2, r6⟩
        · apply Triple.of_ok r6; vcgen
      · apply Triple.of_ok r3; vcgen
  · rw [ite_eq_right valid] at rest; apply Triple.of_ok rest; vcgen

variable {ledger : Ledger} {worker : Worker} {clock : IO Nat} {since : Option Idle}
  {grace now : Nat} {d : Demand} {first : View} {i : WorkerInstance} {u v w : Token}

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
  obtain ⟨⟨⟩, x, write, rest⟩ := eioBindOk ok
  obtain ⟨fresh, y, got, rest⟩ := eioBindOk rest
  cases active : fresh.serving with
  | none => simp only [active] at rest; cases (eioPureEq rest).1
  | some j =>
    simp only [active] at rest
    split at rest
    · rename_i changed
      obtain ⟨⟨⟩, _, reopen, done⟩ := eioBindOk rest
      obtain ⟨_, rfl⟩ := eioPureEq done
      obtain ⟨_, next, revision, pods, docs, parsed, ready⟩ := observed created got active
      simp only [Bool.and_eq_true, bne_iff_ne] at changed
      exact ⟨key, doc, rev, list, x, fresh, y, next, revision, pods, j,
        previous, decoded, eligible, write, (refresh created hot write).2,
        got, docs, parsed, changed.1, changed.2, ready, active, reopen⟩
    · cases (eioPureEq rest).1

/-- The read cache survives to the idle close, and nonce allocation succeeds.
This premise identifies the cache by the provider's allocation, independently
of the outcome of the subsequent command. -/
public def ZeroCache (allocated consumed issued : Token) (version revision : String)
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

variable {revision : String} {activation : Option String} {generation : Nat} {x : Token}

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
  unfold provider providerFor at created
  obtain ⟨⟨exe, args⟩, _, client, rest⟩ := eioBindOk created
  obtain ⟨configured, rfl⟩ := ofExcept_ok client
  dsimp only [Prod.fst, Prod.snd] at rest
  by_cases valid : (validName target.name && !target.uid.trimAscii.isEmpty) = true
  · rw [ite_eq_left valid] at rest
    obtain ⟨last, _, allocated, r1⟩ := eioBindOk rest
    obtain ⟨pending, _, _, r2⟩ := eioBindOk r1
    obtain ⟨eqP, rfl⟩ := eioPureEq r2
    cases eqP
    dsimp only
    refine ⟨exe, args, configured, ?_⟩
    obtain ⟨before, u, bytes, pop, same, rfl, rfl, nonce, rfl⟩ := cached last _ allocated
    rw [bind_assoc, EIO.bind_of_ok _ pop]
    simp only [key, same, beq_self_eq_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [bind_assoc, EIO.bind_of_ok _ nonce]
    simp only [pure_bind, invoke, sendZero, zeroReply, patch, activePrefix, nextActivation, bind_assoc]
    rfl
  · rw [ite_eq_right valid] at rest; apply Triple.of_ok rest; vcgen

/-- The original command retains its read version across scaler replacement.
A later checked write for the same target separates that precondition from
every subsequent comparison in the same non-reusing provider history. -/
public theorem fenced_zero {fromVersion toVersion : String} {version : Nat → String}
    {read start later : Nat} {a' b' s' t' : Token}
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
