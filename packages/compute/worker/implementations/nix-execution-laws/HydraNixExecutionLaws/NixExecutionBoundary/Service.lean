module

public import HydraNixExecution.NixExecutionBoundary.Core
public import HydraNixExecution.NixExecutionBoundary.Admitted
public import HydraNixExecution.ExecutionAuthority
public import HydraNixExecutionRecovery.Boundary
public import HydraWorker.ExecutionAuthority.Completion
public import HydraWorkerLaws.ExecutionAuthority.Settlement
public import HydraWorkerLaws.ExecutionAuthority.Observation
public import HydraWorkerLaws.RemoteExecution
public import HydraAuthorityLaws.Execution.RequestResolution
public import HydraFoundationProof.WP
import all HydraNixExecution.NixExecutionBoundary.Core
import all HydraNixExecution.NixExecutionBoundary.Admitted
import all HydraNixExecution.ExecutionAuthority
import all HydraNixExecutionRecovery.Boundary
import all HydraWorkerFilesystem.ExecutionBoundary
import all HydraManagedBuild.NixExecutionBoundary.Build
import all HydraWorker.ExecutionAuthority.Core
import all HydraWorker.ExecutionAuthority.Completion
import all HydraWorkerLaws.ExecutionAuthority.Settlement
import all HydraAuthorityLaws.Execution.RequestResolution

/-! Execution boundary service, retirement quiescence, process lifetime,
admitted handoff, and failure policy laws. -/

namespace Hydra.Agent.NixExecutionBoundary

open Lean Hydra.Agent.ExecutionAuthority Hydra.Agent.ExecutionBoundary
open Hydra.Agent.Recovery Hydra.Agent.Control Hydra.Agent.RemoteExecution
open Hydra.WP Std.WP
open scoped Hydra.WP

local notation "Adapter" => ManagedExecution UInt64 UInt64 String Store.Realization.Bundle
local notation "Run" => SupervisedExecution.Binding UInt64 UInt64 String
local notation "Log" => ManagedJournal UInt64 UInt64 String
local notation "Launches" => Journal UInt64 UInt64 String

section
set_option experimental.vcgen true

/-- Unpack a successful `openExecution` into the reopened boundary and installed callbacks. -/
public theorem openExecution_ok {config : Configuration} {resolve : String → IO NixSelection}
    {protect : Bool} {adapter : Adapter} {a b : World}
    (opened : openExecution config resolve protect a = .ok adapter b) :
    ∃ dir u pin exec, Boundary.reopen config.directory u = .ok dir b ∧
      adapter = { dir.managed (Output := Store.Realization.Bundle) fun _ =>
          throw (IO.userError "managed Nix requires a detached executor") with
        pinLedger := pin, recoverResult := some (recoverJoined dir resolve protect)
        recoverJoinedFailure := some fun expected (handle : Handle UInt64 UInt64 String) => do
          unless expected = (dir.managed (Output := Store.Realization.Bundle) fun _ =>
            throw (IO.userError "managed Nix requires a detached executor")).identity handle do return false
          discard dir.ledger
          let some encoded ← dir.recoverResult ⟨handle.key, handle.dispatch⟩ | return false
          let some (.joinedFailure failure) := decodeRetained encoded protect | return false
          (fun selected => supports selected && decide (failure.work = Work.ofSelection selected)) <$>
            resolve handle.dispatch.descriptor
        execute := exec } := by
  (apply Triple.of_ok opened; unfold openExecution openExecutionFor openExecutionWith; vcgen)
  subst_vars; exact ⟨_, _, _, _, ‹Boundary.reopen _ _ = _›, rfl⟩
/-- The extra feature requires a floating output under the requested name
in the selected entry of the observed derivation document. -/
public theorem BuildMode.floating_requires_declaration
    {storeDir : System.FilePath} {job : Evaluator.Iets.Job} {name : String}
    {request : Evaluator.DerivationEvidence.Request storeDir job name} {document : Evaluator.DerivationJson.Document}
    (observed : Evaluator.DerivationEvidence.Observation request document) (mode : ofDeclaration observed.declaration = .floating) :
    document.find? request.basename = some observed.derivation ∧
      ∃ algorithm method, (name, .floating algorithm method) ∈ observed.derivation.outputs := by
  refine ⟨observed.documents, ?_⟩; have declared := observed.declares
  cases h : observed.declaration with
  | floating algorithm method => exact ⟨algorithm, method, h ▸ declared⟩
  | _ => simp [h, ofDeclaration] at mode
/-- The resolved decision name and the exact reads behind a positive
retirement, including the final read following any prevention attempt. -/
public def ObservedAt (dir : Boundary) (h : DispatchHandle) (q : Quiescence) (path : System.FilePath) : Prop :=
  let grant : Binding := ⟨h.key, h.dispatch⟩
  ∃ s a prior b u v bytes,
    dir.decisionFile grant s = .ok path a ∧ readIfPresent path a = .ok prior b ∧
    (if prior.isNone then discard <| dir.decide path (grant.record "prevented-before-launch").toUTF8
      else pure ()) b = .ok () u ∧ readIfPresent path u = .ok (some bytes) v ∧
    ((bytes = (grant.record "prevented-before-launch").toUTF8 ∧ q.evidence = "prevented-before-launch") ∨
     ((bytes = (grant.record "admitted").toUTF8 ∨ bytes = grant.admission.toUTF8) ∧
      (∃ result w, dir.readJoined grant path bytes v = .ok (some result) w) ∧ q.evidence = "whole-action-joined"))
/-- A physical execution directory and a complete requested grant.
The initial absence check may have raced with either admission or prevention. -/
public def Observed (dir : Boundary) (h : DispatchHandle) (q : Quiescence) : Prop :=
  q.identity = dir.identity ⟨h.key, h.dispatch⟩ ∧ ∃ path, ObservedAt dir h q path
section
variable {dir : Boundary} {h : DispatchHandle} {q : Quiescence} {s t : World}
/-- A Nix retirement names its boundary occurrence and distinguishes
permanent prevention from a checked join, even without retained output. -/
public theorem Observed.classify (seen : Observed dir h q) :
    q.identity = dir.identity ⟨h.key, h.dispatch⟩ ∧
      (q.evidence = "prevented-before-launch" ∨ q.evidence = "whole-action-joined") :=
  let ⟨same, _, _, _, _, _, _, _, _, _, _, _, _, either⟩ := seen; ⟨same, either.imp And.right (·.2.2)⟩
private theorem admission_of_join {path grant bytes result}
    (ok : dir.readJoined grant path bytes s = .ok (some result) t) :
    bytes = (grant.record "admitted").toUTF8 ∨ bytes = grant.admission.toUTF8 := by
  unfold Boundary.readJoined at ok; split at ok <;> simp_all [EIO.pure_eq]
/-- A positive retirement re-reads the winning decision even if it attempted
to install prevention. A missing decision or missing join cannot suffice. -/
public theorem observed_of_retire (ok : dir.retire ⟨h.key, h.dispatch⟩ s = .ok (some q) t) :
    Observed dir h q := by
  (apply Triple.of_ok ok; unfold Boundary.retire; vcgen) <;>
    simp only [Option.some.injEq, reduceCtorEq] at * <;> subst_vars
  all_goals first
    | exact ⟨rfl, _, s, _, _, _, _, _, _, ‹_›, ‹_›,
        (by first | (simp only [‹Option.isNone _ = true›, ↓reduceIte]; exact EIO.discard_ok_iff.mpr ⟨_, ‹_›⟩)
                  | (simp only [‹¬ Option.isNone _ = true›]; exact EIO.pure_eq _ _)),
        by simpa [eq_of_beq ‹_›] using ‹readIfPresent _ _ = _›, .inl ⟨eq_of_beq ‹_›, rfl⟩⟩
    | (obtain ⟨res, rfl⟩ := Option.isSome_iff_exists.mp ‹Option.isSome _ = true›
       exact ⟨rfl, _, s, _, _, _, _, _, _, ‹_›, ‹_›,
        (by first | (simp only [‹Option.isNone _ = true›, ↓reduceIte]; exact EIO.discard_ok_iff.mpr ⟨_, ‹_›⟩)
                  | (simp only [‹¬ Option.isNone _ = true›]; exact EIO.pure_eq _ _)),
        ‹_›, .inr ⟨admission_of_join ‹_›, ⟨res, _, ‹_›⟩, rfl⟩⟩)
/-- The callback actually installed by the Linux worker consults the
reopened directory at this binding. This holds in either retention mode. -/
public theorem observed_of_open {config : Configuration} {resolve : String → IO NixSelection}
    {protect : Bool} {adapter : Adapter} {a b : World} {id : ExecutionIdentity}
    (opened : openExecution config resolve protect a = .ok adapter b) (ok : adapter.quiesce id h s = .ok (some q) t) :
    ∃ dir u v, Boundary.reopen config.directory u = .ok dir v ∧ id = q.identity ∧ Observed dir h q := by
  obtain ⟨dir, u, _, _, reopened, rfl⟩ := openExecution_ok opened; dsimp only [Boundary.managed] at ok
  have ⟨same, checked⟩ : id = dir.identity ⟨h.key, h.dispatch⟩ ∧ ∃ v, dir.retire ⟨h.key, h.dispatch⟩ v = .ok (some q) t := by
    (apply Triple.of_ok ok; vcgen) <;> simp_all
    · rfl
    · exact ⟨_, ‹dir.retire _ _ = _›⟩
  have observed := observed_of_retire (h := h) checked.choose_spec
  exact ⟨dir, u, b, reopened, same.trans observed.1.symm, observed⟩
/-- Issuance by a managed Nix adapter for this full grant. A journal may
remember a call by a worker that has since been replaced. -/
@[expose] public def Issued (h : DispatchHandle) (q : Quiescence) : Prop :=
  ∃ config resolve protect a b adapter u v,
    openExecution config resolve protect a = .ok adapter b ∧ adapter.quiesce q.identity h u = .ok (some q) v
/-- The receipt was read from the managed journal or accepted there after
the claim was retired. A fresh write need not be the first write. -/
@[expose] public def Logged (launches : Launches) (journal : Log) (adapter : Adapter)
    (h : DispatchHandle) (v : World) (q : Quiescence) : Prop :=
  ∃ u, journal.read h.key h.dispatch v = .ok (some ⟨q.identity, some q.evidence⟩) u ∨
    (journal.read h.key h.dispatch v = .ok (some ⟨q.identity, none⟩) u ∧
      ∃ x y z, launches.retire h.key h.dispatch u = .ok .claimed x ∧
        adapter.quiesce q.identity h x = .ok (some q) y ∧ journal.recordQuiet h.key h.dispatch q y = .ok true z)
section
variable {Decision : Type} {worker : Worker UInt64 UInt64 String Store.Realization.Bundle Decision}
    {journal : Log} {launches : Launches} {adapter : Adapter} {v : World}
/-- Only the replay branch needs a provenance law for a prior receipt.
The live branch recovers issuance from the worker's own callback. -/
public theorem observed_of_quiet {config : Configuration} {resolve : String → IO NixSelection}
    {protect : Bool} {a b : World} (opened : openExecution config resolve protect a = .ok adapter b)
    (quiet : Worker.QuietRead h launches journal adapter v)
    (prior : ∀ ref u, journal.read h.key h.dispatch v = .ok (some ⟨adapter.identity h, some ref⟩) u → Issued h ⟨adapter.identity h, ref⟩) :
    ∃ ref, let receipt : Quiescence := ⟨adapter.identity h, ref⟩
           Logged launches journal adapter h v receipt ∧ ∃ dir, Observed dir h receipt := by
  obtain ⟨⟨id, evidence⟩, u, read, same, witness⟩ := quiet; dsimp only at same witness; subst id
  rcases witness with already | ⟨_, x, ⟨id, ref⟩, y, z, retired, call, exactId, written⟩
  · cases evidence with
    | none => cases already
    | some ref =>
      obtain ⟨_, _, _, _, _, _, _, _, init, callback⟩ := prior ref u read
      obtain ⟨dir, _, _, _, _, seen⟩ := observed_of_open init callback; exact ⟨ref, ⟨u, .inl read⟩, dir, seen⟩
  · dsimp only at exactId; subst id evidence
    obtain ⟨dir, _, _, _, _, seen⟩ := observed_of_open opened call
    exact ⟨ref, ⟨u, .inr ⟨read, x, y, z, retired, call, written⟩⟩, dir, seen⟩
/-- The pending case supplies the same evidence as an uncached active
or stopping confirmation. -/
public theorem confirmed {config : Configuration} {resolve : String → IO NixSelection}
    {protect : Bool} {a b : World} (opened : openExecution config resolve protect a = .ok adapter b)
    (route : worker.RetirementRoute launches journal adapter) (pending : worker.PendingConfirmation h s v)
    (ok : worker.confirmQuiescence h s = .ok (some .quiescent) t)
    (prior : ∀ ref u, journal.read h.key h.dispatch v = .ok (some ⟨adapter.identity h, some ref⟩) u → Issued h ⟨adapter.identity h, ref⟩) :
    ∃ ref, let receipt : Quiescence := ⟨adapter.identity h, ref⟩
           Logged launches journal adapter h v receipt ∧ ∃ dir, Observed dir h receipt :=
  observed_of_quiet opened (route.quiet pending ok) prior
/-- Interpret the observations of this confirmation against the same run.
The provider must establish a single protected decision history across
aliases and a lasting fence for each delegated route by the confirmation
cut. The directory name and the ledger pin cannot supply that guarantee. -/
public theorem confirmed_quiet {config : Configuration} {resolve : String → IO NixSelection}
    {protect : Bool} {a b : World} (opened : openExecution config resolve protect a = .ok adapter b)
    (route : worker.RetirementRoute launches journal adapter) (pending : worker.PendingConfirmation h s v)
    (ok : worker.confirmQuiescence h s = .ok (some .quiescent) t)
    (prior : ∀ ref u, journal.read h.key h.dispatch v = .ok (some ⟨adapter.identity h, some ref⟩) u → Issued h ⟨adapter.identity h, ref⟩)
    {Route Work : Type*} (history : Run → History Route Work) (cut : Nat)
    (physical : ∀ q dir, Logged launches journal adapter h v q → Observed dir h q → (history ⟨q.identity, h⟩).Drain cut) :
    ∀ effect ≥ cut, ((history ⟨adapter.identity h, h⟩).actual effect).outstanding = ∅ := by
  obtain ⟨ref, logged, dir, seen⟩ := confirmed opened route pending ok prior; exact History.quiet (physical _ dir logged seen)
/-- Even an exact identity and a nonempty retained string can pass the
worker's read test without a possible Nix issuance. -/
public theorem unissued (launches : Launches) (journal : Log) (adapter : Adapter) (h : DispatchHandle) (v : World) :
    let q : Quiescence := ⟨adapter.identity h, "unverified"⟩
    let fake := { journal with read := fun _ _ => pure (some ⟨q.identity, some q.evidence⟩) }
    Worker.QuietRead h launches fake adapter v ∧ ¬ Issued h q := by
  refine ⟨⟨⟨adapter.identity h, some "unverified"⟩, v, EIO.pure_eq _ _, rfl, .inl rfl⟩, ?_⟩
  rintro ⟨_, _, _, _, _, _, _, _, init, callback⟩; obtain ⟨_, _, _, _, _, seen⟩ := observed_of_open init callback
  exact (by decide : ¬ ("unverified" = "prevented-before-launch" ∨ "unverified" = "whole-action-joined")) seen.classify.2
private theorem link_ok {staging path : System.FilePath}
    (ok : linkIfAbsent staging path s = .ok true t) : IO.FS.hardLink staging path s = .ok () t := by
  (apply Triple.of_ok ok; unfold linkIfAbsent; vcgen) <;>
    simp_all [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, ExceptT.mk, EIO.pure_eq]
  · next _ _ _ _ _ h _ _ _ => obtain ⟨rfl, rfl⟩ := h; simp_all [EIO.pure_eq]
  · next _ _ _ _ _ _ _ h _ _ _ => obtain ⟨rfl, rfl⟩ := h; simp_all [EIO.pure_eq]
/-- The admission staging file and the exclusive link at this handoff.
A successful link can survive a later cleanup failure. -/
public def Linked (dir : Boundary) (grant : Binding) (path : System.FilePath) (s : World) : Prop :=
  ∃ nonce u handle v w x y,
    let staging := dir.directory / s!".{nonce}.pending"
    freshNonce s = .ok nonce u ∧ IO.FS.Handle.mk staging .writeNew u = .ok handle v ∧
    handle.write grant.admission.toUTF8 v = .ok () w ∧ handle.flush w = .ok () x ∧ IO.FS.hardLink staging path x = .ok () y
private theorem linked_of_decide {path : System.FilePath} {grant : Binding}
    (won : dir.decide path grant.admission.toUTF8 s = .ok true t) : Linked dir grant path s := by
  (apply Triple.of_ok won; unfold Boundary.decide; vcgen); simp_all
  exact ⟨_, _, _, _, _, _, _, ‹freshNonce _ = _›, ‹IO.FS.Handle.mk _ _ _ = _›,
    ‹IO.FS.Handle.write _ _ _ = _›, ‹IO.FS.Handle.flush _ _ = _›, link_ok ‹linkIfAbsent _ _ _ = _›⟩
/-- The concrete exclusive operation for the attempted publication. -/
public theorem Linked.hardLink {grant : Binding} {path : System.FilePath} (linked : Linked dir grant path s) :
    ∃ staging x y, IO.FS.hardLink staging path x = .ok () y :=
  let ⟨_, _, _, _, _, x, y, _, _, _, _, link⟩ := linked; ⟨_, x, y, link⟩
/-- Decision target resolved at the start of the delayed handoff. -/
public def DecisionTarget (dir : Boundary) (grant : Binding) (s : World) (path : System.FilePath) (x : World) : Prop :=
  dir.decisionFile grant s = .ok path x
/-- The deployment places the retirement read and a delayed handoff
in one protected history. The observed name remains occupied at the
attempt's target, possibly via an alias. A successful exclusive link
requires an absent target. Equality of names or scope cannot justify
the occupancy premise. -/
public structure DecisionFence (dir : Boundary) (h : DispatchHandle) (q : Quiescence)
    (later : Boundary) (grant : Binding) (s : World) (occupied : Nat → System.FilePath → Prop) (i j : Nat) : Prop where
  /-- The retirement read comes at or before the delayed attempt's cut. -/
  ordered : i ≤ j
  /-- The observed decision occupies its name at the retirement cut. -/
  read : ∀ path, ObservedAt dir h q path → occupied i path
  /-- The delayed attempt resolves a target protected by that decision. -/
  retained : ∀ path target x, ObservedAt dir h q path → DecisionTarget later grant s target x →
    i ≤ j → occupied i path → occupied j target
  /-- A successful link at the delayed cut requires a free target. -/
  exclusive : ∀ target x, DecisionTarget later grant s target x → Linked later grant target x → ¬ occupied j target
/-- The pre-action branch that refuses entry or propagates the exact
error, including a staging cleanup error. -/
public def Refused {Output : Type} (dir : Boundary) (grant : Binding) (s : World)
    (result : EST.Out IO.Error IO.RealWorld (Option Output)) : Prop :=
  (∃ e t, dir.decisionFile grant s = .error e t ∧ result = .error e t) ∨
  ∃ path u, dir.decisionFile grant s = .ok path u ∧
    ((∃ e t, dir.decide path grant.admission.toUTF8 u = .error e t ∧ result = .error e t) ∨
     (∃ t, dir.decide path grant.admission.toUTF8 u = .ok false t ∧ result = .ok none t))
/-- A blocked handoff propagates an error or returns no output. -/
public theorem Refused.outcome {Output : Type} {grant : Binding}
    {result : EST.Out IO.Error IO.RealWorld (Option Output)}
    (blocked : Refused dir grant s result) : (∃ e t, result = .error e t) ∨ ∃ t, result = .ok none t := by
  rcases blocked with ⟨e, t, _, same⟩ | ⟨_, _, _, (⟨e, t, _, same⟩ | ⟨t, _, same⟩)⟩
  · exact .inl ⟨e, t, same⟩
  · exact .inl ⟨e, t, same⟩
  · exact .inr ⟨t, same⟩
/-- At a protected decision, both prevention and a retained join fence
a delayed handoff. The worker reaches the refusal or error branch before
the action. Already admitted work and its descendants remain external. -/
public theorem Observed.fences {later : Boundary} {grant : Binding} {Output : Type}
    {occupied : Nat → System.FilePath → Prop} {i j : Nat}
    (seen : Observed dir h q) (fence : DecisionFence dir h q later grant s occupied i j)
    (action : IO (Output × Option String)) : Refused later grant s (later.runRetaining grant action s) := by
  obtain ⟨_, path, located⟩ := seen; obtain ⟨order, reflects, retained, exclusive⟩ := fence
  unfold Boundary.runRetaining; rw [EIO.bind_eq]
  cases found : later.decisionFile grant s with
  | error e t => exact .inl ⟨e, t, found, rfl⟩
  | ok target x =>
    refine .inr ⟨target, x, found, ?_⟩; dsimp only; rw [EIO.bind_eq]
    cases decided : later.decide target grant.admission.toUTF8 x with
    | error e t => exact .inl ⟨e, t, rfl, rfl⟩
    | ok won t => cases won with
      | false => exact .inr ⟨t, rfl, EIO.pure_eq none t⟩
      | true => exact (exclusive target x found (linked_of_decide decided) (retained path target x located found order (reflects path located))).elim
/-- A retry of the retired dispatch at a protected target returns no
output, even on a replacement boundary or after a lost reply. -/
public theorem Observed.fences_retry {later : Boundary} {Output : Type}
    {occupied : Nat → System.FilePath → Prop} {i j : Nat}
    (seen : Observed dir h q) (fence : DecisionFence dir h q later ⟨h.key, h.dispatch⟩ s occupied i j)
    (action : IO (Output × Option String)) :
    let result := later.runRetaining ⟨h.key, h.dispatch⟩ action s
    (∃ e t, result = .error e t) ∨ ∃ t, result = .ok none t := (seen.fences fence action).outcome
/-- Retiring a consumed permission cannot turn a missing physical observation
into confirmation. The exact response and final state come directly from the
boundary, before any journal write or local phase change. -/
public theorem unconfirmed {a b c : World} (route : worker.RetirementRoute launches journal adapter)
    (active : worker.ConfirmationRead h s v .active)
    (claim : journal.read h.key h.dispatch v = .ok (some ⟨adapter.identity h, none⟩) a)
    (retired : launches.retire h.key h.dispatch a = .ok .claimed b)
    (silent : adapter.quiesce (adapter.identity h) h b = .ok none c) :
    worker.confirmQuiescence h s = .ok (some .active) c := by
  obtain ⟨u, row, checked, observed, phase⟩ := active
  have hrec : (worker.recordManagedQuiescence h journal adapter).run v = .ok none c := by
    unfold Worker.recordManagedQuiescence Worker.managedPermission
    let obind := fun {α β : Type} (x : OptionT IO α) (k : α → OptionT IO β) s => congrFun (Hydra.WP.OptionT.run_bind x k) s
    rw [obind, EIO.bind_of_ok _ (by simp only [route.1]; exact EIO.pure_eq _ _)]; dsimp only
    rw [obind, EIO.bind_of_ok _ (by dsimp only [OptionT.run, OptionT.mk]; rw [EIO.bind_of_ok _ claim]; simp [Option.filter]; exact EIO.pure_eq _ _)]
    simp only [Option.isNone_none, ↓reduceIte]
    rw [obind, EIO.bind_of_ok _ (OptionT.lift_some_iff.mpr retired)]; dsimp only
    rw [obind, EIO.bind_of_ok _ (by simp only [guard]; exact EIO.pure_eq _ _)]; dsimp only
    rw [obind]; dsimp only [OptionT.run, OptionT.mk]; rw [EIO.bind_of_ok _ silent]; exact EIO.pure_eq none c
  rw [Worker.confirmQuiescence, EIO.bind_of_ok _ checked,
    EIO.bind_of_ok _ ((EIO.lift_BaseIO_eq _ u).trans (by rw [observed])), route.2]
  dsimp only; rw [Worker.confirmManaged, phase, ite_eq_right (by simp), EIO.bind_of_ok _ hrec]; exact EIO.pure_eq _ c
/-- From an active replacement with no retained receipt, confirmation
requires a fresh observation of this grant and a successful journal write.
The protected decision excludes an original executor still waiting to enter.
The earlier work of an admitted executor requires a truthful join. -/
public theorem confirmed_active {config : Configuration} {resolve : String → IO NixSelection}
    {protect : Bool} {a b u : World} (opened : openExecution config resolve protect a = .ok adapter b)
    (route : worker.RetirementRoute launches journal adapter) (active : worker.ConfirmationRead h s v .active)
    (claim : journal.read h.key h.dispatch v = .ok (some ⟨adapter.identity h, none⟩) u)
    (ok : worker.confirmQuiescence h s = .ok (some .quiescent) t) :
    ∃ x q y z dir, launches.retire h.key h.dispatch u = .ok .claimed x ∧
      adapter.quiesce (adapter.identity h) h x = .ok (some q) y ∧
      q.identity = adapter.identity h ∧ journal.recordQuiet h.key h.dispatch q y = .ok true z ∧ Observed dir h q ∧
      ∀ (later : Boundary) (w : World) occupied i j, DecisionFence dir h q later ⟨h.key, h.dispatch⟩ w occupied i j →
        ∀ {Output : Type} (action : IO (Output × Option String)),
          Refused later ⟨h.key, h.dispatch⟩ w (later.runRetaining ⟨h.key, h.dispatch⟩ action w) := by
  obtain ⟨w, phase, ⟨a', row', checked, observed, state⟩, quiet⟩ := route.confirmed ok
  obtain ⟨a, row, verified, sample, state'⟩ := active
  rw [verified] at checked; cases checked; rw [sample] at observed; cases observed; subst phase; rw [state'] at quiet
  obtain ⟨_, _, got, _, saved | ⟨_, x, q, y, z, retired, callback, same, recorded⟩⟩ := quiet.resolve_left (by decide)
  · rw [claim] at got; cases got; cases saved
  · rw [claim] at got; cases got; obtain ⟨dir, _, _, _, _, seen⟩ := observed_of_open opened callback
    exact ⟨x, q, y, z, dir, retired, callback, same, recorded, seen, fun _ _ _ _ _ fence _ action => seen.fences fence action⟩
end
end
/-- Invoke the configured service manager in wait mode for the whole group. -/
@[expose] public def buildService (manager helper : System.FilePath) (unit : String)
    (arguments : Array String) : IO.Process.SpawnArgs where
  cmd := manager.toString
  args := #["--quiet", "--wait", "--pipe", "--collect", "--property=Type=exec", s!"--unit={unit}",
    "--property=ExitType=cgroup", "--property=KillMode=control-group", "--property=ProtectControlGroups=yes",
    "--property=PrivateNetwork=yes", "--property=NoNewPrivileges=yes",
    "--property=InaccessiblePaths=-/nix/var/nix/daemon-socket -/run/dbus/system_bus_socket",
    "--property=UnsetEnvironment=PGPASSWORD NIX_CONFIG NIX_REMOTE NIX_STORE_DIR NIX_STATE_DIR NIX_USER_CONF_FILES NIX_CONF_DIR AWS_ACCESS_KEY_ID AWS_SECRET_ACCESS_KEY AWS_SESSION_TOKEN AWS_SHARED_CREDENTIALS_FILE AWS_CONFIG_FILE AWS_PROFILE AWS_DEFAULT_PROFILE AWS_CONTAINER_CREDENTIALS_FULL_URI AWS_CONTAINER_AUTHORIZATION_TOKEN_FILE AWS_WEB_IDENTITY_TOKEN_FILE AWS_ROLE_ARN",
    "--", helper.toString] ++ arguments
  env := #[("PGPASSWORD", none)]
/-- The companion executable in packaged builds, the worker otherwise. -/
public def buildProgram (config : ExecutionConfig Ledger) : System.FilePath := packagedBuildHelper.getD config.worker
/-- The selected helper mode, executable, service unit, installable and optional root. -/
@[expose] public def buildArguments (nix : System.FilePath) (unit installable : String)
    (mode : BuildMode) (outLink : Option System.FilePath) : Array String :=
  let helper := match mode, outLink with
    | .standard, none => "--run-managed-nix-build" | .floating, none => "--run-managed-nix-ca-build"
    | .standard, some _ => "--run-managed-nix-rooted-build" | .floating, some _ => "--run-managed-nix-rooted-ca-build"
  #[helper, nix.toString, unit, installable] ++ (outLink.map (#[·.toString])).getD #[]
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
    (mode : BuildMode) (link : Option System.FilePath) (observed : CommandExit) (s t : World)
    (manager : ProcessManager := .systemd) : Prop :=
  let args := buildArguments config.nix unit installable mode link
  ∃ output, buildHelper? args.toList = some (buildCommand config.nix unit installable mode link) ∧
    IO.Process.output (managedBuild manager config.systemdRun (buildProgram config) unit args) none s = .ok output t ∧
    output.exitCode = 0 ∧ (Json.parse output.stdout >>= fromJson?) = .ok observed ∧
    observed.unit = unit ∧ observed.exitCode < UInt32.size
/-- The local Nix child requested by the helper, including all routing and
isolation options. Its environment comes from the helper process. -/
@[expose] public def localBuild (nix : System.FilePath) (installable : String)
    (mode : BuildMode) (link : Option System.FilePath) : IO.Process.SpawnArgs where
  cmd := nix.toString
  args := #["--store", "local", "--option", "experimental-features",
    if mode == .floating then "nix-command ca-derivations" else "nix-command",
    "--option", "plugin-files", "", "--option", "builders", "", "--option", "substitute", "false",
    "--option", "substituters", "", "--option", "sandbox", "true", "--option", "sandbox-fallback", "false",
    "--option", "sandbox-paths", "", "--option", "extra-sandbox-paths", "",
    "--option", "allowed-impure-host-deps", "", "--option", "pre-build-hook", "",
    "--option", "post-build-hook", "", "--option", "diff-hook", "",
    "--option", "use-cgroups", "false", "--option", "build-users-group", "nixbld", "build"] ++
    (match link with | none => #["--no-link"] | some path => #["--out-link", path.toString]) ++ #["--json", "--", installable]
/-- A returned helper report gives the child status and stdout, even on
failure. Neither observation counts descendants or fences delayed starts. -/
public theorem buildCommand_child {nix : System.FilePath} {unit installable : String}
    {mode : BuildMode} {link : Option System.FilePath} {observed : CommandExit} {s t : World}
    (run : buildCommand nix unit installable mode link s = .ok observed t) :
    nix.isAbsolute ∧ (∀ path ∈ link, path.isAbsolute) ∧ ∃ child,
      IO.Process.output (localBuild nix installable mode link) none s = .ok child t ∧
      observed = ⟨unit, child.exitCode.toNat, child.stdout⟩ := by
  (apply Triple.of_ok run; unfold buildCommand; vcgen) <;> simp_all <;>
    exact ⟨_, by cases mode <;> simpa [localBuild, buildOptions] using ‹IO.Process.output _ _ _ = _›, ‹_ = observed›.symm⟩
/-- The deployment links a manager interval to the actual selected helper
invocation that supplied its decoded result. Keep that link through the
child call. Changing only the service name leaves the child command unchanged. -/
public theorem ManagerReply.child {config : ExecutionConfig Ledger} {unit installable : String}
    {mode : BuildMode} {link : Option System.FilePath} {observed : CommandExit} {s t : World}
    (manager : ManagerReply config unit installable mode link observed s t)
    (linked : IO.Process.SpawnArgs → CommandExit → World → World → World → World → Prop)
    (supplies : let args := buildArguments config.nix unit installable mode link
      ∀ output, IO.Process.output (buildService config.systemdRun (buildProgram config) unit args)
        none s = .ok output t → output.exitCode = 0 → (Json.parse output.stdout >>= fromJson?) = .ok observed →
        ∃ a b action, linked (buildService config.systemdRun (buildProgram config) unit args)
          observed s t a b ∧ buildHelper? args.toList = some action ∧ action a = .ok observed b) :
    let args := buildArguments config.nix unit installable mode link
    ∃ a b child, linked (buildService config.systemdRun (buildProgram config) unit args) observed s t a b ∧
      IO.Process.output (localBuild config.nix installable mode link) none a = .ok child b ∧
      observed = ⟨unit, child.exitCode.toNat, child.stdout⟩ := by
  obtain ⟨output, selected, run, zero, decoded, _⟩ := manager
  obtain ⟨a, b, action, paired, chosen, returned⟩ := supplies output run zero decoded
  cases selected ▸ chosen; obtain ⟨child, call, result⟩ := (buildCommand_child returned).2.2; exact ⟨a, b, child, paired, call, result⟩
public theorem manager_reply {manager : ProcessManager} {config : ExecutionConfig Ledger}
    {identity : Recovery.ExecutionIdentity} {installable : String} {mode : BuildMode}
    {link : Option System.FilePath} {observed : CommandExit} {s t : World}
    (ok : config.joinBuild identity installable mode link manager s = .ok observed t) :
    ManagerReply config (buildUnitName identity) installable mode link observed s t manager := by
  (apply Triple.of_ok ok; unfold ExecutionConfig.joinBuild ExecutionConfig.runService; vcgen); simp_all
  refine ⟨_, ?_, by cases manager <;> exact ‹_›, ‹_›, ‹_›, by assumption⟩
  cases mode <;> cases link <;> simp [buildArguments, buildHelper?]
private def handed [FromJson Ledger] (json : Json) (handoff : Handoff Ledger) : Prop :=
  (fromJson? json = .ok handoff) ∨ ∃ rooted : ProtectedHandoff Ledger, fromJson? json = .ok rooted ∧ rooted.handoff = handoff
/-- Bind the service request to the configuration and complete dispatch
decoded at entry, including the protected output variant. -/
public def ServiceInput (request : String) (config : Configuration) (scope : String) (binding : Binding) : Prop :=
  ∃ json handoff, Json.parse request = .ok json ∧ handed json handoff ∧
    handoff.configuration = config ∧ handoff.scope = scope ∧ binding = ⟨handoff.handle.key, handoff.handle.dispatch⟩
/-- The filesystem operation at the end of a successful detached execution.
The transcript in this version-two record carries the very report returned
to the caller. Preservation and replay require a protected directory. -/
public def JoinedWrite (dir : Boundary) (binding : Binding) (report : String) (rooted : Bool) (t : World) : Prop :=
  ∃ path a b c work derivation, dir.decisionFile binding a = .ok path b ∧
    let transcript : Transcript := ⟨work, derivation, report⟩
    let record : JoinedRecord := ⟨2, dir.name, binding.admission, some (transcript.encode rooted)⟩
    writeRecord (path.withExtension "quiescence") (toJson record).compress c = .ok () t
/-- The local entry point cannot attest a remote claim. -/
public def noReader : RemoteReader := fun _ _ _ _ _ _ _ => throw (IO.userError "missing managed launch authority client")
/-- An observation by the configured detached executor. A retained claim
can already carry quiescence. It need not confer permission to start. -/
public def ClaimRead (ledger : LaunchLedger) (binding : Binding)
    (origin : Option (String × String)) (claim : Recovery.ManagedPermission) (s t : World)
    (remote : RemoteReader := noReader) (rooted : Bool := false) : Prop :=
  ledger.observeWithReader ⟨binding.key, binding.dispatch⟩ origin remote rooted s = .ok (.observed (some claim)) t
/-- SQLite uses the existing pinned lookup even for a delayed handoff. -/
public theorem ClaimRead.sqlite {executable database binding origin claim s t remote rooted}
    (read : ClaimRead (.sqlite executable database) binding origin claim s t remote rooted) :
    ∃ u, (LaunchLedger.sqlite executable database).readClaim ⟨binding.key, binding.dispatch⟩ origin u = .ok (some claim) t := by
  unfold ClaimRead LaunchLedger.observeWithReader LaunchLedger.observeClaim at read
  simp only [LaunchLedger.routedObservation?] at read; (apply Triple.of_ok read; clear read; vcgen)
  cases ClaimObservation.observed.inj ‹ClaimObservation.observed _ = _›; subst_vars; exact ⟨_, ‹_›⟩
/-- A remote observation checks the exact history, claimant and protection
mode and calls the supplied reader with this dispatch and configured route. -/
public theorem ClaimRead.remote {history scope claimant host port timeoutMs binding origin claim s t remote rooted}
    (read : ClaimRead (.remoteNamed history scope claimant host port timeoutMs) binding origin claim s t remote rooted) :
    origin = some ("hydra_resource_reserved", history) ∧ binding.dispatch.claimant = claimant ∧
      rooted = true ∧ ∃ u, remote history scope claimant host port timeoutMs ⟨binding.key, binding.dispatch⟩ u = .ok (some claim) t := by
  (apply Triple.of_ok read; clear read; unfold LaunchLedger.observeWithReader observeNamed; vcgen) <;>
    simp only [Bool.and_eq_true, beq_iff_eq] at *
  · exact (by assumption : (origin = _ ∧ _) ∧ _).1.1
  · exact (by assumption : (_ ∧ binding.dispatch.claimant = _) ∧ _).1.2
  · exact (by assumption : (_ ∧ _) ∧ rooted = true).2
  · obtain ⟨rfl⟩ := ClaimObservation.observed.inj ‹ClaimObservation.observed _ = _›; subst ‹_ = t›; exact ⟨_, ‹_›⟩
/-- Publish the exact binding at the resolved decision path and return
from the staging cleanup before beginning the selected action. -/
public def PublishedDecision (dir : Boundary) (grant : Binding) (path : System.FilePath) (k d : World) : Prop :=
  dir.decide path grant.admission.toUTF8 k = .ok true d
/-- The winning publication returns after staging cleanup. Its continuation
checks a derivation, reserves the output root when requested and hands that
same root and the observed mode to the manager at state `u`. -/
public def BuildEntry (config : ExecutionConfig Ledger) (mode : BuildMode)
    (link : Option System.FilePath) (u : World) (dir : Boundary) (binding : Binding)
    (path : System.FilePath) (k : World) : Prop :=
  ∃ (selected : ExecutionAuthority.NixSelection)
    (request : Evaluator.DerivationEvidence.Request selected.storeDir selected.job selected.output)
    (captured : ObservedDerivation selected.target request) (store : Option System.FilePath) (d r : World),
    PublishedDecision dir binding path k d ∧
    (liftM (Agent.observeDerivation config.nix selected.target request).toBaseIO : IO (Except IO.Error _)) d = .ok (.ok captured) r ∧
    mode = .ofDeclaration captured.observation.declaration ∧
    (store.mapM fun _ => OutputRoot.reserve config.directory (dir.identity binding)) r = .ok link u
/-- A completed admission published these exact bytes by exclusive link.
The link can precede the return of the decision's staging cleanup. -/
public theorem BuildEntry.linked {config : ExecutionConfig Ledger} {mode link u dir grant path k}
    (entry : BuildEntry config mode link u dir grant path k) : Linked dir grant path k :=
  let ⟨_, _, _, _, _, _, won, _⟩ := entry; linked_of_decide won
/-- In a rooted invocation the derivation observation is followed by the
actual reservation for this execution. Its return state is the manager's
input state in the ordered entry theorem. -/
public theorem BuildEntry.rooted {config : ExecutionConfig Ledger} {mode root u dir grant path k}
    (entry : BuildEntry config mode (some root) u dir grant path k) :
    ∃ (selected : ExecutionAuthority.NixSelection)
      (request : Evaluator.DerivationEvidence.Request selected.storeDir selected.job selected.output)
      (captured : ObservedDerivation selected.target request) (d r : World),
      PublishedDecision dir grant path k d ∧
      (liftM (Agent.observeDerivation config.nix selected.target request).toBaseIO : IO (Except IO.Error _)) d = .ok (.ok captured) r ∧
      mode = .ofDeclaration captured.observation.declaration ∧ OutputRoot.reserve config.directory (dir.identity grant) r = .ok root u := by
  obtain ⟨selected, request, captured, store, d, r, won, observed, same, link⟩ := entry
  cases store with
  | none => cases (EIO.pure_ok link).1
  | some _ =>
    obtain ⟨_, _, reserved, done⟩ := EIO.bind_ok link; obtain ⟨hdone, rfl⟩ := EIO.pure_ok done; cases hdone
    exact ⟨selected, request, captured, d, r, won, observed, same, reserved⟩
/-- A physical interpretation of this decision link at a linearization
cut. The deployment identifies the target even if the two clients see
different paths. `occupied` describes the shared namespace just before
and just after the atomic operation. -/
public def LinkEffect {Slot : Type} (occupied : Nat → Slot → Prop) (resolve : System.FilePath → Slot)
    (cut : Nat) (dir : Boundary) (grant : Binding) (path : System.FilePath) (k : World) : Prop :=
  Linked dir grant path k → ¬occupied cut (resolve path) ∧ occupied (cut + 1) (resolve path)
/-- Two distinct admissions of the same dispatch must have used distinct
physical targets if their successful link operations were serialized and
the name stayed occupied through the other cut. This concerns the link
operations even when the two manager calls overlap. Copied directories
can share scope and ledger bytes while resolving to different slots. -/
public theorem BuildEntry.distinct_targets {Slot : Type}
    {left right : ExecutionConfig Ledger} {mode mode' link link' u u' dir dir' grant path path' k k'}
    (first : BuildEntry left mode link u dir grant path k) (second : BuildEntry right mode' link' u' dir' grant path' k')
    {occupied : Nat → Slot → Prop} {a b : System.FilePath → Slot} {i j : Nat}
    (separate : i ≠ j) (firstCut : LinkEffect occupied a i dir grant path k)
    (secondCut : LinkEffect occupied b j dir' grant path' k')
    (retained : ∀ x m n, min i j < m → m ≤ n → n ≤ max i j → occupied m x → occupied n x) : a path ≠ b path' := by
  obtain ⟨_, filled⟩ := firstCut first.linked; obtain ⟨empty', _⟩ := secondCut second.linked; intro shared
  rcases Nat.lt_or_gt_of_ne separate with lt | gt
  · exact empty' (shared ▸ retained _ (i + 1) j (by omega) lt (by omega) filled)
  · exact (firstCut first.linked).1 (shared.symm ▸ retained _ (j + 1) i (by omega) gt (by omega) (secondCut second.linked).2)
private def ClaimedJoinUsing [FromJson Ledger] (request : String) (config : ExecutionConfig Ledger)
    (dir : Boundary) (binding : Binding) (report : String) (rooted : Bool) (b t : World)
    (ops : LedgerOperations Ledger) (entry : Boundary → Binding → System.FilePath → World → Prop := Linked) : Prop :=
  ∃ json handoff origin claim path c e g k w derivation,
    Json.parse request = .ok json ∧ handed json handoff ∧ handoff.configuration = config ∧ handoff.scope = dir.name ∧
    handoff.origin = origin ∧ binding = ⟨handoff.handle.key, handoff.handle.dispatch⟩ ∧ dir.requireLedger origin b = .ok () c ∧
    ops.observe config.launches ⟨binding.key, binding.dispatch⟩ origin rooted e = .ok (.observed (some claim)) g ∧
    claim.identity = dir.identity binding ∧ DecisionTarget dir binding g path k ∧ entry dir binding path k ∧
    let transcript : Transcript := ⟨handoff.work, derivation, report⟩
    let record : JoinedRecord := ⟨2, dir.name, binding.admission, some (transcript.encode rooted)⟩
    writeRecord (path.withExtension "quiescence") (toJson record).compress w = .ok () t
/-- Specialize the managed join to the configured recovery provider. -/
public def ClaimedJoin (request : String) (config : Configuration) (dir : Boundary)
    (binding : Binding) (report : String) (rooted : Bool) (b t : World) (remote : RemoteReader := noReader) : Prop :=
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
  obtain ⟨_, _, origin, claim, path, c, e, g, k, _, _, _, _, _, _, _, _, pinned, obs, id, tgt, adm, _⟩ := joined
  refine ⟨origin, claim, path, c, e, g, k, pinned, obs, id, tgt, adm, fun _ _ _ _ _ ⟨_, prev, seen⟩ fence =>
    fence.exclusive path k tgt adm (fence.retained prev path k seen tgt fence.ordered (fence.read prev seen))⟩
private theorem ClaimedJoinUsing.mono [FromJson Ledger] {request : String} {config : ExecutionConfig Ledger}
    {dir : Boundary} {binding : Binding} {report : String} {rooted : Bool} {b t : World}
    {ops : LedgerOperations Ledger} {e₁ e₂ : Boundary → Binding → System.FilePath → World → Prop}
    (imp : ∀ {d g p w}, e₁ d g p w → e₂ d g p w)
    (h : ClaimedJoinUsing request config dir binding report rooted b t ops e₁) :
    ClaimedJoinUsing request config dir binding report rooted b t ops e₂ :=
  let ⟨j, ho, o, cl, p, c, e, g, k, w, drv, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h
  ⟨j, ho, o, cl, p, c, e, g, k, w, drv, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, imp a11, a12⟩
private theorem runRetaining_ok {Output : Type} {dir : Boundary} {binding : Binding}
    {action : IO (Output × Option String)} {res : Output} {s t : World}
    (ok : dir.runRetaining binding action s = .ok (some res) t) :
    ∃ path k d v retained w, DecisionTarget dir binding s path k ∧ dir.decide path binding.admission.toUTF8 k = .ok true d ∧
      action d = .ok (res, retained) v ∧ (discard (dir.decisionFile binding) : IO Unit) v = .ok () w ∧
      writeRecord (path.withExtension "quiescence") (toJson (⟨2, dir.name, binding.admission, retained⟩ : JoinedRecord)).compress w = .ok () t := by
  (apply Triple.of_ok ok; unfold Boundary.runRetaining; vcgen) <;> simp_all
  subst_vars; exact ⟨_, _, ‹_›, _, ‹_›, _, _, ‹_›, _, EIO.discard_ok_iff.mpr ⟨_, ‹_›⟩, ‹_›⟩
private theorem interpret_ok {claim : Recovery.ManagedPermission}
    {config : ExecutionConfig Ledger} {selected : ExecutionAuthority.NixSelection}
    {handoff : Handoff Ledger} {capturedJson report : String} {outLink : Option System.FilePath}
    {observed : CommandExit} {retained : Option String} {r s : World}
    (ok : (match Agent.interpretRealization selected.target selected.storeDir selected.job selected.output
        capturedJson observed.report with
      | .error why => pure (Except.error (IO.userError why), none)
      | .ok bundle => do
        if outLink.isSome then
          let #[(name, path)] := bundle.outputs | throw (IO.userError "expected a single protected output")
          OutputRoot.check config.directory claim.identity name path selected.target
        let transcript : Transcript := ⟨handoff.work, capturedJson, observed.report⟩
        return (.ok observed.report, some (transcript.encode outLink.isSome)) :
        IO (Except IO.Error String × Option String)) r = .ok (.ok report, retained) s) :
    observed.report = report ∧ retained = some (Transcript.encode ⟨handoff.work, capturedJson, report⟩ outLink.isSome) := by
  generalize Agent.interpretRealization _ _ _ _ _ _ = answer at ok
  rcases answer with _ | ⟨_, _, _, _, ⟨_ | ⟨⟨name, path⟩, _ | _⟩⟩⟩ <;> try cases (EIO.pure_ok ok).1
  all_goals
    cases enabled : outLink.isSome <;> rw [enabled] at ok
    · obtain ⟨hrep, hret⟩ := Prod.mk.inj (EIO.pure_ok ok).1; cases Except.ok.inj hrep; exact ⟨rfl, hret.symm⟩
    · first | exact (EIO.throw_bind_ok_absurd ok).elim |
        (obtain ⟨_, _, _, done⟩ := EIO.bind_ok ok; obtain ⟨hrep, hret⟩ := Prod.mk.inj (EIO.pure_ok done).1; cases Except.ok.inj hrep; exact ⟨rfl, hret.symm⟩)

private theorem completed_admission_using [FromJson Ledger] [ToJson Ledger]
    {request report : String} {s t : World} {ops : LedgerOperations Ledger} {manager : ProcessManager}
    (ok : executeWith request ops manager s = .ok (.completed report) t) :
    ∃ config scope binding installable mode, ∃ link : Option System.FilePath,
    ∃ observed u v a b, ∃ dir : Boundary,
      Boundary.reopen config.directory a = .ok dir b ∧ dir.name = scope ∧
      ClaimedJoinUsing request config dir binding report link.isSome b t ops (BuildEntry config mode link u) ∧
      ManagerReply config (buildUnitName ⟨scope, binding.occurrence⟩) installable mode link observed u v manager ∧
      observed.exitCode = 0 ∧ observed.report = report := by
  unfold executeWith at ok; obtain ⟨json, _, parsed, ok⟩ := EIO.bind_ok ok; split at ok
  case' isTrue =>
    obtain ⟨h, _, read, ok⟩ := EIO.bind_ok ok; split at ok; case isFalse => exact (EIO.throw_bind_ok_absurd ok).elim
    obtain ⟨_, _, fwd, ok⟩ := EIO.bind_ok ok; obtain ⟨rfl, rfl⟩ := EIO.pure_ok fwd
    let nixStore := some h.nixStore; let handoff := h.handoff; have raw : handed json h.handoff := .inr ⟨h, (IO.ofExcept_ok read).1, rfl⟩
  case' isFalse =>
    obtain ⟨h, _, read, ok⟩ := EIO.bind_ok ok; obtain ⟨_, _, fwd, ok⟩ := EIO.bind_ok ok; obtain ⟨rfl, rfl⟩ := EIO.pure_ok fwd
    let nixStore : Option System.FilePath := none; let handoff := h; have raw : handed json h := .inl (IO.ofExcept_ok read).1
  all_goals
    obtain ⟨_, _, _, ok⟩ := EIO.bind_ok ok; obtain ⟨boundary, _, reopened, ok⟩ := EIO.bind_ok ok
    split at ok; case isFalse => exact (EIO.throw_bind_ok_absurd ok).elim
    rename_i sameScope; obtain ⟨⟨⟩, _, pinned, ok⟩ := EIO.bind_ok ok; dsimp +zetaDelta only at ok
    split at ok; case isFalse => exact (EIO.throw_bind_ok_absurd ok).elim
    obtain ⟨_, _, _, ok⟩ := EIO.bind_ok ok; split at ok; case isFalse => exact (EIO.throw_bind_ok_absurd ok).elim
    obtain ⟨_, _, _, ok⟩ := EIO.bind_ok ok; obtain ⟨_, _, _, ok⟩ := EIO.bind_ok ok; obtain ⟨claim, _, observedClaim, ok⟩ := EIO.bind_ok ok
    split at ok; case h_2 => cases (EIO.pure_ok ok).1
    split at ok; case h_2 => exact (EIO.throw_ok_absurd ok).elim
    split at ok; case isFalse => exact (EIO.throw_bind_ok_absurd ok).elim
    rename_i matched; obtain ⟨_ | result, _, action, ok⟩ := EIO.bind_ok ok; · exact (EIO.throw_ok_absurd ok).elim
    obtain ⟨text, _, returned, ok⟩ := EIO.bind_ok ok; obtain ⟨htext, rfl⟩ := EIO.pure_ok ok; cases htext
    obtain ⟨rfl, rfl⟩ := IO.ofExcept_ok returned
    obtain ⟨path, k, d, retained, v', _, decisionRead, admitted, actionOk, _, written2⟩ := runRetaining_ok action
    obtain ⟨_ | captured, r, capturedAt, actionOk⟩ := EIO.bind_ok actionOk; · cases (EIO.pure_ok actionOk).1
    obtain ⟨outLink, u, linkRead, actionOk⟩ := EIO.bind_ok actionOk; obtain ⟨observed, v'', joined, actionOk⟩ := EIO.bind_ok actionOk
    split at actionOk; · cases (EIO.pure_ok actionOk).1
    rename_i zero
    have linkMode : outLink.isSome = nixStore.isSome := by
      first | (obtain ⟨_, _, _, d⟩ := EIO.bind_ok linkRead; exact (EIO.pure_ok d).1 ▸ rfl) | exact (EIO.pure_ok linkRead).1 ▸ rfl
    obtain ⟨hrep, rfl⟩ := interpret_ok actionOk; subst hrep
    exact ⟨_, _, ⟨handoff.handle.key, handoff.handle.dispatch⟩, _, _, outLink, observed, u, v'', _, _,
      boundary, reopened, eq_of_beq sameScope,
      ⟨json, handoff, _, _, path, _, _, _, k, _, captured.json, (IO.ofExcept_ok parsed).1, raw,
        rfl, (eq_of_beq sameScope).symm, rfl, rfl, pinned, linkMode ▸ observedClaim, matched, decisionRead,
        ⟨handoff.work.selection (nixStore.getD handoff.configuration.nix), _, captured, nixStore, _, _, admitted,
          capturedAt, rfl, matched ▸ linkRead⟩, by simpa [handoff] using written2⟩, manager_reply joined, by simpa using zero, rfl⟩

/-- The configured detached provider is a specialization of the common
admission and join path. -/
public theorem completed_admission_with_reader {request report : String} {s t : World} {remote : RemoteReader}
    (ok : executeWithReader request remote s = .ok (.completed report) t) :
    ∃ config scope binding installable mode, ∃ link : Option System.FilePath, ∃ observed u v a b, ∃ dir : Boundary,
      Boundary.reopen config.directory a = .ok dir b ∧ dir.name = scope ∧
      ClaimedJoin request config dir binding report link.isSome b t remote ∧
      let unit := buildUnitName ⟨scope, binding.occurrence⟩
      ManagerReply config unit installable mode link observed u v ∧ observed.exitCode = 0 ∧ observed.report = report := by
  obtain ⟨c, sc, b, i, m, l, o, u, v, a', b', d, r, s, tr, rep, z, eq⟩ := completed_admission_using (ops := ledgerOperations remote) ok
  exact ⟨c, sc, b, i, m, l, o, u, v, a', b', d, r, s, ClaimedJoinUsing.mono (fun e => e.linked) tr, rep, z, eq⟩
/-- Without a remote reader the same admission check still applies. -/
public theorem completed_admission {request report : String} {s t : World}
    (ok : execute request s = .ok (.completed report) t) :
    ∃ config scope binding installable mode, ∃ link : Option System.FilePath, ∃ observed u v a b, ∃ dir : Boundary,
      Boundary.reopen config.directory a = .ok dir b ∧ dir.name = scope ∧
      ClaimedJoin request config dir binding report link.isSome b t ∧
      let unit := buildUnitName ⟨scope, binding.occurrence⟩
      ManagerReply config unit installable mode link observed u v ∧ observed.exitCode = 0 ∧ observed.report = report :=
  completed_admission_with_reader (remote := noReader) ok
/-- A completed detached execution received this exact report from a
successful manager command for the unit derived from the request and
wrote a matching joined transcript under the reopened boundary. -/
public theorem completed_service {request report : String} {s t : World}
    (ok : execute request s = .ok (.completed report) t) :
    ∃ config scope binding installable mode, ∃ link : Option System.FilePath, ∃ observed u v a b, ∃ dir : Boundary,
      ServiceInput request config scope binding ∧ Boundary.reopen config.directory a = .ok dir b ∧
      dir.name = scope ∧ JoinedWrite dir binding report link.isSome t ∧
      let unit := buildUnitName ⟨scope, binding.occurrence⟩
      ManagerReply config unit installable mode link observed u v ∧ observed.exitCode = 0 ∧ observed.report = report := by
  obtain ⟨c, sc, b, i, m, l, o, u, v, a, b', d, r, s, joined, rep⟩ := completed_admission ok
  obtain ⟨json, handoff, _, _, path, _, _, g, k, w, drv, parsed, handedJson, cfgEq, scEq, _, bindEq, _, _, _, tgt, _, written⟩ := joined
  exact ⟨c, sc, b, i, m, l, o, u, v, a, b', d, ⟨json, handoff, parsed, handedJson, cfgEq, scEq.trans s, bindEq⟩,
    r, s, ⟨path, g, k, w, handoff.work, drv, tgt, written⟩, rep⟩
/-- Matching the reported unit alone cannot identify the full dispatch.
These bindings disagree on operation, claimant and descriptor
while naming the same occurrence in any one scope. -/
public theorem same_unit (scope : String) :
    let left : Binding := ⟨⟨1, 2⟩, ⟨3, 4, 5, "a"⟩⟩
    let right : Binding := ⟨⟨1, 2⟩, ⟨66, 55, 5, "b"⟩⟩
    left.dispatch.operation ≠ right.dispatch.operation ∧ left.dispatch.claimant ≠ right.dispatch.claimant ∧
    left.dispatch.descriptor ≠ right.dispatch.descriptor ∧
    buildUnitName ⟨scope, left.occurrence⟩ = buildUnitName ⟨scope, right.occurrence⟩ := ⟨by decide, by decide, by decide, rfl⟩
/-- The detached executor returned directly from a pending claim read.
The handoff was decoded and its origin checked at the reopened boundary. -/
public def PendingRoute (request : String) (config : Configuration) (dir : Boundary)
    (grant : Binding) (remote : RemoteReader) (t : World) : Prop :=
  ∃ json handoff rooted a b c e,
    Json.parse request = .ok json ∧ handed json handoff ∧ handoff.configuration = config ∧
    handoff.scope = dir.name ∧ grant = ⟨handoff.handle.key, handoff.handle.dispatch⟩ ∧
    Boundary.reopen config.directory a = .ok dir b ∧ dir.requireLedger handoff.origin b = .ok () c ∧
    config.launches.observeWithReader ⟨grant.key, grant.dispatch⟩ handoff.origin remote rooted e = .ok .routeStillPending t
/-- The retry result is upstream of the local gate. A manager error
after entry cannot produce this disposition. -/
public theorem retry_before_entry {request : String} {s t : World} {remote : RemoteReader}
    (ok : executeWithReader request remote s = .ok .retryPendingRoute t) :
    ∃ config dir grant, PendingRoute request config dir grant remote t := by
  apply Triple.of_ok ok; unfold executeWithReader executeWith ledgerOperations; vcgen
  all_goals try contradiction
  all_goals subst_vars
  all_goals cases ‹ClaimObservation›
  all_goals simp_all
  all_goals refine ⟨_, _, _, _, _, _, _, _, _, _, ‹Json.parse _ = .ok _›, ?_, rfl,
    ‹Boundary.name _ = _›.symm, rfl, ‹Boundary.reopen _ _ = .ok _ _›,
    ‹Boundary.requireLedger _ _ _ = .ok () _›, ‹LaunchLedger.observeWithReader _ _ _ _ _ _ = .ok _ _›⟩
  · exact .inr ⟨‹ProtectedHandoff _›, ‹fromJson? _ = .ok _›, rfl⟩
  · exact .inl ‹fromJson? _ = .ok _›
/-- A pending reply requires a routed ledger. The injected remote reader,
ordinary SQLite and fixed PostgreSQL readers cannot request a retry. -/
public theorem PendingRoute.routed {request config dir grant remote t}
    (pending : PendingRoute request config dir grant remote t) :
    (match config.launches with
      | .postgresRouted .. | .postgresRoutedAuthority .. | .postgresEvidenceRouted .. => True | _ => False) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, read⟩ := pending
  generalize config.launches = ledger at read ⊢; cases ledger <;> try trivial
  all_goals
    unfold LaunchLedger.observeWithReader observeNamed LaunchLedger.observeClaim at read
    simp only [LaunchLedger.routedObservation?] at read; (apply Triple.of_ok read; vcgen); simp_all
section
variable {dir : Boundary} {grant : Binding} {s u t : World} {path : System.FilePath}
/-- Admission ends at the real input world of the action. -/
public def Entered (dir : Boundary) (grant : Binding) (path : System.FilePath) (s u : World) : Prop :=
  ∃ k, DecisionTarget dir grant s path k ∧ dir.decide path grant.admission.toUTF8 k = .ok true u
/-- An IO exception from the action propagates at that same world. The
successful admission link remains the last decision made by this wrapper.
The action itself must be isolated from the protected record namespace. -/
public theorem Entered.interrupted {Output : Type} {action : IO (Output × Option String)}
    {error : IO.Error} (entry : Entered dir grant path s u) (failed : action u = .error error t) :
    (∃ k, DecisionTarget dir grant s path k ∧ Linked dir grant path k) ∧ dir.runRetaining grant action s = .error error t := by
  obtain ⟨k, found, won⟩ := entry; refine ⟨⟨k, found, linked_of_decide won⟩, ?_⟩
  (apply Triple.error_of; unfold Boundary.runRetaining; dsimp only; vcgen) <;> simp_all [DecisionTarget]
/-- Validate the decision namespace again and publish the version-two
record with exactly the bytes supplied by the joined action. -/
public def JoinRecorded (dir : Boundary) (grant : Binding) (path : System.FilePath)
    (retained : Option String) (v t : World) : Prop :=
  ∃ w, (discard (dir.decisionFile grant) : IO Unit) v = .ok () w ∧
    let record : JoinedRecord := ⟨2, dir.name, grant.admission, retained⟩
    writeRecord (path.withExtension "quiescence") (toJson record).compress w = .ok () t
/-- A returned failure value takes the same join path as success. This
is an exact criterion at the same final world and retained bytes. -/
public theorem Entered.returned {action : IO (Except IO.Error String × Option String)}
    {result : Except IO.Error String} {retained : Option String} {v : World}
    (entry : Entered dir grant path s u) (finished : action u = .ok (result, retained) v) :
    dir.runRetaining grant action s = .ok (some result) t ↔ JoinRecorded dir grant path retained v t := by
  obtain ⟨k, found, won⟩ := entry; constructor
  · intro ok; (apply Triple.of_ok ok; unfold Boundary.runRetaining; dsimp only; vcgen) <;> simp_all [DecisionTarget]
    exact ⟨_, EIO.discard_ok_iff.mpr ⟨_, ‹dir.decisionFile _ _ = _›⟩, ‹writeRecord _ _ _ = _›⟩
  · rintro ⟨w, checked, written⟩
    (apply Triple.ok_of; unfold Boundary.runRetaining; dsimp only; vcgen) <;> simp_all [DecisionTarget, EIO.discard_ok_iff]
open Hydra.ExecutionAuthority (Attempt Guard Policy Safe)
variable {Context Principal Worker Work Resource Physical : Type*}
    {p : Policy Context Principal Worker Work Resource} {bind : Physical → Run}
    {journal : Attempt → Option Run} {registered : Launch.Cut Context Physical → Run → Prop}
    {initial before after : Launch.Cut Context Physical} {r : Physical}
/-- Link the actual helper supplying a manager reply to its physical
launch. The adapter supplies the temporal pairing, including the binding
that the unit name alone cannot distinguish. The child can exit nonzero. -/
public theorem ManagerReply.authorized {config : Configuration} {installable : String}
    {mode : BuildMode} {link : Option System.FilePath} {observed : CommandExit}
    {run : Run} (manager : ManagerReply config (buildUnitName run.identity) installable mode link observed s t)
    (linked : Run → Physical → IO.Process.SpawnArgs → CommandExit → World → World → World → World → Prop)
    (supplies : let unit := buildUnitName run.identity; let args := buildArguments config.nix unit installable mode link
      ∀ output, IO.Process.output (buildService config.systemdRun (buildProgram config) unit args)
        none s = .ok output t → output.exitCode = 0 → (Json.parse output.stdout >>= fromJson?) = .ok observed →
        ∃ a b action, linked run r (buildService config.systemdRun (buildProgram config) unit args)
          observed s t a b ∧ buildHelper? args.toList = some action ∧ action a = .ok observed b)
    (history : Relation.ReflTransGen (Launch.Move p bind journal registered) initial before)
    (empty : initial.actual.outstanding = ∅) (move : Launch.Move p bind journal registered before after)
    (paired : ∀ cmd a b child, linked run r cmd observed s t a b →
      IO.Process.output (localBuild config.nix installable mode link) none a = .ok child b →
      bind r = run ∧ r ∉ before.actual.live ∧ r ∈ after.actual.live) :
    let unit := buildUnitName run.identity; let args := buildArguments config.nix unit installable mode link
    (∃ a b child, linked run r (buildService config.systemdRun (buildProgram config) unit args) observed s t a b ∧
      IO.Process.output (localBuild config.nix installable mode link) none a = .ok child b ∧
      observed = ⟨unit, child.exitCode.toNat, child.stdout⟩) ∧
    (∃ x y, Relation.ReflTransGen (Launch.Move p bind journal registered) initial x ∧
      Launch.Move p bind journal registered x y ∧ Launch.Issued p bind journal registered x y r ∧
      Relation.ReflTransGen (Launch.Move p bind journal registered) y before) ∧
    bind r = run ∧ journal (attempt run) = some run ∧ Guard p before.ledger (attempt run) .start ∧ r ∉ after.actual.permissions := by
  obtain ⟨a, b, child, link, call, result⟩ := manager.child (linked run r) supplies
  obtain ⟨same, first, started⟩ := paired _ _ _ _ link call
  obtain ⟨⟨x, y, prefixPath, step, issue, later⟩, allowed, used⟩ := Launch.before_start history empty move started first
  refine ⟨⟨a, b, child, link, call, result⟩, ⟨x, y, prefixPath, step, issue, later⟩, same, ?_⟩
  rw [← same]; exact ⟨issue.recorded, allowed, used⟩
/-- A covered descendant or exercisable delayed start witnesses an
outstanding occurrence at this cut, even after the helper returns. Its
allocation is still held. No earlier alleged drain can satisfy the route
fence and observation conditions for that same physical history. -/
public theorem descendant_held {Route Item : Type*} (physical : Run → History Route Item) (cut : Nat)
    (history : Relation.ReflTransGen (Launch.Move p bind journal registered) initial after)
    (empty : initial.actual.outstanding = ∅) (safe : Safe p initial.ledger)
    (covers : ((physical (bind r)).actual cut).outstanding.Nonempty → r ∈ after.actual.outstanding)
    {item : Item} (present : item ∈ ((physical (bind r)).actual cut).outstanding) :
    attempt (bind r) ∈ after.ledger.reservation.held ∧ journal (attempt (bind r)) = some (bind r) ∧
    ∀ earlier ≤ cut, ¬ (physical (bind r)).Drain earlier := by
  have active := covers ⟨item, present⟩
  refine ⟨(Launch.capacity history empty safe ∅ (by simp)).1 active, (Launch.aligned history empty).1.bound _ active,
    fun earlier le drain => by rw [History.quiet drain cut le] at present; exact present⟩
/-- A listener recovering one joined run cannot use that join for an
overlapping occurrence. Pair the actual ledger release with its earlier
supervisor callback and the cut containing surviving delegated work. -/
public theorem settle_with_peer {Output Decision Read : Type} {Route Item : Type*}
    {worker : ExecutionAuthority.Worker UInt64 UInt64 String Output Decision}
    {ledger : Hydra.Completion.ReservedStore UInt64 UInt64 String Decision Read}
    {executor : SupervisedExecution.Executor UInt64 UInt64 String Output}
    {peer : Physical} {item : Item} {effect : Nat} {last : Launch.Cut Context Physical}
    (physical : Run → History Route Item) (history : Relation.ReflTransGen (Launch.Move p bind journal registered) initial before)
    (empty : initial.actual.outstanding = ∅) (safe : Safe p initial.ledger)
    (both : r ∈ before.actual.outstanding ∧ peer ∈ before.actual.outstanding)
    (route : worker.ReleasesTo ledger) (done : worker.settle (bind r).handle s = .ok (.settled true) t)
    (linked : World → World → World → World → Recovery.Quiescence → Nat → Prop)
    (prior : ∀ u v, ledger.release (bind r).handle.key (bind r).handle.dispatch.assignment u = .ok true v →
      ∃ a b receipt cut, linked u v a b receipt cut ∧
        executor.managed.quiesce (bind r).identity (bind r).handle a = .ok (some receipt) b ∧ cut ≤ effect ∧
        (∀ closed joined, Calls executor (bind r) a b closed joined →
          closed.binding = joined.binding → joined.fence = closed.reference → (physical closed.binding).Drain cut) ∧
        Relation.ReflTransGen (Launch.Move p bind journal registered) before last ∧
        Launch.Move p bind journal registered last after ∧ attempt (bind r) ∈ last.ledger.reservation.held ∧
        attempt (bind r) ∉ after.ledger.reservation.held ∧ item ∈ ((physical (bind peer)).actual effect).outstanding ∧
        peer ∈ after.actual.outstanding) :
    last.ledger.phase (attempt (bind r)) = .quiescent ∧ attempt (bind r) ∈ before.ledger.reservation.held ∧
    attempt (bind peer) ∈ before.ledger.reservation.held ∧ attempt (bind r) ≠ attempt (bind peer) ∧
    ((physical (bind r)).actual effect).outstanding = ∅ ∧ attempt (bind peer) ∈ after.ledger.reservation.held ∧
    journal (attempt (bind peer)) = some (bind peer) ∧
    ∃ u v a b receipt cut closed joined,
      ledger.release (bind r).handle.key (bind r).handle.dispatch.assignment u = .ok true v ∧
      linked u v a b receipt cut ∧ cut ≤ effect ∧
      executor.managed.quiesce (bind r).identity (bind r).handle a = .ok (some receipt) b ∧
      Calls executor (bind r) a b closed joined ∧ SupervisedExecution.check (bind r) closed joined = some receipt ∧
      ∀ fence, SupervisedExecution.check (bind peer) fence joined = none := by
  obtain ⟨u, v, released, _⟩ := (ExecutionAuthority.Worker.settlement_effect done).released_now (Confirmed := True)
  have call := released.at_ledger route
  obtain ⟨a, b, receipt, cut, link, ok, le, meaning, steps, move, old, gone, present, active⟩ := prior u v call
  have path := history.trans steps; have stable := Hydra.ExecutionAuthority.safe_history p (Launch.aligned path empty).2 safe
  have phase := Hydra.ExecutionAuthority.release_requires_quiescence p move.step _ old gone stable
  have quiet := (managed_quiet (b := bind r) ok physical cut meaning).2 effect le
  have different : bind r ≠ bind peer := fun eq => by rw [eq] at quiet; rw [quiet] at present; exact present
  have distinct : attempt (bind r) ≠ attempt (bind peer) :=
    fun eq => different (congrArg bind ((Launch.aligned history empty).1.distinct both.1 both.2 eq))
  have held := (Launch.capacity history empty safe ∅ (by simp)).1
  obtain ⟨kept, saved, _⟩ := descendant_held physical effect (path.tail move) empty safe (fun _ => active) present
  obtain ⟨closed, joined, calls, accepted⟩ := calls_of_quiesce (b := bind r) ok
  refine ⟨phase, held both.1, held both.2, distinct, quiet, kept, saved,
    u, v, a, b, receipt, cut, closed, joined, call, link, le, ok, calls, accepted, fun fence => ?_⟩
  cases h : SupervisedExecution.check (bind peer) fence joined with
  | none => rfl
  | some q => exact (different ((SupervisedExecution.check_exact accepted).2.1.symm.trans (SupervisedExecution.check_exact h).2.1)).elim
end
/-- Connect the detached request to its protected payload, worker instance
and exact occurrence. -/
public def AdmittedInput (request payload : String) (worker : WorkerInstance)
    (occurrence : Recovery.ExecutionIdentity) (route : LaunchLedger) : Prop :=
  ∃ (json : Json) (input : AdmittedHandoff LaunchLedger),
    Json.parse request = .ok json ∧ fromJson? json = .ok input ∧ WorkerInstance.parse input.workerInstance = .ok worker ∧
    payload = (toJson input.execution).compress ∧ occurrence = input.execution.handoff.identity ∧
    input.execution.handoff.configuration.launches = route
/-- A positive managed read belongs to the requested instance, route and
execution. It carries no observation of local quiescence. -/
public def AdmittedRead (remote : RemoteReader) (endpoint : AdmissionEndpoint)
    (worker : WorkerInstance) (occurrence : Recovery.ExecutionIdentity) : Prop :=
  ∀ {history scope host : String} {claimant : UInt64} {port timeoutMs : Nat}
    {grant : Handle UInt64 UInt64 String} {claim : Recovery.ManagedPermission} {s t : World},
    remote history scope claimant host port timeoutMs grant s = .ok (some claim) t →
      (∃ observed, (endpoint host port.toUInt16 timeoutMs).readLaunchableAt ⟨history, scope, claimant⟩
          worker grant occurrence s = .ok (some observed) t) ∧
        claim.identity = occurrence ∧ claim.quiescence = none
private theorem admitted_readback (worker : WorkerInstance) (occurrence : Recovery.ExecutionIdentity)
    (endpoint : AdmissionEndpoint) : AdmittedRead (admittedRead worker occurrence endpoint) endpoint worker occurrence := by
  intro history scope host claimant port timeoutMs grant claim s t read
  (apply Triple.of_ok (P := id ((∃ observed,
      (endpoint host port.toUInt16 timeoutMs).readLaunchableAt ⟨history, scope, claimant⟩
        worker grant occurrence s = .ok (some observed) t) ∧
      claim.identity = occurrence ∧ claim.quiescence = none)) read
   unfold admittedRead; vcgen) <;> try contradiction
  dsimp only [id]; cases ‹some _ = some claim›; subst_vars
  exact ⟨⟨_, ‹_›⟩, (‹{ observed : Recovery.ExecutionIdentity // observed = occurrence }›).property, rfl⟩
/-- For the remote route of the decoded execution payload, the entry trace
includes the actual managed admission call and ties it to the local decision. -/
public theorem AdmittedRead.port
    {remote : RemoteReader} {endpoint : AdmissionEndpoint} {worker : WorkerInstance}
    {occurrence : Recovery.ExecutionIdentity} {payload report : String} {config : Configuration}
    {dir : Boundary} {binding : Binding} {rooted : Bool} {b t : World}
    {history scope host : String} {claimant : UInt64} {port timeoutMs : Nat}
    (readback : AdmittedRead remote endpoint worker occurrence)
    (joined : ClaimedJoin payload config dir binding report rooted b t remote)
    (route : config.launches = .remoteNamed history scope claimant host port timeoutMs) :
    occurrence = dir.identity binding ∧ rooted = true ∧
      ∃ u v observed, (endpoint host port.toUInt16 timeoutMs).readLaunchableAt ⟨history, scope, claimant⟩
          worker ⟨binding.key, binding.dispatch⟩ occurrence u = .ok (some observed) v := by
  obtain ⟨_, _, _, _, _, v, _, _, read, matched, _, _, _⟩ := joined.entry
  obtain ⟨_, _, isRooted, u, got⟩ := (route ▸ read).remote; obtain ⟨⟨observed, called⟩, same, _⟩ := readback got
  exact ⟨same.symm.trans matched, isRooted, u, v, observed, called⟩
/-- A detached managed invocation returning a completed report followed the
ordinary exclusive entry and completed join for the instance-bound reader. -/
public theorem completed_admitted_entry {request report : String} {s t : World}
    {endpoint : AdmissionEndpoint} (done : executeAdmitted request endpoint s = .ok (.completed report) t) :
    ∃ (payload : String) (worker : WorkerInstance) (occurrence : Recovery.ExecutionIdentity)
      (remote : RemoteReader) (config : Configuration) (dir : Boundary) (binding : Binding) (rooted : Bool) (b : World)
      (history scope host : String) (claimant : UInt64) (port timeoutMs : Nat),
      AdmittedInput request payload worker occurrence (.remoteNamed history scope claimant host port timeoutMs) ∧
      AdmittedRead remote endpoint worker occurrence ∧ ClaimedJoin payload config dir binding report rooted b t remote := by
  (apply Triple.of_ok done; unfold executeAdmitted; vcgen); subst_vars
  obtain ⟨cfg, _, bnd, _, _, link, _, _, _, _, b, dir, _, _, trace, _⟩ := completed_admission_with_reader ‹_›
  exact ⟨_, _, _, _, cfg, dir, bnd, link.isSome, b, _, _, _, _, _, _, ⟨‹_›, _, ‹_›, ‹_›, ‹_›, rfl, rfl, ‹_›⟩, admitted_readback _ _ _, trace⟩
namespace Admitted
/-- The original route and instance in the slim endpoint's envelope. -/
public def Input (request payload : String) (worker : WorkerInstance)
    (occurrence : Recovery.ExecutionIdentity) (route : Ledger) (binding : Binding) : Prop :=
  ∃ (json : Json) (input : AdmittedHandoff Ledger),
    Json.parse request = .ok json ∧ fromJson? json = .ok input ∧ (toJson input == json) = true ∧
    WorkerInstance.parse input.workerInstance = .ok worker ∧ payload = (toJson input.execution).compress ∧
    occurrence = input.execution.handoff.identity ∧ input.execution.handoff.configuration.launches = route ∧
    binding = ⟨input.execution.handoff.handle.key, input.execution.handoff.handle.dispatch⟩
/-- The route and full dispatch from the handoff decoded by the shared executor. -/
public def PayloadInput (payload : String) (route : Ledger) (binding : Binding) : Prop :=
  ∃ (json : Json) (handoff : Handoff Ledger),
    Json.parse payload = .ok json ∧ handed json handoff ∧ handoff.configuration.launches = route ∧
    binding = ⟨handoff.handle.key, handoff.handle.dispatch⟩
/-- A completed detached executor carries one effect chain from the
instance-qualified read through publication and root reservation to the
configured manager call. Specialize to `.scoped` for the Pod provider.
The public envelope and the redecoded payload remain separate witnesses. -/
public theorem ordered_entry {manager : ProcessManager} {request report : String} {s t : World} {endpoint : AdmissionEndpoint}
    (done : execute request endpoint manager s = .ok (.completed report) t) :
    ∃ (payload : String) (worker : WorkerInstance) (occurrence : Recovery.ExecutionIdentity)
      (originalRoute : Ledger) (originalBinding : Binding) (dir : Boundary) (binding : Binding) (path : System.FilePath)
      (a b c : World) (history scope host : String) (claimant : UInt64) (port timeoutMs : Nat)
      (observed : { observed : Recovery.ExecutionIdentity // observed = occurrence })
      (config : Configuration) (installable : String) (buildMode : BuildMode)
      (root : System.FilePath) (result : CommandExit) (u v : World),
      Input request payload worker occurrence originalRoute originalBinding ∧ occurrence = dir.identity binding ∧
      PayloadInput payload (.remoteNamed history scope claimant host port timeoutMs) binding ∧
      (endpoint host port.toUInt16 timeoutMs).readLaunchableAt ⟨history, scope, claimant⟩
        worker ⟨binding.key, binding.dispatch⟩ occurrence a = .ok (some observed) b ∧
      DecisionTarget dir binding b path c ∧ Linked dir binding path c ∧ JoinedWrite dir binding report true t ∧
      config.launches = .remoteNamed history scope claimant host port timeoutMs ∧
      BuildEntry config buildMode (some root) u dir binding path c ∧
      ManagerReply config (buildUnitName occurrence) installable buildMode (some root) result u v manager ∧
      result.exitCode = 0 ∧ result.report = report := by
  (apply Triple.of_ok done; unfold execute; vcgen); subst_vars
  obtain ⟨cfg, _, bnd, inst, bm, link, res, u, v, _, _, dir, _, sameScope,
    ⟨jP, ho, _, _, path, _, _, _, c, w, drv, pP, hP, cEq, _, _, bEq, _, read, matched, dec, ent, joined⟩,
    rep, zero, repEq⟩ := completed_admission_using ‹_›
  cases mode : cfg.launches with
  | remoteNamed history scope claimant host port timeoutMs =>
    obtain ⟨_, _, rooted, _, queried⟩ := ClaimRead.remote (mode ▸ read)
    obtain ⟨⟨obs, called⟩, same, _⟩ := admitted_readback _ _ _ queried
    rw [rooted] at joined; obtain _ | root := link; · cases rooted
    rw [← sameScope] at rep
    exact ⟨_, _, _, _, _, dir, bnd, path, _, _, c, history, scope, host, claimant, port, timeoutMs, obs,
      cfg, inst, bm, root, res, u, v, ⟨json, admitted, ‹_›, ‹_›, ‹_›, ‹_›, rfl, rfl, rfl, rfl⟩,
      same.symm.trans matched, ⟨jP, ho, pP, hP, (congrArg ExecutionConfig.launches cEq).trans mode, bEq⟩,
      called, dec, ent.linked, ⟨path, _, c, w, ho.work, drv, dec, joined⟩, mode, ent,
      by rw [same.symm.trans matched]; exact ⟨rep, zero, repEq⟩⟩
/-- The slim invocation reads admission for its decoded route and original
actor. The matched occurrence enters the shared local decision and writes
a protected join. -/
public theorem completed_entry {request report : String} {s t : World} {endpoint : AdmissionEndpoint}
    (done : execute request endpoint .systemd s = .ok (.completed report) t) :
    ∃ (payload : String) (worker : WorkerInstance) (occurrence : Recovery.ExecutionIdentity)
      (originalRoute : Ledger) (originalBinding : Binding) (dir : Boundary) (binding : Binding) (path : System.FilePath)
      (a b c : World) (history scope host : String) (claimant : UInt64) (port timeoutMs : Nat)
      (observed : { observed : Recovery.ExecutionIdentity // observed = occurrence }),
      Input request payload worker occurrence originalRoute originalBinding ∧ occurrence = dir.identity binding ∧
      PayloadInput payload (.remoteNamed history scope claimant host port timeoutMs) binding ∧
      (endpoint host port.toUInt16 timeoutMs).readLaunchableAt ⟨history, scope, claimant⟩
        worker ⟨binding.key, binding.dispatch⟩ occurrence a = .ok (some observed) b ∧
      DecisionTarget dir binding b path c ∧ Linked dir binding path c ∧ JoinedWrite dir binding report true t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    input, same, payload, read, target, linked, joined, _⟩ := ordered_entry done
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, input, same, payload, read, target, linked, joined⟩
end Admitted
/-- Canonical encoding for a resolved selection and supplied code. The binding
comes from the protected lookup outside these bytes. -/
public def failureRecord (selected : NixSelection) (code : Nat) : String :=
  (toJson (⟨1, .ofSelection selected, code⟩ : JoinedFailure)).compress
private theorem decoded_failure {encoded : String} {protectedOutput : Bool} {failure : JoinedFailure}
    (decoded : decodeRetained encoded protectedOutput = some (.joinedFailure failure)) :
    (toJson failure).compress = encoded ∧ failure.version = 1 ∧ failure.exitCode ≠ 0 ∧ failure.exitCode < UInt32.size := by
  unfold decodeRetained at decoded
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp (by simpa [Option.bind_eq_bind] using decoded)
  split at rest
  case' h_1 => split at rest; case isTrue => cases rest
  all_goals
    obtain ⟨_, _, branch⟩ := Option.bind_eq_some_iff.mp rest; split at branch
    case isFalse => cases branch
    rename_i accepted; cases branch; simpa [and_assoc] using accepted
/-- An affirmative failure callback comes from the exact protected binding
and matches the work fields of the freshly resolved local selection. This
identifies the read
and its nonzero exit code without asserting truth of the stored record. -/
public theorem joined_failure_of_open {config : Configuration} {resolve : String → IO NixSelection}
    {protect : Bool} {adapter : Adapter} {a b s t : World} {id : ExecutionIdentity} {h : DispatchHandle} {recover}
    (opened : openExecution config resolve protect a = .ok adapter b)
    (installed : adapter.recoverJoinedFailure = some recover) (ok : recover id h s = .ok true t) :
    ∃ dir u v w x selected code,
      Boundary.reopen config.directory u = .ok dir b ∧ id = dir.identity ⟨h.key, h.dispatch⟩ ∧
      dir.ledger s = .ok v w ∧ dir.recoverResult ⟨h.key, h.dispatch⟩ w = .ok (some (failureRecord selected code)) x ∧
      resolve h.dispatch.descriptor x = .ok selected t ∧ supports selected = true ∧ code ≠ 0 ∧ code < UInt32.size := by
  obtain ⟨dir, u, _, _, reopened, rfl⟩ := openExecution_ok opened; cases installed; apply Triple.of_ok ok; vcgen
  obtain ⟨_, _, nonzero, size⟩ := decoded_failure ‹decodeRetained _ protect = some (.joinedFailure _)›
  simp_all only [Bool.and_eq_true, decide_eq_true_eq]
  obtain ⟨localStore, matching⟩ := (by assumption : supports _ = true ∧ _)
  cases ‹JoinedFailure›; simp only at matching; subst_vars
  exact ⟨dir, u, _, _, _, _, _, reopened, rfl, ‹_›, ‹_›, ‹_›, localStore, nonzero, size⟩
end
end Hydra.Agent.NixExecutionBoundary
namespace Hydra.Agent.ExecutionAuthority.Worker
open Hydra.Agent.NixExecutionBoundary Hydra.Agent.ExecutionBoundary
open Hydra.Agent.Recovery Hydra.Agent.Control Hydra.RequestResolution Hydra.WP Std.WP
open scoped Hydra.WP
local notation "Adapter" => ManagedExecution UInt64 UInt64 String Store.Realization.Bundle
local notation "Native" => Worker UInt64 UInt64 String Store.Realization.Bundle
local notation "Journal" => ManagedJournal UInt64 UInt64 String
variable {worker : Native} {journal : Journal} {adapter : Adapter} {h : DispatchHandle} {s t : World}
/-- Specializing the current-dispatch decision to the configured Nix
callback yields its ordered lookup between the permission read and the
guarded failure proposal. Replays may produce the same protected record. -/
public theorem FailureReceipt.nix {config : Configuration} {resolve : String → IO NixSelection}
    {protect : Bool} {adapter : Adapter} {a b s t : World} {h : DispatchHandle} {worker : Native} {journal : Journal}
    (opened : openExecution config resolve protect a = .ok adapter b) (accepted : worker.FailureReceipt journal adapter h s t) :
    ∃ dir u permission v origin w x selected code y receipt,
      Boundary.reopen config.directory u = .ok dir b ∧ journal.read h.key h.dispatch s = .ok (some permission) v ∧
      permission.identity = dir.identity ⟨h.key, h.dispatch⟩ ∧ dir.ledger v = .ok origin w ∧
      dir.recoverResult ⟨h.key, h.dispatch⟩ w = .ok (some (failureRecord selected code)) x ∧
      resolve h.dispatch.descriptor x = .ok selected y ∧ supports selected = true ∧ code ≠ 0 ∧ code < UInt32.size ∧
      worker.Guard h .failed receipt y t ∧ (receipt = .committed ∨ receipt = .alreadyCommitted) := by
  obtain ⟨p, v, recover, y, receipt, read, identity, installed, positive, call, status⟩ := accepted
  obtain ⟨dir, u, origin, w, x, selected, code, reopened, same, lookup, result, evidence⟩ := joined_failure_of_open opened installed positive
  exact ⟨dir, u, p, v, origin, w, x, selected, code, y, receipt, reopened, read, identity.trans same, lookup,
    result, evidence.1, evidence.2.1, evidence.2.2.1, evidence.2.2.2, ⟨worker.execution h, rfl, call⟩, status⟩
/-- A negative callback for a current, authorized occurrence ends a
one-row page at the callback's own return. Neither guarded resolution
nor retirement follows this read. -/
public theorem negative_page {permission : ManagedPermission} {recover}
    {authority : Hydra.Completion.Execution UInt64 UInt64 String Hydra.Completion.Outcome}
    {after : Option ManagedCursor} {a b c : World}
    (installed : worker.ManagedSource journal adapter) (uses : worker.UsesExecutionAt h authority)
    (page : journal.unsettled adapter.scope { after, limit := some 1 } s =
      .ok #[⟨h.key, h.dispatch, (adapter.identity h).occurrence⟩] a)
    (current : authority.dispatch h.key a = .ok (some h.dispatch) b)
    (claim : journal.read h.key h.dispatch b = .ok (some permission) c)
    (same : permission.identity = adapter.identity h) (callback : adapter.recoverJoinedFailure = some recover)
    (negative : recover (adapter.identity h) h c = .ok false t) :
    (worker.withTerminalJoinedFailure h.dispatch.claimant).reconcileManagedPage after 1 s =
      .ok (some (⟨h.key, h.dispatch, (adapter.identity h).occurrence⟩ : ManagedBinding UInt64 UInt64 String).cursor, #[(h, .ok .busy)]) t := by
  unfold ManagedSource at installed; unfold UsesExecutionAt at uses
  have entry : (worker.withTerminalJoinedFailure h.dispatch.claimant).recoverBinding journal adapter
      ⟨h.key, h.dispatch, (adapter.identity h).occurrence⟩ true a = .ok (h, .ok .busy) t := by
    set_option experimental.vcgen true in
    (apply Triple.ok_of; unfold Worker.recoverBinding Worker.withTerminalJoinedFailure
       Worker.managedPermission; dsimp only; vcgen) <;> simp_all [Option.filter]
  unfold Worker.reconcileManagedPage
  rw [show (worker.withTerminalJoinedFailure h.dispatch.claimant).managed = some (journal, adapter) from installed]
  dsimp only; rw [EIO.bind_of_ok _ page, EIO.bind_of_ok _ (by
    rw [Array.mapM_eq_mapM_toList]; exact EIO.map_of_ok _ (by
      simp only [List.mapM_cons, List.mapM_nil, pure_bind]; rw [EIO.bind_of_ok _ entry]; exact EIO.pure_eq _ _))]
  exact EIO.pure_eq _ _
/-- The fields needed to attribute a negative result. The directory and
journal supply the binding, the retained record supplies work and status. -/
public structure JoinedExit where
  /-- The exact generation, operation and dispatch presented for completion. -/
  handle : DispatchHandle
  /-- The occurrence and boundary recorded in the launch journal. -/
  identity : ExecutionIdentity
  /-- The work resolved from the grant descriptor at recovery. -/
  selection : NixSelection
  /-- The status in the retained joined-command record. -/
  code : Nat
variable {Principal : Type}
local notation "Accepted" => Request Principal NixSelection Nat
local notation "Issued" => Attempt UInt64 (DispatchHandle × ExecutionIdentity) Nat
/-- The failure side of the accepted policy. Original approval and
trustworthy evidence of this command's exit are independent. Neither
follows from the worker's terminal option. Preserve the success rule. -/
public def joinedPolicy (success : Accepted → Issued → Evidence → Prop)
    (approved : Accepted → DispatchHandle → ExecutionIdentity → Prop)
    (authentic : JoinedExit → Prop) (definitive : Accepted → Nat → Prop) :
    Policy Principal NixSelection UInt64 (DispatchHandle × ExecutionIdentity) Nat Evidence JoinedExit where
  acceptsOutput := success
  establishesFailure request attempt exit :=
    attempt.key = exit.handle.key ∧ attempt.claimant = exit.handle.dispatch.claimant ∧
    attempt.assignment = exit.handle.dispatch.assignment ∧ attempt.provenance = (exit.handle, exit.identity) ∧
    request.intent = exit.selection ∧ approved request exit.handle exit.identity ∧
    authentic exit ∧ exit.code ≠ 0 ∧ exit.code < UInt32.size ∧ definitive request exit.code
/-- The comparison extends to the entire neutral history transition for
the handle used by the worker. Policy abstention supplies no receipt,
even when the guard would replay an existing decision. -/
public theorem joined_transition_iff (request : Accepted) (attempt : Issued) (exit : JoinedExit)
    (success : Accepted → Issued → Evidence → Prop) (approved : Accepted → DispatchHandle → ExecutionIdentity → Prop)
    (authentic : JoinedExit → Prop) (definitive : Accepted → Nat → Prop)
    (history : Hydra.Completion.Evidenced.State UInt64 UInt64 String Evidence) :
    let policy := joinedPolicy success approved authentic definitive
    request.resolve policy attempt (.failure exit) history =
        (history.resolve exit.handle.key exit.handle.dispatch.claimant exit.handle.dispatch.assignment .failed).map some id ↔
      request.propose policy attempt (.failure exit) = some .failed := by
  intro policy; rw [Request.resolve]
  cases offered : request.propose policy attempt (.failure exit) with
  | none => simp [Prod.map]
  | some decision =>
    obtain ⟨⟨_, key, claimant, assignment, _⟩, status⟩ := (Request.propose_eq_some_iff ..).mp offered
    cases status; simp only [key, claimant, assignment]
/-- The exact failure receipt supplies a candidate for the original
request. A matching code alone cannot establish the protected origin,
the approved grant or the request's terminal classification. -/
public theorem FailureReceipt.policy_iff {config : Configuration} {resolve : String → IO NixSelection}
    {protect : Bool} {a b : World} (opened : openExecution config resolve protect a = .ok adapter b)
    (accepted : worker.FailureReceipt journal adapter h s t) (request : Accepted) (attempt : Issued)
    (success : Accepted → Issued → Evidence → Prop) (approved : Accepted → DispatchHandle → ExecutionIdentity → Prop)
    (authentic : JoinedExit → Prop) (definitive : Accepted → Nat → Prop) :
    ∃ dir u permission v origin w x selected code y receipt,
      Boundary.reopen config.directory u = .ok dir b ∧ journal.read h.key h.dispatch s = .ok (some permission) v ∧
      permission.identity = dir.identity ⟨h.key, h.dispatch⟩ ∧ dir.ledger v = .ok origin w ∧
      dir.recoverResult ⟨h.key, h.dispatch⟩ w = .ok (some (failureRecord selected code)) x ∧
      resolve h.dispatch.descriptor x = .ok selected y ∧ supports selected = true ∧ code ≠ 0 ∧ code < UInt32.size ∧
      worker.Guard h .failed receipt y t ∧ (receipt = .committed ∨ receipt = .alreadyCommitted) ∧
      let exit : JoinedExit := ⟨h, permission.identity, selected, code⟩
      (request.propose (joinedPolicy success approved authentic definitive) attempt (.failure exit) = some .failed ↔
        attempt.key = request.key ∧ attempt.key = h.key ∧ attempt.claimant = h.dispatch.claimant ∧
        attempt.assignment = h.dispatch.assignment ∧ attempt.provenance = (h, permission.identity) ∧
        request.intent = selected ∧ approved request h permission.identity ∧ authentic exit ∧ definitive request code) := by
  obtain ⟨dir, u, permission, v, origin, w, x, selected, code, y, receipt,
    reopened, read, identity, ledger, retained, resolved, localStore, nonzero, fits, guard, status⟩ := accepted.nix opened
  refine ⟨dir, u, permission, v, origin, w, x, selected, code, y, receipt,
    reopened, read, identity, ledger, retained, resolved, localStore, nonzero, fits, guard, status, ?_⟩
  simp [Request.propose_eq_some_iff, Request.admits, joinedPolicy, WorkerObservation.proposal, nonzero, fits]
/-- A retry policy leaves the modeled history unchanged, even for a
matching authentic exit. This is a counterexample to enabling terminal
failure for every caller of the same worker. -/
public theorem retry_abstains (request : Accepted) (attempt : Issued) (exit : JoinedExit)
    (success : Accepted → Issued → Evidence → Prop) (approved : Accepted → DispatchHandle → ExecutionIdentity → Prop)
    (authentic : JoinedExit → Prop) (definitive : Accepted → Nat → Prop)
    (retry : ¬ definitive request exit.code) (history : Hydra.Completion.Evidenced.State UInt64 UInt64 String Evidence) :
    request.resolve (joinedPolicy success approved authentic definitive) attempt (.failure exit) history = (none, history) := by
  simp [Request.resolve, Request.propose, Request.admits, joinedPolicy, retry]
end Hydra.Agent.ExecutionAuthority.Worker
