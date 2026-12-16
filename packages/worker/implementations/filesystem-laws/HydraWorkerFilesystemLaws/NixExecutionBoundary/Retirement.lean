module

public import HydraNixExecution.ExecutionAuthority
public import HydraWorkerLaws.ExecutionAuthority.Retirement
public import HydraNixExecutionRecovery.Boundary
public import HydraWorkerLaws.RemoteExecution
import HydraFoundation.EST
import all HydraWorkerLaws.ExecutionAuthority.Retirement
import all HydraWorker.ExecutionAuthority.Core
import all HydraWorkerFilesystem.ExecutionBoundary
import all HydraNixExecutionRecovery.Boundary
import all HydraNixExecution.NixExecutionBoundary.Core
import all Init.System.ST
import all Init.System.IO

/-! A positive managed retirement reply may reuse an earlier recording.
Distinguish a protected decision preventing handoff from a retained join.
The effect of the protected directory on actual work remains external. -/

namespace Hydra.Agent.NixExecutionBoundary

open Hydra.Agent.ExecutionAuthority Hydra.Agent.ExecutionBoundary
open Hydra.Agent.Recovery Hydra.Agent.Control
open Hydra.Agent.RemoteExecution

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Adapter" => ManagedExecution UInt64 UInt64 String Store.Realization.Bundle
local notation "Run" => SupervisedExecution.Binding UInt64 UInt64 String

/-- The resolved decision name and the exact reads behind a positive
retirement, including the final read following any prevention attempt. -/
public def ObservedAt (dir : Boundary) (h : DispatchHandle) (q : Quiescence)
    (path : System.FilePath) : Prop :=
  let grant : Binding := ⟨h.key, h.dispatch⟩
  ∃ s a prior b u v bytes,
    dir.decisionFile grant s = .ok path a ∧ readIfPresent path a = .ok prior b ∧
    (if prior.isNone then
        discard <| dir.decide path (grant.record "prevented-before-launch").toUTF8
      else pure ()) b = .ok () u ∧
    readIfPresent path u = .ok (some bytes) v ∧
    ((bytes = (grant.record "prevented-before-launch").toUTF8 ∧
      q.evidence = "prevented-before-launch") ∨
     ((bytes = (grant.record "admitted").toUTF8 ∨ bytes = grant.admission.toUTF8) ∧
      (∃ result w, dir.readJoined grant path bytes v = .ok (some result) w) ∧
      q.evidence = "whole-action-joined"))

/-- A physical execution directory and a complete requested grant.
The initial absence check may have raced with either admission or prevention. -/
public def Observed (dir : Boundary) (h : DispatchHandle) (q : Quiescence) : Prop :=
  q.identity = dir.identity ⟨h.key, h.dispatch⟩ ∧ ∃ path, ObservedAt dir h q path

variable {dir : Boundary} {h : DispatchHandle} {q : Quiescence} {s t : Token}

/-- A Nix retirement names its boundary occurrence and distinguishes
permanent prevention from a checked join, even without retained output. -/
public theorem Observed.classify (seen : Observed dir h q) :
    q.identity = dir.identity ⟨h.key, h.dispatch⟩ ∧
      (q.evidence = "prevented-before-launch" ∨ q.evidence = "whole-action-joined") := by
  obtain ⟨same, _, _, _, _, _, _, _, _, _, _, _, _, either⟩ := seen
  exact ⟨same, either.imp And.right (fun joined => joined.2.2)⟩

private theorem admission_of_join {path grant bytes result}
    (ok : dir.readJoined grant path bytes s = .ok (some result) t) :
    bytes = (grant.record "admitted").toUTF8 ∨ bytes = grant.admission.toUTF8 := by
  unfold Boundary.readJoined at ok
  split at ok
  · rename_i accepted
    simpa using accepted
  · cases ok

/-- A positive retirement re-reads the winning decision even if it attempted
to install prevention. A missing decision or missing join cannot suffice. -/
public theorem observed_of_retire
    (ok : dir.retire ⟨h.key, h.dispatch⟩ s = .ok (some q) t) :
    Observed dir h q := by
  unfold Boundary.retire at ok
  obtain ⟨path, a, resolved, rest⟩ := Hydra.EST.bind_ok.mp ok
  dsimp only at rest
  obtain ⟨prior, b, first, next⟩ := Hydra.EST.bind_ok.mp rest
  split at next
  case' isTrue missing =>
    obtain ⟨_, u, tried, read⟩ := Hydra.EST.bind_ok.mp next
  case' isFalse present =>
    let u := b
    have read := next
  all_goals
    obtain ⟨bytes, v, decision, branch⟩ := Hydra.EST.bind_ok.mp read
    cases bytes with
    | none => cases branch
    | some bytes =>
      dsimp only at branch
      split at branch
      · rename_i same
        cases branch
        refine ⟨rfl, path, s, a, prior, b, u, t, bytes, resolved, first, ?_, decision, .inl ⟨eq_of_beq same, rfl⟩⟩
        split <;> first | assumption | rfl | contradiction
      · obtain ⟨joined, w, checked, done⟩ := Hydra.EST.bind_ok.mp branch
        cases joined with
        | none => cases done
        | some result =>
          cases done
          refine ⟨rfl, path, s, a, prior, b, u, v, bytes, resolved, first, ?_, decision, .inr ⟨admission_of_join checked, ⟨result, t, checked⟩, rfl⟩⟩
          split <;> first | assumption | rfl | contradiction

/-- The callback actually installed by the Linux worker consults the
reopened directory at this binding. This holds in either retention mode. -/
public theorem observed_of_open {config : Configuration} {resolve : String → IO NixSelection}
    {protect : Bool} {adapter : Adapter} {a b : Token} {id : ExecutionIdentity}
    (opened : openExecution config resolve protect a = .ok adapter b)
    (ok : adapter.quiesce id h s = .ok (some q) t) :
    ∃ dir u v, Boundary.reopen config.directory u = .ok dir v ∧
      id = q.identity ∧ Observed dir h q := by
  unfold openExecution at opened
  obtain ⟨_, u, _, rest⟩ := Hydra.EST.bind_ok.mp opened
  obtain ⟨dir, v, reopened, done⟩ := Hydra.EST.bind_ok.mp rest
  cases done
  dsimp only [Boundary.managed] at ok
  obtain ⟨_, w, _, checked⟩ := Hydra.EST.bind_ok.mp ok
  split at checked
  · rename_i same
    have observed := observed_of_retire (h := h) checked
    exact ⟨dir, u, b, reopened, same.trans observed.1.symm, observed⟩
  · cases checked

/-- Issuance by a managed Nix adapter for this full grant. A journal may
remember a call by a worker that has since been replaced. -/
@[expose] public def Issued (h : DispatchHandle) (q : Quiescence) : Prop :=
  ∃ config resolve protect a b adapter u v,
    openExecution config resolve protect a = .ok adapter b ∧
    adapter.quiesce q.identity h u = .ok (some q) v

local notation "Log" => ManagedJournal UInt64 UInt64 String
local notation "Launches" => Journal UInt64 UInt64 String

/-- The receipt was read from the managed journal or accepted there after
the claim was retired. A fresh write need not be the first write. -/
@[expose] public def Logged (launches : Launches) (journal : Log) (adapter : Adapter) (h : DispatchHandle) (v : Token)
    (q : Quiescence) : Prop :=
  ∃ u, journal.read h.key h.dispatch v = .ok (some ⟨q.identity, some q.evidence⟩) u ∨
    (journal.read h.key h.dispatch v = .ok (some ⟨q.identity, none⟩) u ∧
      ∃ x y z, launches.retire h.key h.dispatch u = .ok .claimed x ∧
        adapter.quiesce q.identity h x = .ok (some q) y ∧
        journal.recordQuiet h.key h.dispatch q y = .ok true z)

variable {Decision : Type} {worker : Worker UInt64 UInt64 String Store.Realization.Bundle Decision}
    {journal : Log} {launches : Launches} {adapter : Adapter} {v : Token}

/-- Only the replay branch needs a provenance law for a prior receipt.
The live branch recovers issuance from the worker's own callback. -/
public theorem observed_of_quiet {config : Configuration} {resolve : String → IO NixSelection}
    {protect : Bool} {a b : Token}
    (opened : openExecution config resolve protect a = .ok adapter b)
    (quiet : Worker.QuietRead h launches journal adapter v)
    (prior : ∀ ref u, journal.read h.key h.dispatch v =
      .ok (some ⟨adapter.identity h, some ref⟩) u → Issued h ⟨adapter.identity h, ref⟩) :
    ∃ ref, let receipt : Quiescence := ⟨adapter.identity h, ref⟩
           Logged launches journal adapter h v receipt ∧ ∃ dir, Observed dir h receipt := by
  have origin : ∀ q, Issued h q → ∃ dir, Observed dir h q := by
    rintro q ⟨_, _, _, _, _, _, _, _, init, callback⟩
    obtain ⟨dir, _, _, _, _, seen⟩ := observed_of_open init callback
    exact ⟨dir, seen⟩
  obtain ⟨⟨id, evidence⟩, u, read, same, witness⟩ := quiet
  dsimp only at same witness
  subst id
  rcases witness with already | ⟨noneYet, x, ⟨id, ref⟩, y, z, retired, call, exactId, written⟩
  · cases evidence with
    | none => cases already
    | some ref => exact ⟨ref, ⟨u, .inl read⟩, origin _ (prior ref u read)⟩
  · dsimp only at exactId
    subst id evidence
    exact ⟨ref, ⟨u, .inr ⟨read, x, y, z, retired, call, written⟩⟩,
      origin _ ⟨config, resolve, protect, a, b, adapter, x, y, opened, call⟩⟩

/-- The pending case supplies the same evidence as an uncached active
or stopping confirmation. -/
public theorem confirmed {config : Configuration} {resolve : String → IO NixSelection}
    {protect : Bool} {a b : Token}
    (opened : openExecution config resolve protect a = .ok adapter b)
    (route : worker.RetirementRoute launches journal adapter)
    (pending : worker.PendingConfirmation h s v)
    (ok : worker.confirmQuiescence h s = .ok (some .quiescent) t)
    (prior : ∀ ref u, journal.read h.key h.dispatch v =
      .ok (some ⟨adapter.identity h, some ref⟩) u → Issued h ⟨adapter.identity h, ref⟩) :
    ∃ ref, let receipt : Quiescence := ⟨adapter.identity h, ref⟩
           Logged launches journal adapter h v receipt ∧ ∃ dir, Observed dir h receipt :=
  observed_of_quiet opened (route.quiet pending ok) prior

/-- Interpret the observations of this confirmation against the same run.
The provider must establish a single protected decision history across
aliases and a lasting fence for each delegated route by the confirmation
cut. The directory name and the ledger pin cannot supply that guarantee. -/
public theorem confirmed_quiet {config : Configuration} {resolve : String → IO NixSelection}
    {protect : Bool} {a b : Token}
    (opened : openExecution config resolve protect a = .ok adapter b)
    (route : worker.RetirementRoute launches journal adapter)
    (pending : worker.PendingConfirmation h s v)
    (ok : worker.confirmQuiescence h s = .ok (some .quiescent) t)
    (prior : ∀ ref u, journal.read h.key h.dispatch v =
      .ok (some ⟨adapter.identity h, some ref⟩) u → Issued h ⟨adapter.identity h, ref⟩)
    {Route Work : Type*} (history : Run → History Route Work) (cut : Nat)
    (physical : ∀ q dir, Logged launches journal adapter h v q → Observed dir h q →
      (history ⟨q.identity, h⟩).Drain cut) :
    ∀ effect ≥ cut, ((history ⟨adapter.identity h, h⟩).actual effect).outstanding = ∅ := by
  obtain ⟨ref, logged, dir, seen⟩ := confirmed opened route pending ok prior
  exact History.quiet (physical _ dir logged seen)

/-- Even an exact identity and a nonempty retained string can pass the
worker's read test without a possible Nix issuance. -/
public theorem unissued (launches : Launches) (journal : Log) (adapter : Adapter)
    (h : DispatchHandle) (v : Token) :
    let q : Quiescence := ⟨adapter.identity h, "unverified"⟩
    let fake := { journal with read := fun _ _ => pure (some ⟨q.identity, some q.evidence⟩) }
    Worker.QuietRead h launches fake adapter v ∧ ¬ Issued h q := by
  refine ⟨⟨⟨adapter.identity h, some "unverified"⟩, v, rfl, rfl, .inl rfl⟩, ?_⟩
  rintro ⟨_, _, _, _, _, _, _, _, init, callback⟩
  obtain ⟨_, _, _, _, _, seen⟩ := observed_of_open init callback
  exact (by decide : ¬ ("unverified" = "prevented-before-launch" ∨
    "unverified" = "whole-action-joined")) seen.classify.2

private theorem link_ok {staging path : System.FilePath}
    (ok : linkIfAbsent staging path s = .ok true t) :
    IO.FS.hardLink staging path s = .ok () t := by
  unfold linkIfAbsent at ok
  obtain ⟨result, u, tried, returned⟩ := Hydra.EST.bind_ok.mp ok
  change EST.tryCatch _ _ s = _ at tried
  unfold EST.tryCatch at tried
  split at tried
  · rename_i _ _ done
    obtain ⟨_, _, linked, pureOk⟩ := Hydra.EST.bind_ok.mp done
    cases pureOk
    cases tried
    cases returned
    exact linked
  · rename_i err _ _
    cases err <;> cases tried
    cases returned

private theorem cleanup_ok {x : IO Bool} {cleanup : IO Unit}
    (ok : tryFinally x cleanup s = .ok true t) : ∃ u, x s = .ok true u := by
  change (tryFinally' x (fun _ => cleanup) >>= fun r => pure r.1 : IO Bool) s = _ at ok
  obtain ⟨⟨value, _⟩, w, fin, eq⟩ := Hydra.EST.bind_ok.mp ok
  change EST.Out.ok value w = _ at eq
  cases eq
  conv at fin => lhs; whnf
  split at fin <;> split at fin <;> cases fin
  exact ⟨_, by assumption⟩

/-- The admission staging file and the exclusive link at this handoff.
A successful link can survive a later cleanup failure. -/
public def Linked (dir : Boundary) (grant : Binding) (path : System.FilePath) (s : Token) : Prop :=
  ∃ nonce u handle v w x y,
    let staging := dir.directory / s!".{nonce}.pending"
    freshNonce s = .ok nonce u ∧ IO.FS.Handle.mk staging .writeNew u = .ok handle v ∧
    handle.write grant.admission.toUTF8 v = .ok () w ∧ handle.flush w = .ok () x ∧
    IO.FS.hardLink staging path x = .ok () y

private theorem linked_of_decide {path : System.FilePath} {grant : Binding}
    (won : dir.decide path grant.admission.toUTF8 s = .ok true t) :
    Linked dir grant path s := by
  unfold Boundary.decide at won
  obtain ⟨nonce, u, fresh, body⟩ := Hydra.EST.bind_ok.mp won
  obtain ⟨handle, v, opened, later⟩ := Hydra.EST.bind_ok.mp body
  obtain ⟨y, action⟩ := cleanup_ok later
  obtain ⟨_, w, wrote, next⟩ := Hydra.EST.bind_ok.mp action
  obtain ⟨_, x, flushed, linked⟩ := Hydra.EST.bind_ok.mp next
  exact ⟨nonce, u, handle, v, w, x, y, fresh, opened, wrote, flushed, link_ok linked⟩

/-- The concrete exclusive operation for the attempted publication. -/
public theorem Linked.hardLink {grant : Binding} {path : System.FilePath}
    (linked : Linked dir grant path s) :
    ∃ staging x y, IO.FS.hardLink staging path x = .ok () y := by
  obtain ⟨_, _, _, _, _, x, y, _, _, _, _, link⟩ := linked
  exact ⟨_, x, y, link⟩

/-- Decision target resolved at the start of the delayed handoff. -/
public def DecisionTarget (dir : Boundary) (grant : Binding) (s : Token)
    (path : System.FilePath) (x : Token) : Prop :=
  dir.decisionFile grant s = .ok path x

/-- The deployment places the retirement read and a delayed handoff
in one protected history. The observed name remains occupied at the
attempt's target, possibly via an alias. A successful exclusive link
requires an absent target. Equality of names or scope cannot justify
the occupancy premise. -/
public structure DecisionFence (dir : Boundary) (h : DispatchHandle) (q : Quiescence)
    (later : Boundary) (grant : Binding) (s : Token)
    (occupied : Nat → System.FilePath → Prop) (i j : Nat) : Prop where
  /-- The retirement read comes at or before the delayed attempt's cut. -/
  ordered : i ≤ j
  /-- The observed decision occupies its name at the retirement cut. -/
  read : ∀ path, ObservedAt dir h q path → occupied i path
  /-- The delayed attempt resolves a target protected by that decision. -/
  retained : ∀ path target x, ObservedAt dir h q path → DecisionTarget later grant s target x →
    i ≤ j → occupied i path → occupied j target
  /-- A successful link at the delayed cut requires a free target. -/
  exclusive : ∀ target x, DecisionTarget later grant s target x →
    Linked later grant target x → ¬ occupied j target

/-- The pre-action branch that refuses entry or propagates the exact
error, including a staging cleanup error. -/
public def Refused {Output : Type} (dir : Boundary) (grant : Binding) (s : Token)
    (result : EST.Out IO.Error IO.RealWorld (Option Output)) : Prop :=
  (∃ e t, dir.decisionFile grant s = .error e t ∧ result = .error e t) ∨
  ∃ path u, dir.decisionFile grant s = .ok path u ∧
    ((∃ e t, dir.decide path grant.admission.toUTF8 u = .error e t ∧ result = .error e t) ∨
     (∃ t, dir.decide path grant.admission.toUTF8 u = .ok false t ∧ result = .ok none t))

/-- A blocked handoff propagates an error or returns no output. -/
public theorem Refused.outcome {Output : Type} {grant : Binding}
    {result : EST.Out IO.Error IO.RealWorld (Option Output)}
    (blocked : Refused dir grant s result) :
    (∃ e t, result = .error e t) ∨ ∃ t, result = .ok none t := by
  rcases blocked with ⟨e, t, _, same⟩ | ⟨_, _, _, (⟨e, t, _, same⟩ | ⟨t, _, same⟩)⟩
  · exact .inl ⟨e, t, same⟩
  · exact .inl ⟨e, t, same⟩
  · exact .inr ⟨t, same⟩

private theorem io_bind {α β : Type} (x : IO α) (k : α → IO β) (a : Token) :
    (x >>= k) a = match x a with
      | .ok value b => k value b
      | .error e b => .error e b := by
  have applied := Hydra.EST.bind_apply x k a
  cases out : x a <;> rw [out] at applied <;> exact applied

/-- At a protected decision, both prevention and a retained join fence
a delayed handoff. The worker reaches the refusal or error branch before
the action. Already admitted work and its descendants remain external. -/
public theorem Observed.fences {later : Boundary} {grant : Binding} {Output : Type}
    {occupied : Nat → System.FilePath → Prop} {i j : Nat}
    (seen : Observed dir h q) (fence : DecisionFence dir h q later grant s occupied i j)
    (action : IO (Output × Option String)) :
    Refused later grant s (later.runRetaining grant action s) := by
  obtain ⟨_, path, located⟩ := seen
  obtain ⟨order, reflects, retained, exclusive⟩ := fence
  have present := reflects path located
  unfold Boundary.runRetaining
  rw [io_bind]
  cases found : later.decisionFile grant s with
  | error e t => exact .inl ⟨e, t, found, rfl⟩
  | ok target x =>
    refine .inr ⟨target, x, found, ?_⟩
    dsimp only
    rw [io_bind]
    cases decided : later.decide target grant.admission.toUTF8 x with
    | error e t => exact .inl ⟨e, t, rfl, rfl⟩
    | ok won t =>
      cases won with
      | false => exact .inr ⟨t, rfl, rfl⟩
      | true => exact (exclusive target x found (linked_of_decide decided)
          (retained path target x located found order present)).elim

/-- A retry of the retired dispatch at a protected target returns no
output, even on a replacement boundary or after a lost reply. -/
public theorem Observed.fences_retry {later : Boundary} {Output : Type}
    {occupied : Nat → System.FilePath → Prop} {i j : Nat}
    (seen : Observed dir h q)
    (fence : DecisionFence dir h q later ⟨h.key, h.dispatch⟩ s occupied i j)
    (action : IO (Output × Option String)) :
    let result := later.runRetaining ⟨h.key, h.dispatch⟩ action s
    (∃ e t, result = .error e t) ∨ ∃ t, result = .ok none t :=
  (seen.fences fence action).outcome

/-- Retiring a consumed permission cannot turn a missing physical observation
into confirmation. The exact response and final state come directly from the
boundary, before any journal write or local phase change. -/
public theorem unconfirmed {a b c : Token}
    (route : worker.RetirementRoute launches journal adapter)
    (active : worker.ConfirmationRead h s v .active)
    (claim : journal.read h.key h.dispatch v = .ok (some ⟨adapter.identity h, none⟩) a)
    (retired : launches.retire h.key h.dispatch a = .ok .claimed b)
    (silent : adapter.quiesce (adapter.identity h) h b = .ok none c) :
    worker.confirmQuiescence h s = .ok (some .active) c := by
  obtain ⟨u, row, checked, observed, phase⟩ := active
  unfold Worker.confirmQuiescence
  refine Hydra.EST.bind_ok.mpr ⟨_, _, checked, ?_⟩
  refine Hydra.EST.bind_ok.mpr ⟨some row, v, ?_, ?_⟩
  · change EST.Out.ok (worker.observeLocal h u).val (worker.observeLocal h u).state = _
    rw [observed]
  simp only [route.2, phase, Worker.confirmManaged, route.1, reduceCtorEq]
  refine Hydra.EST.bind_ok.mpr ⟨some ⟨adapter.identity h, none⟩, a, ?_, ?_⟩
  · unfold Worker.managedPermission
    refine Hydra.EST.bind_ok.mpr ⟨_, _, claim, ?_⟩
    simp only [Option.filter_some, decide_true, ↓reduceIte]
    rfl
  simp only [Option.isNone_none, ↓reduceIte]
  refine Hydra.EST.bind_ok.mpr ⟨_, _, retired, ?_⟩
  simp only [↓reduceIte]
  exact Hydra.EST.bind_ok.mpr ⟨_, _, silent, rfl⟩

/-- From an active replacement with no retained receipt, confirmation
requires a fresh observation of this grant and a successful journal write.
The protected decision excludes an original executor still waiting to enter.
The earlier work of an admitted executor requires a truthful join. -/
public theorem confirmed_active {config : Configuration} {resolve : String → IO NixSelection}
    {protect : Bool} {a b u : Token}
    (opened : openExecution config resolve protect a = .ok adapter b)
    (route : worker.RetirementRoute launches journal adapter)
    (active : worker.ConfirmationRead h s v .active)
    (claim : journal.read h.key h.dispatch v = .ok (some ⟨adapter.identity h, none⟩) u)
    (ok : worker.confirmQuiescence h s = .ok (some .quiescent) t) :
    ∃ x q y z dir,
      launches.retire h.key h.dispatch u = .ok .claimed x ∧
      adapter.quiesce (adapter.identity h) h x = .ok (some q) y ∧
      q.identity = adapter.identity h ∧ journal.recordQuiet h.key h.dispatch q y = .ok true z ∧
      Observed dir h q ∧
      ∀ (later : Boundary) (w : Token) occupied i j,
        DecisionFence dir h q later ⟨h.key, h.dispatch⟩ w occupied i j →
        ∀ {Output : Type} (action : IO (Output × Option String)),
          Refused later ⟨h.key, h.dispatch⟩ w (later.runRetaining ⟨h.key, h.dispatch⟩ action w) := by
  obtain ⟨w, phase, read, quiet⟩ := route.confirmed ok
  obtain ⟨a, row, verified, sample, state⟩ := active
  obtain ⟨b, other, checked, observed, value⟩ := read
  rw [verified] at checked
  cases checked
  rw [sample] at observed
  cases observed
  subst phase
  rw [state] at quiet
  obtain ⟨p, r, got, _, saved | ⟨_, x, q, y, z, retired, callback, same, recorded⟩⟩ :=
    quiet.resolve_left (by decide)
  · rw [claim] at got
    cases got
    cases saved
  rw [claim] at got
  cases got
  obtain ⟨dir, _, _, _, _, seen⟩ := observed_of_open opened callback
  exact ⟨x, q, y, z, dir, retired, callback, same, recorded, seen,
    fun _ _ _ _ _ fence _ action => seen.fences fence action⟩

end Hydra.Agent.NixExecutionBoundary
