module

public import HydraNixExecutionLaws.NixExecutionBoundary.Service
public import HydraWorkerLaws.RemoteExecution.Launch
import all HydraNixExecutionLaws.NixExecutionBoundary.Service
import all HydraNixExecutionLaws.NixExecutionBoundary.Retirement
import all HydraWorkerFilesystem.ExecutionBoundary
import all HydraNixExecutionRecovery.Boundary
import all HydraNixExecution.NixExecutionBoundary.Core
import HydraFoundationProof.WP

/-! Separate a route retry from an interrupted admission and a committed
join. A process exit report alone says nothing about surviving descendants. -/

namespace Hydra.Agent.NixExecutionBoundary

open Lean ExecutionBoundary RemoteExecution Hydra.WP Std.WP
local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem eio_bind_ok {α β : Type} {x : IO α} {f : α → IO β}
    {b : β} {s t : Token} (ok : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok ok
  refine Triple.bind x f (fun a u => x s = .ok a u) ?_ ?_
  · refine Triple.intro fun u hu => ?_
    rw [EIO.wp_apply_eq]
    cases hxs : x u with
    | ok a u' => subst hu; exact hxs
    | error => trivial
  · intro a
    refine Triple.intro fun u ha => ?_
    rw [EIO.wp_apply_eq]
    cases hfa : f a u with
    | ok r v => intro hr hv; subst hr hv; exact ⟨a, u, ha, hfa⟩
    | error => trivial

private theorem eio_pure_ok {α : Type} {a b : α} {s t : Token}
    (ok : (pure a : IO α) s = .ok b t) : a = b ∧ s = t :=
  Triple.of_ok ok (Triple.pure a fun _ hs hr ht => ⟨hr, hs.symm.trans ht⟩)

private theorem eio_pure {α : Type} (a : α) (s : Token) :
    (pure a : IO α) s = .ok a s :=
  Triple.ok_of (Triple.pure a fun _ hs => by subst hs; exact ⟨rfl, rfl⟩)

private theorem eio_throw_absurd {α : Type} {e : IO.Error} {a : α} {s t : Token}
    (h : (throw e : IO α) s = .ok a t) : False := by
  have hwp := (Spec.throw_EIO (ε := IO.Error) (α := α) e
    (fun _ _ => False) (fun _ _ => True)).le_wp s trivial
  rw [EIO.wp_apply_eq] at hwp
  dsimp only [throw, MonadExcept.throw, throwThe] at h
  rw [h] at hwp
  exact hwp

private theorem eio_bind_throw_absurd {α β : Type} {e : IO.Error} {k : α → IO β} {b : β} {s t : Token}
    (h : ((throw e : IO α) >>= k) s = .ok b t) : False := by
  obtain ⟨_, _, herr, _⟩ := eio_bind_ok h
  exact eio_throw_absurd herr

/-- The detached executor returned directly from a pending claim read.
The handoff was decoded and its origin checked at the reopened boundary. -/
public def PendingRoute (request : String) (config : Configuration) (dir : Boundary)
    (grant : Binding) (remote : RemoteReader) (t : Token) : Prop :=
  ∃ json handoff rooted a b c e,
    Json.parse request = .ok json ∧ handed json handoff ∧
    handoff.configuration = config ∧ handoff.scope = dir.name ∧
    grant = ⟨handoff.handle.key, handoff.handle.dispatch⟩ ∧
    Boundary.reopen config.directory a = .ok dir b ∧
    dir.requireLedger handoff.origin b = .ok () c ∧
    config.launches.observeWithReader ⟨grant.key, grant.dispatch⟩ handoff.origin remote rooted e =
      .ok .routeStillPending t

/-- The retry result is upstream of the local gate. A manager error
after entry cannot produce this disposition. -/
public theorem retry_before_entry {request : String} {s t : Token}
    {remote : RemoteReader} (ok : executeWithReader request remote s = .ok .retryPendingRoute t) :
    ∃ config dir grant, PendingRoute request config dir grant remote t := by
  unfold executeWithReader executeWith at ok
  obtain ⟨json, _, parsed, ok⟩ := eio_bind_ok ok
  split at ok
  case' isTrue =>
    obtain ⟨h, _, read, ok⟩ := eio_bind_ok ok
    split at ok
    case isFalse => exact False.elim (eio_bind_throw_absurd ok)
    obtain ⟨value, _, forwarded, ok⟩ := eio_bind_ok ok
    obtain ⟨rfl, rfl⟩ := eio_pure_ok forwarded
    let selected := h.handoff
    have raw : handed json h.handoff := .inr ⟨h, (IO.ofExcept_ok read).1, rfl⟩
  case' isFalse =>
    obtain ⟨h, _, read, ok⟩ := eio_bind_ok ok
    obtain ⟨value, _, forwarded, ok⟩ := eio_bind_ok ok
    obtain ⟨rfl, rfl⟩ := eio_pure_ok forwarded
    let selected := h
    have raw : handed json h := .inl (IO.ofExcept_ok read).1
  all_goals
    obtain ⟨_, _, _, ok⟩ := eio_bind_ok ok
    obtain ⟨boundary, _, reopened, ok⟩ := eio_bind_ok ok
    split at ok
    case isFalse => exact False.elim (eio_bind_throw_absurd ok)
    rename_i sameScope
    obtain ⟨⟨⟩, _, pinned, ok⟩ := eio_bind_ok ok
    dsimp +zetaDelta only at ok
    split at ok
    case isFalse => exact False.elim (eio_bind_throw_absurd ok)
    obtain ⟨work, _, _, ok⟩ := eio_bind_ok ok
    split at ok
    case isFalse => exact False.elim (eio_bind_throw_absurd ok)
    obtain ⟨installable, _, _, ok⟩ := eio_bind_ok ok
    obtain ⟨derivation, _, _, ok⟩ := eio_bind_ok ok
    obtain ⟨claim, _, observedClaim, ok⟩ := eio_bind_ok ok
    split at ok
    case h_2 =>
      rename_i noClaim
      cases claim
      · exact False.elim (noClaim _ rfl)
      obtain ⟨hrep, rfl⟩ := eio_pure_ok ok
      cases hrep
      exact ⟨_, boundary, ⟨selected.handle.key, selected.handle.dispatch⟩,
        _, selected, _, _, _, _, _, (IO.ofExcept_ok parsed).1, raw, rfl, (eq_of_beq sameScope).symm, rfl,
        reopened, pinned, observedClaim⟩
    split at ok
    case h_2 => exact False.elim (eio_throw_absurd ok)
    split at ok
    case isFalse => exact False.elim (eio_bind_throw_absurd ok)
    obtain ⟨result, _, _, ok⟩ := eio_bind_ok ok
    cases result with
    | none =>
      dsimp only at ok
      exact False.elim (eio_throw_absurd ok)
    | some result =>
      obtain ⟨_, _, _, ok⟩ := eio_bind_ok ok
      cases (eio_pure_ok ok).1

/-- A pending reply requires a routed ledger. The injected remote reader,
ordinary SQLite and fixed PostgreSQL readers cannot request a retry. -/
public theorem PendingRoute.routed {request config dir grant remote t}
    (pending : PendingRoute request config dir grant remote t) :
    (match config.launches with
      | .postgresRouted .. | .postgresRoutedAuthority .. | .postgresEvidenceRouted .. => True
      | _ => False) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, read⟩ := pending
  generalize config.launches = ledger at read ⊢
  cases ledger <;> try trivial
  all_goals
    unfold LaunchLedger.observeWithReader at read
    dsimp only at read
    try unfold observeNamed at read
    first
    | unfold LaunchLedger.observeClaim at read
      obtain ⟨_, _, _, read⟩ := eio_bind_ok read
      obtain ⟨_, _, _, read⟩ := eio_bind_ok read
      try obtain ⟨_, _, _, read⟩ := eio_bind_ok read
      cases (eio_pure_ok read).1
    | split at read
      · obtain ⟨_, _, _, done⟩ := eio_bind_ok read
        cases (eio_pure_ok done).1
      · obtain ⟨_, _, failed, _⟩ := eio_bind_ok read
        exact False.elim (eio_throw_absurd failed)

variable {dir : Boundary} {grant : Binding} {s u t : Token} {path : System.FilePath}

/-- Admission ends at the real input world of the action. -/
public def Entered (dir : Boundary) (grant : Binding) (path : System.FilePath) (s u : Token) : Prop :=
  ∃ k, DecisionTarget dir grant s path k ∧ dir.decide path grant.admission.toUTF8 k = .ok true u

/-- An IO exception from the action propagates at that same world. The
successful admission link remains the last decision made by this wrapper.
The action itself must be isolated from the protected record namespace. -/
public theorem Entered.interrupted {Output : Type} {action : IO (Output × Option String)}
    {error : IO.Error} (entry : Entered dir grant path s u) (failed : action u = .error error t) :
    (∃ k, DecisionTarget dir grant s path k ∧ Linked dir grant path k) ∧
      dir.runRetaining grant action s = .error error t := by
  obtain ⟨k, found, won⟩ := entry
  refine ⟨⟨k, found, linked_of_decide won⟩, ?_⟩
  unfold DecisionTarget at found
  unfold Boundary.runRetaining
  rw [io_bind, found]
  dsimp only
  rw [io_bind, won]
  dsimp only
  rw [ite_eq_left rfl, io_bind, failed]

/-- Validate the decision namespace again and publish the version-two
record with exactly the bytes supplied by the joined action. -/
public def JoinRecorded (dir : Boundary) (grant : Binding) (path : System.FilePath)
    (retained : Option String) (v t : Token) : Prop :=
  ∃ w, (discard (dir.decisionFile grant) : IO Unit) v = .ok () w ∧
    let record : JoinedRecord := ⟨2, dir.name, grant.admission, retained⟩
    writeRecord (path.withExtension "quiescence") (toJson record).compress w = .ok () t

/-- A returned failure value takes the same join path as success. This
is an exact criterion at the same final world and retained bytes. -/
public theorem Entered.returned {action : IO (Except IO.Error String × Option String)}
    {result : Except IO.Error String} {retained : Option String} {v : Token}
    (entry : Entered dir grant path s u)
    (finished : action u = .ok (result, retained) v) :
    dir.runRetaining grant action s = .ok (some result) t ↔
      JoinRecorded dir grant path retained v t := by
  obtain ⟨k, found, won⟩ := entry
  unfold DecisionTarget at found
  unfold Boundary.runRetaining
  rw [io_bind, found]
  dsimp only
  rw [io_bind, won]
  dsimp only
  rw [ite_eq_left rfl, io_bind, finished]
  dsimp only
  constructor
  · intro ok
    obtain ⟨⟨⟩, w, checked, ok⟩ := eio_bind_ok ok
    obtain ⟨⟨⟩, _, written, ok⟩ := eio_bind_ok ok
    obtain ⟨heq, rfl⟩ := eio_pure_ok ok
    cases heq
    exact ⟨w, checked, written⟩
  · rintro ⟨w, checked, written⟩
    rw [EIO.bind_of_ok _ checked, EIO.bind_of_ok _ written]
    exact eio_pure (some result) t

open Hydra.ExecutionAuthority (Attempt Guard Policy Safe)
local notation "Run" => SupervisedExecution.Binding UInt64 UInt64 String

variable {Context Principal Worker Work Resource Physical : Type*}
    {p : Policy Context Principal Worker Work Resource}
    {bind : Physical → Run} {journal : Attempt → Option Run}
    {registered : Launch.Cut Context Physical → Run → Prop}
    {initial before after : Launch.Cut Context Physical} {r : Physical}

/-- Link the actual helper supplying a manager reply to its physical
launch. The adapter supplies the temporal pairing, including the binding
that the unit name alone cannot distinguish. The child can exit nonzero. -/
public theorem ManagerReply.authorized {config : Configuration} {installable : String}
    {mode : BuildMode} {link : Option System.FilePath} {observed : CommandExit}
    {run : Run} (manager : ManagerReply config (buildUnitName run.identity)
      installable mode link observed s t)
    (linked : Run → Physical → IO.Process.SpawnArgs → CommandExit → Token → Token → Token → Token → Prop)
    (supplies : let unit := buildUnitName run.identity
      let args := buildArguments config.nix unit installable mode link
      ∀ output, IO.Process.output (buildService config.systemdRun (buildProgram config) unit args)
        none s = .ok output t → output.exitCode = 0 →
        (Json.parse output.stdout >>= fromJson?) = .ok observed →
        ∃ a b action, linked run r (buildService config.systemdRun (buildProgram config) unit args)
          observed s t a b ∧ buildHelper? args.toList = some action ∧ action a = .ok observed b)
    (history : Relation.ReflTransGen (Launch.Move p bind journal registered) initial before)
    (empty : initial.actual.outstanding = ∅)
    (move : Launch.Move p bind journal registered before after)
    (paired : ∀ cmd a b child, linked run r cmd observed s t a b →
      IO.Process.output (localBuild config.nix installable mode link) none a = .ok child b →
      bind r = run ∧ r ∉ before.actual.live ∧ r ∈ after.actual.live) :
    let unit := buildUnitName run.identity
    let args := buildArguments config.nix unit installable mode link
    (∃ a b child, linked run r (buildService config.systemdRun (buildProgram config) unit args)
      observed s t a b ∧
      IO.Process.output (localBuild config.nix installable mode link) none a = .ok child b ∧
      observed = ⟨unit, child.exitCode.toNat, child.stdout⟩) ∧
    (∃ x y, Relation.ReflTransGen (Launch.Move p bind journal registered) initial x ∧
      Launch.Move p bind journal registered x y ∧ Launch.Issued p bind journal registered x y r ∧
      Relation.ReflTransGen (Launch.Move p bind journal registered) y before) ∧
    bind r = run ∧ journal (attempt run) = some run ∧ Guard p before.ledger (attempt run) .start ∧
      r ∉ after.actual.permissions := by
  obtain ⟨a, b, child, link, call, result⟩ := manager.child (linked run r) supplies
  obtain ⟨same, first, started⟩ := paired _ _ _ _ link call
  obtain ⟨⟨x, y, prefixPath, step, issue, later⟩, allowed, used⟩ :=
    Launch.before_start history empty move started first
  refine ⟨⟨a, b, child, link, call, result⟩, ⟨x, y, prefixPath, step, issue, later⟩, ?_⟩
  refine ⟨same, ?_⟩
  rw [← same]
  exact ⟨issue.recorded, allowed, used⟩

/-- A covered descendant or exercisable delayed start witnesses an
outstanding occurrence at this cut, even after the helper returns. Its
allocation is still held. No earlier alleged drain can satisfy the route
fence and observation conditions for that same physical history. -/
public theorem descendant_held {Route Item : Type*}
    (physical : Run → History Route Item) (cut : Nat)
    (history : Relation.ReflTransGen (Launch.Move p bind journal registered) initial after)
    (empty : initial.actual.outstanding = ∅) (safe : Safe p initial.ledger)
    (covers : ((physical (bind r)).actual cut).outstanding.Nonempty → r ∈ after.actual.outstanding)
    {item : Item} (present : item ∈ ((physical (bind r)).actual cut).outstanding) :
    attempt (bind r) ∈ after.ledger.reservation.held ∧
    journal (attempt (bind r)) = some (bind r) ∧
    ∀ earlier ≤ cut, ¬ (physical (bind r)).Drain earlier := by
  have active := covers ⟨item, present⟩
  have held := (Launch.capacity history empty safe ∅ (by simp)).1 active
  refine ⟨held, (Launch.aligned history empty).1.bound _ active, ?_⟩
  intro earlier le drain
  rw [History.quiet drain cut le] at present
  exact present

/-- A listener recovering one joined run cannot use that join for an
overlapping occurrence. Pair the actual ledger release with its earlier
supervisor callback and the cut containing surviving delegated work. -/
public theorem settle_with_peer {Output Decision Read : Type} {Route Item : Type*}
    {worker : ExecutionAuthority.Worker UInt64 UInt64 String Output Decision}
    {ledger : Hydra.Completion.ReservedStore UInt64 UInt64 String Decision Read}
    {executor : SupervisedExecution.Executor UInt64 UInt64 String Output}
    {peer : Physical} {item : Item} {effect : Nat} {last : Launch.Cut Context Physical}
    (physical : Run → History Route Item)
    (history : Relation.ReflTransGen (Launch.Move p bind journal registered) initial before)
    (empty : initial.actual.outstanding = ∅) (safe : Safe p initial.ledger)
    (both : r ∈ before.actual.outstanding ∧ peer ∈ before.actual.outstanding)
    (route : worker.ReleasesTo ledger)
    (done : worker.settle (bind r).handle s = .ok (.settled true) t)
    (linked : Token → Token → Token → Token → Recovery.Quiescence → Nat → Prop)
    (prior : ∀ u v, ledger.release (bind r).handle.key (bind r).handle.dispatch.assignment u =
        .ok true v →
      ∃ a b receipt cut, linked u v a b receipt cut ∧
        executor.managed.quiesce (bind r).identity (bind r).handle a =
          .ok (some receipt) b ∧ cut ≤ effect ∧
        (∀ closed joined, Calls executor (bind r) a b closed joined →
          closed.binding = joined.binding → joined.fence = closed.reference →
          (physical closed.binding).Drain cut) ∧
        Relation.ReflTransGen (Launch.Move p bind journal registered) before last ∧
        Launch.Move p bind journal registered last after ∧
        attempt (bind r) ∈ last.ledger.reservation.held ∧
        attempt (bind r) ∉ after.ledger.reservation.held ∧
        item ∈ ((physical (bind peer)).actual effect).outstanding ∧
        peer ∈ after.actual.outstanding) :
    last.ledger.phase (attempt (bind r)) = .quiescent ∧
    attempt (bind r) ∈ before.ledger.reservation.held ∧
    attempt (bind peer) ∈ before.ledger.reservation.held ∧
    attempt (bind r) ≠ attempt (bind peer) ∧
    ((physical (bind r)).actual effect).outstanding = ∅ ∧
    attempt (bind peer) ∈ after.ledger.reservation.held ∧
    journal (attempt (bind peer)) = some (bind peer) ∧
    ∃ u v a b receipt cut closed joined,
      ledger.release (bind r).handle.key (bind r).handle.dispatch.assignment u = .ok true v ∧
      linked u v a b receipt cut ∧ cut ≤ effect ∧
      executor.managed.quiesce (bind r).identity (bind r).handle a = .ok (some receipt) b ∧
      Calls executor (bind r) a b closed joined ∧
      SupervisedExecution.check (bind r) closed joined = some receipt ∧
      ∀ fence, SupervisedExecution.check (bind peer) fence joined = none := by
  obtain ⟨u, v, released, _⟩ :=
    (ExecutionAuthority.Worker.settlement_effect done).released_now (Confirmed := True)
  have call := released.at_ledger route
  obtain ⟨a, b, receipt, cut, link, ok, le, meaning, steps, move, old, gone, present, active⟩ :=
    prior u v call
  have path := history.trans steps
  have stable := Hydra.ExecutionAuthority.safe_history p (Launch.aligned path empty).2 safe
  have phase := Hydra.ExecutionAuthority.release_requires_quiescence p move.step _ old gone stable
  have quiet := (managed_quiet (b := bind r) ok physical cut meaning).2 effect le
  have different : bind r ≠ bind peer := by
    intro eq
    rw [eq] at quiet
    rw [quiet] at present
    exact present
  have distinct : attempt (bind r) ≠ attempt (bind peer) := fun eq =>
    different (congrArg bind ((Launch.aligned history empty).1.distinct both.1 both.2 eq))
  have held := (Launch.capacity history empty safe ∅ (by simp)).1
  obtain ⟨kept, saved, _⟩ := descendant_held physical effect (path.tail move) empty safe
    (fun _ => active) present
  obtain ⟨closed, joined, calls, accepted⟩ := calls_of_quiesce (b := bind r) ok
  refine ⟨phase, held both.1, held both.2, distinct, quiet, kept, saved,
    u, v, a, b, receipt, cut, closed, joined, call, link, le, ok, calls, accepted, fun fence => ?_⟩
  cases h : SupervisedExecution.check (bind peer) fence joined with
  | none => rfl
  | some q =>
    exact (different ((SupervisedExecution.check_exact accepted).2.1.symm.trans
      (SupervisedExecution.check_exact h).2.1)).elim

end Hydra.Agent.NixExecutionBoundary
