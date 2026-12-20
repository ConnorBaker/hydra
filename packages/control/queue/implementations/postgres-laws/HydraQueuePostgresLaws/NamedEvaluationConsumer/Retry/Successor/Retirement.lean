module

public import HydraQueuePostgres.NamedEvaluationConsumer.Retry.Successor.Retirement
public import HydraQueuePostgres.NamedEvaluationConsumer.Retry.Successor
public import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedEvaluationConsumer.Retry.Successor.Retirement
public import HydraQueuePostgresLaws.NamedEvaluationConsumer
public import HydraQueuePostgresLaws.NamedEvaluationConsumer.Retry
public import HydraQueuePostgresLaws.NamedEvaluationConsumer.Retry.Successor

namespace Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.Successor.Retirement

open Hydra.Completion Hydra.Evaluator RemoteEvaluationWork DurableQueue Hydra.WP Std.WP

local notation "Tx" => Hydra.Sql.Postgres.Transaction

local notation "Config" => PostgresAdmission.Identity.Config

section
set_option experimental.vcgen true

private theorem map_some_ok {ε α β : Type} {f : α → Option β} {x : EIO ε α} {b : β} {s t : World}
    (h : (OptionT.mk (f <$> x)).run s = .ok (some b) t) :
    ∃ a, x s = .ok a t ∧ f a = some b := by
  change (f <$> x) s = .ok (some b) t at h
  rw [map_eq_pure_bind] at h
  obtain ⟨a, _, hx, hp⟩ := EIO.bind_ok h
  obtain ⟨hf, rfl⟩ := EIO.pure_ok hp
  exact ⟨a, hx, hf⟩

private theorem prelaunch_seal_ok {ε α β γ δ : Type} [ToString ε]
    {v : Except ε PUnit} {p : EIO IO.Error (Except α β)} {q : EIO IO.Error (Except γ (Option δ))}
    {a : PUnit} {s u1 u2 u3 : World} {reply : β} {report : δ}
    (h1 : (OptionT.lift (IO.ofExcept v)).run s = .ok (some a) u1)
    (h2 : (OptionT.mk (m := EIO IO.Error) (Except.toOption <$> p)).run u1 = .ok (some reply) u2)
    (h3 : (OptionT.mk (m := EIO IO.Error) ((fun r => (Except.toOption r).join) <$> q)).run u2 =
      .ok (some report) u3) :
    v = .ok () ∧ p s = .ok (.ok reply) u2 ∧ q u2 = .ok (.ok (some report)) u3 := by
  obtain ⟨hval, rfl⟩ := IO.ofExcept_ok (OptionT.lift_some h1)
  obtain ⟨r1, h2', h2eq⟩ := map_some_ok h2
  rcases r1 with _ | _ <;> simp [Except.toOption] at h2eq
  cases h2eq
  obtain ⟨r2, h3', h3eq⟩ := map_some_ok h3
  rcases r2 with _ | (_ | _) <;> simp [Except.toOption] at h3eq
  cases h3eq
  exact ⟨hval, h2', h3'⟩

/-- Trace a positive retirement observation to the exact prelaunch
response and attributed terminal. An occupied attempt additionally needs
the independent whole-attempt check. -/
public theorem confirmed {id : JournalAuthority.Id} {route : Protected ε id}
    {work authority decode quiescent call assignment evidence} {s t : World}
    (ok : confirm route work authority decode quiescent call assignment s = .ok (some evidence) t) :
    ∃ reply report u v,
      (request work).validate = .ok () ∧
      route.prelaunch (request work) s = .ok (.ok reply) u ∧
      observeSeal decode (.bound route authority) call assignment u = .ok (.ok (some report)) v ∧
      (match evidence with
      | .fenced => (reply.value = .created ∨ reply.value = .replayed) ∧ sealedUnused report = true ∧ v = t
      | .joined => reply.value = .occupied ∧ sealedJoined report = true ∧ quiescent report v = .ok true t) := by
  apply Triple.of_OptionT_some ok
  unfold confirm
  vcgen
  all_goals try (exfalso; grind)
  · subst_vars
    obtain ⟨hval, h2', h3'⟩ := prelaunch_seal_ok ‹_› ‹_› ‹_›
    obtain ⟨hguard, rfl⟩ := OptionT.guard_some (ε := IO.Error) ‹_›
    exact ⟨_, _, _, _, hval, h2', h3', .inl ‹_›, hguard, rfl⟩
  · subst_vars
    obtain ⟨hval, h2', h3'⟩ := prelaunch_seal_ok ‹_› ‹_› ‹_›
    obtain ⟨hguard, rfl⟩ := OptionT.guard_some (ε := IO.Error) ‹_›
    exact ⟨_, _, _, _, hval, h2', h3', .inr ‹_›, hguard, rfl⟩
  · subst_vars
    obtain ⟨hval, h2', h3'⟩ := prelaunch_seal_ok ‹_› ‹_› ‹_›
    obtain ⟨hguard1, htok1⟩ := OptionT.guard_some (ε := IO.Error) (p := sealedJoined _ = true) ‹_›
    obtain ⟨hb, htok2⟩ := OptionT.guard_some (ε := IO.Error) (p := _ = true) ‹_›
    subst htok1 htok2 hb
    exact ⟨_, _, _, _, hval, h2', h3', ‹_›, hguard1, ‹_›⟩
  · exact False.elim (OptionT.fail_EIO_some_absurd ‹_›)

/-- If Begin won, the same response cannot witness an unused fence.
A positive retirement has to observe whole-attempt quiescence. -/
public theorem occupied_requires_join {id : JournalAuthority.Id} {route : Protected ε id}
    {work authority decode quiescent call assignment evidence} {s u t : World} {reply}
    (observed : route.prelaunch (request work) s = .ok (.ok reply) u)
    (occupied : reply.value = .occupied)
    (ok : confirm route work authority decode quiescent call assignment s = .ok (some evidence) t) :
    evidence = .joined ∧ ∃ report v,
      observeSeal decode (.bound route authority) call assignment u = .ok (.ok (some report)) v ∧
      sealedJoined report = true ∧ quiescent report v = .ok true t := by
  obtain ⟨actual, report, a, v, _, same, terminal, facts⟩ := confirmed ok
  cases observed.symm.trans same
  cases evidence with
  | fenced => simp [occupied] at facts
  | joined => exact ⟨rfl, report, v, terminal, facts.2⟩

/-- Every release follows a checked exact successor, an independently
authorized cancellation, confirmed retirement, and the exact cancellation
decision. The physical and ledger callbacks must serve their protected histories. -/
public theorem retired {source writer : Tx} {c : Config} {routes : Array (Endpoint ε)}
    {decode quiescent authorized intent} {row : HeldRound.Grant (role routes) c.pin}
    {s t : World} {evidence decision released}
    (ok : cancel source writer c routes decode quiescent authorized intent row s =
      .ok (.retired evidence decision released) t) :
    let roster := PostgresAdmission.Identity.scope source writer c
    let tx := PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer roster) roster
    ∃ history id, ∃ (route : Protected ε id) (work : Descriptor),
      ∃ (exact : work.authority = id.val), ∃ store a b d e f g,
      recover source writer c intent s = .ok (some history) a ∧
      select routes history row = some (.bound route) ∧
      authorized row.call row.assignment a = .ok true b ∧
      ResourceReservedPostgres.reopen tx c.pool c.limits c.pin.identity b = .ok store d ∧
      NamedCapacity.confirm store (.bound route) row.call d = .ok (.ok (work, row.assignment)) e ∧
      confirm route work exact decode quiescent row.call row.assignment e = .ok (some evidence) f ∧
      store.authority.resolve row.call.key route.claimant row.assignment .cancelled f = .ok decision.val g ∧
      store.authority.release row.call.key row.assignment g = .ok released t := by
  apply Triple.of_ok ok
  unfold cancel
  vcgen
  all_goals try (exfalso; grind)
  rename_i hres htok
  cases hres
  simp only [beq_iff_eq] at *
  subst_vars
  dsimp [transaction] at *
  exact ⟨_, _, _, _, by assumption, _, _, _, _, _, _, _, by assumption, by assumption,
    by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩

end

end Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.Successor.Retirement
