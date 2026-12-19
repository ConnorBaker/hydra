module

public import HydraElasticityPostgres.Managed.Registration
public import HydraDirectoryPostgres.ExecutorDirectory.Refresh
public import HydraElasticityPostgres.Managed
import all HydraElasticityPostgres.Managed
import all HydraElasticityPostgres.WarmPool
import HydraFoundationProof.WP
import all HydraElasticityPostgres.Managed.Registration
public import HydraDirectoryPostgresLaws.ExecutorDirectory.Refresh

namespace Hydra.Controller.WarmPool.Postgres.Managed

open Hydra.Sql.Postgres (Transaction)

open Hydra.Agent (WorkerInstance)

open Hydra.WP Std.WP

set_option experimental.vcgen true

private theorem eioBindOk {α β : Type} {x : IO α} {f : α → IO β} {b : β}
    {s t : ST.Internal.Void IO.RealWorld}
    (h : (x >>= f) s = .ok b t) : ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok h
  vcgen
  rename_i a u hx _ _ hf hb ht
  subst hb ht
  exact ⟨a, u, hx, hf⟩

private theorem eioPureEq {α : Type} {a b : α} {s t : ST.Internal.Void IO.RealWorld}
    (h : (pure a : IO α) s = .ok b t) : a = b ∧ s = t := by
  apply Triple.of_ok h
  vcgen
  · assumption
  · assumption

private theorem refreshedWith {mode tx c claimant expected worker address s t}
    (ok : refreshWith mode tx c claimant expected worker address s = .ok true t) :
    ∃ guard sql u v,
      registrationGuard c claimant worker s = .ok guard u ∧
      ExecutorDirectory.Postgres.refreshStatement ⟨"hydra_resource_reserved", c.wireHistory, c.scope⟩
        claimant expected worker address u = .ok sql v ∧
      tx (guard ++ mode ++ sql) false v = .ok "t" t := by
  unfold refreshWith at ok
  obtain ⟨guard, u, guarded, ok⟩ := eioBindOk ok
  obtain ⟨sql, v, formed, sent⟩ := ExecutorDirectory.Postgres.refreshed ok
  exact ⟨guard, sql, u, v, guarded, formed, sent⟩

/-- Success uses one writer invocation with the fleet and actor guard before
the directory comparison for the same claimant and instance. The writer
provides transaction isolation and faithful SQL execution. -/
public theorem refreshed {tx c claimant expected worker address s t}
    (ok : refresh tx c claimant expected worker address s = .ok true t) :
    ∃ guard sql u v,
      registrationGuard c claimant worker s = .ok guard u ∧
      ExecutorDirectory.Postgres.refreshStatement ⟨"hydra_resource_reserved", c.wireHistory, c.scope⟩
        claimant expected worker address u = .ok sql v ∧
      tx (guard ++ sql) false v = .ok "t" t := by
  simpa using refreshedWith ok

/-- Plain observer success also submitted the installation check before
touching the directory, on the writer that locked the fleet and instance. -/
public theorem refreshedPlain {tx c claimant expected worker address s t}
    (ok : refreshPlain tx c claimant expected worker address s = .ok true t) :
    ∃ guard sql u v,
      registrationGuard c claimant worker s = .ok guard u ∧
      ExecutorDirectory.Postgres.refreshStatement ⟨"hydra_resource_reserved", c.wireHistory, c.scope⟩
        claimant expected worker address u = .ok sql v ∧
      tx (guard ++ plainGuard ++ sql) false v = .ok "t" t := by
  exact refreshedWith ok

/-- Every advertised actor came from the admission read, passed the
instance check and reached a confirmed locked comparison without changing
the observed revision argument. -/
public theorem advertised {tx c claimant address check actor s t}
    (ok : advertise tx c claimant address check s = .ok (some actor) t) :
    ∃ directory snapshot a b u v,
      ExecutorDirectory.Postgres.openWith tx ⟨"hydra_resource_reserved", c.wireHistory, c.scope⟩
        s = .ok directory a ∧
      directory.read a = .ok snapshot b ∧
      admitted tx c claimant b = .ok (some actor) u ∧
      check actor u = .ok true v ∧
      refreshPlain tx c claimant (snapshot.revision (.realization claimant)) actor address v = .ok true t := by
  unfold advertise at ok
  obtain ⟨directory, _, opened, ok⟩ := eioBindOk ok
  obtain ⟨snapshot, _, observed, ok⟩ := eioBindOk ok
  obtain ⟨_ | worker, _, gate, ok⟩ := eioBindOk ok
  · cases (eioPureEq ok).1
  dsimp only at ok
  split at ok
  case isFalse => cases (eioPureEq ok).1
  · obtain ⟨_ | _, _, checked, ok⟩ := eioBindOk ok
    · apply Triple.of_ok ok; vcgen
    obtain ⟨_ | _, _, saved, ok⟩ := eioBindOk ok
    · apply Triple.of_ok ok; vcgen
    obtain ⟨eqActor, rfl⟩ := eioPureEq ok
    cases eqActor
    exact ⟨directory, snapshot, _, _, _, _, opened, observed, gate, checked, saved⟩

end Hydra.Controller.WarmPool.Postgres.Managed
