module

public import HydraCompletionPostgres.ResourceReserved.Launch
import all HydraCompletionPostgres.ResourceReserved.Launch
import all HydraCompletionPostgres.ResourceReserved
import all HydraCompletionPostgres.Launch
import all HydraCompletionPostgres.Evidence
import all HydraCompletionSql.Codec
import HydraFoundationProof.WP
public import HydraCompletionSqlLaws.Codec

namespace Hydra.Completion.ResourceReservedPostgres.Launch

open Hydra.Agent.Recovery
open Hydra.Agent.RecoveryPostgres
open Hydra.WP Std.WP
local notation "Token" => ST.Internal.Void IO.RealWorld

/-- Grants, success decisions and the launch journal expose one history. -/
public theorem same_history (pool : Pool) :
    ∃ pin, pool.store.lineage = some pin ∧ pool.journal.lineage = some pin :=
  ⟨pool.adapter.lineage, rfl, rfl⟩

variable {pool : Pool} {key : Key} {d : GrantRecovery.Dispatch UInt64 UInt64 String}
    {s t : Token}

/-- An exact reply in the pinned pool transaction. -/
public def Returned (pool : Pool) (sql reply : String) (s t : Token) : Prop :=
  pool.adapter.execute sql false s = .ok reply t

/-- The exact call includes every component of the grant and both parts
of its execution identity. -/
public def ClaimReply (pool : Pool) (key : Key) (d : GrantRecovery.Dispatch UInt64 UInt64 String)
    (id : ExecutionIdentity) (s t : Token) : Prop :=
  let descriptor := bytea (Sql.encodeBlob d.descriptor.toUTF8)
  let boundary := bytea (Sql.encodeBlob id.boundary.toUTF8)
  let occurrence := bytea (Sql.encodeBlob id.occurrence.toUTF8)
  Returned pool s!"
    SELECT {LaunchHistory.named.table}.claim_launch({key.request}, {key.generation}, {d.operation}, {d.claimant},
      '{d.assignment}', {descriptor}, {boundary}, {occurrence});" "acquired" s t

section
set_option experimental.vcgen true

/-- A fresh permission requires the acquisition reply to this exact
occurrence and dispatch in the pool's guarded transaction. -/
public theorem acquired {j : ManagedJournal UInt64 UInt64 String} {id : ExecutionIdentity}
    (exposed : pool.journal.managed = some j)
    (ok : j.claim key d id s = .ok .acquired t) :
    ClaimReply pool key d id s t := by
  simp only [Pool.journal, launchJournal, Option.some.injEq] at exposed
  subst j
  dsimp only at ok
  unfold claimM at ok
  have step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u v : World}
      (hx : (x >>= f) u = .ok b v) : ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
    apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
  have hbind : ∀ {ρ : Type} {m : Type → Type} [Monad m] {α β : Type}
      (x : ReaderT ρ m α) (f : α → ReaderT ρ m β) (r : ρ),
      (x >>= f).run r = (x.run r >>= fun a => (f a).run r) := fun _ _ _ => rfl
  have hread : ∀ {ρ : Type} {m : Type → Type} [Monad m] (r : ρ),
      (read : ReaderT ρ m ρ).run r = pure r := fun _ => rfl
  have hlift : ∀ {ρ : Type} {m : Type → Type} [Monad m] {α : Type} (x : m α) (r : ρ),
      (liftM x : ReaderT ρ m α).run r = x := fun _ _ => rfl
  have hpure_rdr : ∀ {ρ : Type} {m : Type → Type} [Monad m] {α : Type} (a : α) (r : ρ),
      (pure a : ReaderT ρ m α).run r = pure a := fun _ _ => rfl
  have hthrow_rdr : ∀ {ρ : Type} {α : Type} (e : IO.Error) (r : ρ),
      (throw e : ReaderT ρ IO α).run r = throw e := fun _ _ => rfl
  simp only [hbind, hread, hlift, pure_bind] at ok
  have pure_ok_iff {α : Type} (a b : α) (u v : World) :
      (pure a : IO α) u = .ok b v ↔ a = b ∧ u = v := by
    constructor
    · intro h; apply Triple.of_ok h; vcgen <;> subst_vars <;> rfl
    · rintro ⟨rfl, rfl⟩; exact Triple.ok_of (by vcgen)
  have throw_ok_false {α : Type} (e : IO.Error) (b : α) (u v : World) :
      (throw e : IO α) u = .ok b v → False := by
    intro h; apply Triple.of_ok h; vcgen
  obtain ⟨descriptor, w1, hdesc, ok⟩ := step ok
  have hd : descriptor = Sql.encodeBlob d.descriptor.toUTF8 ∧ w1 = s := by
    unfold Sql.encodeDispatchDescriptor at hdesc
    split at hdesc
    · obtain ⟨_, _, hthrow, _⟩ := step hdesc
      exact (throw_ok_false _ _ _ _ hthrow).elim
    · obtain ⟨h1, h2⟩ := (pure_ok_iff ..).mp hdesc
      exact ⟨h1.symm, h2.symm⟩
  obtain ⟨rfl, hw1⟩ := hd
  subst w1
  obtain ⟨boundary, w2, hbd, ok⟩ := step ok
  have hb : boundary = bytea (Sql.encodeBlob id.boundary.toUTF8) ∧ w2 = s := by
    unfold encodePart at hbd
    split at hbd
    · obtain ⟨_, _, hthrow, _⟩ := step hbd
      exact (throw_ok_false _ _ _ _ hthrow).elim
    · obtain ⟨h1, h2⟩ := (pure_ok_iff ..).mp hbd
      exact ⟨h1.symm, h2.symm⟩
  obtain ⟨rfl, hw2⟩ := hb
  subst w2
  obtain ⟨occurrence, w3, hocc, ok⟩ := step ok
  have ho : occurrence = bytea (Sql.encodeBlob id.occurrence.toUTF8) ∧ w3 = s := by
    unfold encodePart at hocc
    split at hocc
    · obtain ⟨_, _, hthrow, _⟩ := step hocc
      exact (throw_ok_false _ _ _ _ hthrow).elim
    · obtain ⟨h1, h2⟩ := (pure_ok_iff ..).mp hocc
      exact ⟨h1.symm, h2.symm⟩
  obtain ⟨rfl, hw3⟩ := ho
  subst w3
  obtain ⟨answer, w4, hans, ok⟩ := step ok
  have ha : answer = "acquired" ∧ w4 = t := by
    split at ok <;> first
      | (rw [hpure_rdr] at ok; obtain ⟨h1, h2⟩ := (pure_ok_iff ..).mp ok; first | exact ⟨rfl, h2⟩ | cases h1)
      | (rw [hthrow_rdr] at ok; exact (throw_ok_false _ _ _ _ ok).elim)
  obtain ⟨rfl, hw4⟩ := ha
  subst w4
  exact hans

/-- The exact replay call received the retained success reply
for the supplied claimant, assignment and unmodified reference bytes. -/
public def ReplayReply (pool : Pool) (key : Key) (claimant : UInt64)
    (assignment : Authorized.Assignment) (value : ByteArray) (s t : Token) : Prop :=
  let reference := s!"decode('{Sql.encodeBlob value}', 'hex')"
  Returned pool s!"
    SELECT {ResourceReservedPostgres.table}.resolve_recoverable_request({key.request}, {key.generation}, {claimant},
      '{assignment}', '{Sql.outcomeName (Evidenced.Decision.succeeded value).status}', {reference})" "already-committed" s t

/-- Only the exact replay reply can confirm an existing success. -/
public theorem replay {claimant : UInt64} {assignment : Authorized.Assignment} {value : ByteArray}
    (ok : pool.store.resolve key claimant assignment (.succeeded value) s = .ok .alreadyCommitted t) :
    ReplayReply pool key claimant assignment value s t := by
  simp only [Pool.store, Postgres.Evidence.resolve] at ok
  apply Triple.of_ok ok
  unfold Sql.parseAuthorizedResolveResult
  vcgen <;> simp_all [ReplayReply, Returned]

/-- A settlement targets only one held grant of this generation with the
specified assignment. It reports exactly one updated row. -/
public def SettlementReply (pool : Pool) (key : Key) (assignment : Authorized.Assignment)
    (s t : Token) : Prop :=
  Returned pool (lock ++ s!"
    WITH settled AS (
      UPDATE {table}.slot_grants AS s SET held = false FROM {table}.recoverable_grants AS g
      WHERE (s.request_id, s.generation, s.operation) = (g.request_id, g.generation, g.operation)
        AND s.held AND (g.request_id, g.generation) = ({key.request}, {key.generation})
        AND g.assignment::text = '{assignment}' RETURNING 1)
    SELECT count(*) FROM settled") "1" s t

/-- A positive settlement result uses the exact guarded update. A repeat
that updates zero rows cannot count as another release. -/
public theorem released {assignment : Authorized.Assignment}
    (ok : pool.store.release key assignment s = .ok true t) :
    SettlementReply pool key assignment s t := by
  simp only [Pool.store, release] at ok
  apply Triple.of_ok ok
  (vcgen; simp_all [SettlementReply, Returned])

end

end Hydra.Completion.ResourceReservedPostgres.Launch
