module

public import HydraCompletionPostgres.Store
public import HydraAuthority.Discovery
public import HydraCompletionApi.Store
public import HydraCompletionPostgres.Gate
public import HydraCompletionPostgres.ResourceReserved
public import HydraSqlPostgres.Transaction
public import HydraSqlPostgres.Codec
public import HydraCompletionSql.Codec
import all HydraCompletionPostgres.Store
import all HydraCompletionPostgres.Reserved
import all HydraCompletionPostgres.ResourceReserved
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionPostgres.Launch
import all HydraCompletionPostgres.Evidence
import all HydraCompletionSql.Codec
import HydraSemantics.KeysetScan
public import HydraFoundationProof.WP
public import HydraCompletionSqlLaws.Codec

namespace Hydra.Completion.Postgres

open Hydra.WP Std.WP

section
set_option experimental.vcgen true

/-- Both basic operations use the supplied writer runner. -/
public theorem basic_queries {execute : String → IO String} {store : Store} {s t : World}
    (opened : openStoreWith execute s = .ok store t) :
    (∀ k, store.read k = (execute (readStatement k) >>= Sql.parseObservation)) ∧
    ∀ k d, store.resolve k d = (execute (basicResolution k d) >>= Sql.parseResolveResult) := by
  apply Triple.of_ok opened; unfold openStoreWith
  have h := Sql.basic_store_queries
    (fun k => execute (readStatement k))
    (fun k d => execute (basicResolution k d))
    (readUsing execute "hydra_completion.requests")
    (resolve execute)
    (fun _ => rfl) (fun _ _ => rfl)
  vcgen <;> subst_vars
  · exact h.1 _
  · exact h.2 _ _

end

end Hydra.Completion.Postgres

namespace Hydra.Completion.ResourceReservedPostgres.Decision

open Lean (Json fromJson?)
open Hydra.Completion.ResourceReservation (Limit)
open Hydra.WP Std.WP

section
set_option experimental.vcgen true

/-- Successful point reads check assignment and comparison consistency. -/
public theorem read_consistent {tx : Hydra.Sql.Postgres.Transaction} {pin : LedgerLineage}
    {pool : String} {limits : Array Limit} {call : Call} {mode : Mode} {result : View}
    {s t : World}
    (ok : read tx pin pool limits call mode s = .ok result t) :
    consistent call result := by
  apply Triple.of_ok ok; unfold read; vcgen; grind

end

/-- A granted receipt identifies either the exact current call with its
own physical hold, or a strictly older comparison. The older comparison's
hold is observable independently of the current winner's settlement. -/
public theorem granted {call : Call} {view : View} {a : Nat}
    (ok : consistent call view) (receipt : view.receipt = some (.recorded (.granted a))) :
    ∃ g, view.winner = some g ∧ view.entry.assignment = some g.row.assignment ∧
      ((g.row.call = call ∧ a = g.row.assignment ∧ view.charged = some g.held) ∨
       (g.row.call.operation ≠ call.operation ∧ a < g.row.assignment ∧ view.charged.isSome)) := by
  cases winner : view.winner with
  | none => simp [consistent, receipt, winner] at ok
  | some g =>
    simp only [consistent, receipt, winner, Option.map_some, Option.any_some, Bool.and_eq_true, beq_iff_eq] at ok
    refine ⟨g, rfl, ok.1.1, ?_⟩
    by_cases same : g.row.call.operation = call.operation <;> [left; right] <;> simp_all [and_assoc]

end Hydra.Completion.ResourceReservedPostgres.Decision

namespace Hydra.Completion.ResourceReservedPostgres.Launch

open Hydra.Agent.Recovery Hydra.Agent.RecoveryPostgres Hydra.WP Std.WP

variable {pool : Pool} {key : Key} {d : GrantRecovery.Dispatch UInt64 UInt64 String}
    {s t : World}

/-- An exact reply in the pinned pool transaction. -/
public def Returned (pool : Pool) (sql reply : String) (s t : World) : Prop :=
  pool.adapter.execute sql false s = .ok reply t

/-- The exact call includes every component of the grant and both parts
of its execution identity. -/
public def ClaimReply (pool : Pool) (key : Key) (d : GrantRecovery.Dispatch UInt64 UInt64 String)
    (id : ExecutionIdentity) (s t : World) : Prop :=
  let descriptor := (Hydra.Sql.Postgres.PgHex.ofBytes d.descriptor.toUTF8).sqlBytea
  let boundary := (Hydra.Sql.Postgres.PgHex.ofBytes id.boundary.toUTF8).sqlBytea
  let occurrence := (Hydra.Sql.Postgres.PgHex.ofBytes id.occurrence.toUTF8).sqlBytea
  Returned pool s!"
    SELECT {LaunchHistory.named.table}.claim_launch({key.request}, {key.generation}, {d.operation}, {d.claimant},
      '{d.assignment}', {descriptor}, {boundary}, {occurrence});" "acquired" s t

section
set_option experimental.vcgen true

private theorem bytea_encode_ok {b : ByteArray} {out : String} {s t : World}
    (h : bytea (Sql.encodeBlob b) s = .ok out t) :
    out = (Hydra.Sql.Postgres.PgHex.ofBytes b).sqlBytea ∧ s = t := by
  unfold bytea at h
  rw [Hydra.Sql.Postgres.PgHex.parse_ofBytes, IO.ofExcept_ok_eq (ε := String)] at h
  rw [map_eq_pure_bind] at h
  obtain ⟨v, _, hv, hp⟩ := EIO.bind_ok h
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok hv
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok hp
  exact ⟨rfl, rfl⟩

private theorem encode_descriptor_ok {x : String} {out : String} {s t : World}
    (h : Sql.encodeDispatchDescriptor x s = .ok out t) :
    out = Sql.encodeBlob x.toUTF8 ∧ s = t := by
  apply Triple.of_ok h
  unfold Sql.encodeDispatchDescriptor
  vcgen
  · simp_all; subst_vars; rfl
  · assumption

private theorem part_ok {x : String} {out : String} {s t : World}
    (h : encodePart x s = .ok out t) :
    out = (Hydra.Sql.Postgres.PgHex.ofBytes x.toUTF8).sqlBytea ∧ s = t := by
  unfold encodePart at h
  obtain ⟨hex, u, h1, h2⟩ := EIO.bind_ok h
  have ⟨hhex, hu⟩ : hex = Sql.encodeBlob x.toUTF8 ∧ s = u := by
    apply Triple.of_ok h1
    unfold Sql.encodeLaunchPartHex
    vcgen
    · simp_all; subst_vars; rfl
    · assumption
  subst hhex hu
  exact bytea_encode_ok h2

/-- A fresh permission requires the acquisition reply to this exact
occurrence and dispatch in the pool's guarded transaction. -/
public theorem acquired {j : ManagedJournal UInt64 UInt64 String} {id : ExecutionIdentity}
    (exposed : pool.journal.managed = some j)
    (ok : j.claim key d id s = .ok .acquired t) :
    ClaimReply pool key d id s t := by
  simp only [Pool.journal, launchJournal, Option.some.injEq] at exposed; subst j; dsimp only at ok
  change (claimM key d id).run ⟨.named, pool.adapter.execute⟩ s = .ok .acquired t at ok
  unfold claimM ReaderT.run at ok
  dsimp only [bind, ReaderT.bind, read, readThe, MonadReaderOf.read, liftM, monadLift, MonadLift.monadLift, pure, ReaderT.pure] at ok
  obtain ⟨env, s0, henv, ok⟩ := EIO.bind_ok ok
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok henv
  obtain ⟨raw, s1, hraw, ok⟩ := EIO.bind_ok ok
  obtain ⟨rfl, rfl⟩ := encode_descriptor_ok hraw
  obtain ⟨desc, s2, hdesc, ok⟩ := EIO.bind_ok ok
  obtain ⟨rfl, rfl⟩ := bytea_encode_ok hdesc
  obtain ⟨bnd, s3, hbnd, ok⟩ := EIO.bind_ok ok
  obtain ⟨rfl, rfl⟩ := part_ok hbnd
  obtain ⟨occ, s4, hocc, ok⟩ := EIO.bind_ok ok
  obtain ⟨rfl, rfl⟩ := part_ok hocc
  obtain ⟨ans, s5, hans, hparse⟩ := EIO.bind_ok ok
  unfold Sql.parseClaim at hparse
  split at hparse <;> first
    | (obtain ⟨_, rfl⟩ := EIO.pure_ok hparse; exact hans)
    | (obtain ⟨h, _⟩ := EIO.pure_ok hparse; cases h)
    | (rw [EIO.throw_eq] at hparse; cases hparse)

/-- The exact replay call received the retained success reply
for the supplied claimant, assignment and unmodified reference bytes. -/
public def ReplayReply (pool : Pool) (key : Key) (claimant : UInt64)
    (assignment : Authorized.Assignment) (value : ByteArray) (s t : World) : Prop :=
  let reference := Hydra.Sql.Postgres.sqlBytes value
  Returned pool s!"
    SELECT {ResourceReservedPostgres.table}.resolve_recoverable_request({key.request}, {key.generation}, {claimant},
      '{assignment}', '{Sql.outcomeName (Evidenced.Decision.succeeded value).status}', {reference})" "already-committed" s t

/-- Only the exact replay reply can confirm an existing success. -/
public theorem replay {claimant : UInt64} {assignment : Authorized.Assignment} {value : ByteArray}
    (ok : pool.store.resolve key claimant assignment (.succeeded value) s = .ok .alreadyCommitted t) :
    ReplayReply pool key claimant assignment value s t := by
  simp only [Pool.store, ReservedPostgres.mkStore, Postgres.Evidence.resolve] at ok
  apply Triple.of_ok ok; unfold Sql.parseAuthorizedResolveResult; vcgen <;> simp_all [ReplayReply, Returned]

/-- A settlement targets only one held grant of this generation with the
specified assignment. It reports exactly one updated row. -/
public def SettlementReply (pool : Pool) (key : Key) (assignment : Authorized.Assignment)
    (s t : World) : Prop :=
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
  simp only [Pool.store, ReservedPostgres.mkStore, release] at ok; apply Triple.of_ok ok; (vcgen; simp_all [SettlementReply, Returned])

end

end Hydra.Completion.ResourceReservedPostgres.Launch

namespace Hydra.Completion.ResourceReservedPostgres.HeldPage

open Hydra.WP Std.WP

/-- A returned page retains the exact ordered calls and assignments and
the same window. Even an empty page requires a matching ledger and pool. -/
private theorem checked_ok {w : Window} {after : Option Position} {limit : Nat}
    {id : String} {binding : ByteArray} {observed rows : List Row} {next : Option Cursor}
    (ok : checked w after limit id binding observed = .ok (rows, next)) :
    id = w.history ∧ binding = w.binding ∧ rows = observed ∧ rows.length ≤ limit ∧
      (∀ r ∈ rows, w.contains after r ∧ r.exact w) ∧
      rows.IsChain (fun a b => a.position.before b.position = true) ∧
      next = rows.getLast?.map fun r => ⟨w, r.position⟩ := by
  unfold checked at ok; split at ok
  · rename_i pass; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at pass
    cases ok; exact ⟨pass.1.1.1.1, pass.1.1.1.2, rfl, pass.1.1.2, pass.1.2, pass.2, rfl⟩
  · cases ok

section
set_option experimental.vcgen true

/-- Connect a live read to the single checked reader invocation. -/
private theorem read_ok {tx : Hydra.Sql.Postgres.Transaction} {pin : LedgerLineage}
    {pool : String} {limits : Array ResourceReservation.Limit} {lo hi : UInt64} {mode : Mode}
    {after : Option Cursor} {n : Nat} {s t : World} {rows : List Row} {next : Option Cursor}
    (ok : read tx pin pool limits lo hi after n mode s = .ok (rows, next) t) :
    let w := window pin pool limits lo hi mode
    query tx w after n s = .ok ⟨w.history, w.binding, rows⟩ t ∧
      rows.length ≤ n ∧ (∀ r ∈ rows, w.contains (after.map Cursor.position) r ∧ r.exact w) ∧
      next = rows.getLast?.map fun r => ⟨w, r.position⟩ := by
  let w := window pin pool limits lo hi mode; unfold read at ok; split at ok
  · obtain ⟨obs, u, hq, hchk⟩ := EIO.bind_ok ok
    cases hc : checked w (after.map Cursor.position) n obs.history obs.binding obs.rows with
    | error _ => rw [hc] at hchk; exfalso; apply Triple.of_ok hchk; vcgen; simp_all
    | ok res =>
      rw [hc] at hchk; obtain ⟨rfl, rfl⟩ : res = (rows, next) ∧ u = t := by apply Triple.of_ok hchk; vcgen <;> simp_all
      rcases obs with ⟨id, bytes, actual⟩; obtain ⟨rfl, rfl, same, size, exact, _, cursor⟩ := checked_ok hc
      dsimp only at same; rw [← same] at hq; exact ⟨hq, size, exact, cursor⟩
  · exfalso; apply Triple.of_ok ok; vcgen

end

/-- The canonical order of all physical grant rows in one snapshot. -/
public def Ordered (rows : List Row) : Prop :=
  rows.Pairwise fun a b => a.position.before b.position ∧ ¬ b.position.before a.position

/-- Select charged comparisons in the inclusive request interval. The
membership test is independent of the current logical winner. -/
public def inventory (w : Window) (held : Row → Bool) (grants : List Row) : List Row :=
  grants.filter fun r => held r && w.contains none r

/-- Lexicographic key tuple matching the SQLite/PostgreSQL cursor order for `Position.before`. -/
@[expose] public def Position.lexKey (p : Position) : UInt64 × String × String :=
  (p.key.request, toString p.key.generation, toString p.operation)

/-- Lexicographic comparator underlying `Position.before` (left-associated to match `|>.then`). -/
@[expose] public def Position.compareKey (x y : Position) : Ordering :=
  ((compare x.key.request y.key.request).then
    (compare (toString x.key.generation) (toString y.key.generation))).then
    (compare (toString x.operation) (toString y.operation))

private theorem cmp_then_eq_lt {a b : Ordering} :
    a.then b = .lt ↔ a = .lt ∨ (a = .eq ∧ b = .lt) := by
  cases a <;> cases b <;> decide

private theorem cmp_then_eq_eq {a b : Ordering} :
    a.then b = .eq ↔ a = .eq ∧ b = .eq := by
  cases a <;> cases b <;> decide

private theorem cmp_then_swap {a b : Ordering} :
    (a.then b).swap = a.swap.then b.swap := by
  cases a <;> cases b <;> rfl

private theorem cmp_lt_self {α : Type} [Ord α] [Std.OrientedOrd α] (x : α) :
    compare x x = .eq := by
  have h : (compare x x).swap = compare x x := (Std.OrientedCmp.eq_swap (cmp := compare (α := α))).symm
  cases hc : compare x x with
  | lt => rw [hc] at h; cases h
  | eq => rfl
  | gt => rw [hc] at h; cases h

private theorem cmp_trans_lt {α : Type} [Ord α] [Std.TransOrd α] {a b c : α}
    (h1 : compare a b = .lt) (h2 : compare b c = .lt) : compare a c = .lt :=
  Std.TransCmp.lt_trans h1 h2

private theorem cmp_eq_of_eq {α : Type} [Ord α] [Std.OrientedOrd α] [Std.LawfulEqOrd α]
    {a b : α} (h : compare a b = .eq) : a = b :=
  Std.LawfulEqCmp.eq_of_compare h

/-- `Position.compareKey` is a strict oriented comparator (matches `compare` on `lexKey`). -/
public theorem Position.compareKey_swap (x y : Position) :
    (Position.compareKey x y).swap = Position.compareKey y x := by
  rw [Position.compareKey, Position.compareKey, cmp_then_swap, cmp_then_swap,
    ← Std.OrientedCmp.eq_swap (cmp := compare (α := UInt64)),
    ← Std.OrientedCmp.eq_swap (cmp := compare (α := String)),
    ← Std.OrientedCmp.eq_swap (cmp := compare (α := String))]

/-- `Position.before` coincides with `Position.compareKey _ _ = .lt` and thus with the
strict lexicographic ordering on `(request, toString generation, toString operation)`. -/
public theorem Position.before_iff_lex (x y : Position) :
    x.before y = true ↔
      compare x.key.request y.key.request = .lt ∨
      (compare x.key.request y.key.request = .eq ∧
        (compare (toString x.key.generation) (toString y.key.generation) = .lt ∨
          (compare (toString x.key.generation) (toString y.key.generation) = .eq ∧
            compare (toString x.operation) (toString y.operation) = .lt))) := by
  simp only [Position.before, beq_iff_eq, cmp_then_eq_lt, cmp_then_eq_eq]
  constructor
  · rintro ((h | ⟨h1, h2⟩) | ⟨⟨h1, h2⟩, h3⟩)
    · exact .inl h
    · exact .inr ⟨h1, .inl h2⟩
    · exact .inr ⟨h1, .inr ⟨h2, h3⟩⟩
  · rintro (h | ⟨h1, h2 | ⟨h2, h3⟩⟩)
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨h1, h2⟩)
    · exact .inr ⟨⟨h1, h2⟩, h3⟩

/-- Irreflexivity of `Position.before` derived from `Std.OrientedOrd`. -/
public theorem Position.before_irrefl (x : Position) : x.before x = false := by
  rw [Position.before, cmp_lt_self, cmp_lt_self, cmp_lt_self]
  rfl

/-- Asymmetry of `Position.before` derived from `Std.OrientedOrd`. -/
public theorem Position.before_asymm {x y : Position}
    (xy : x.before y = true) : y.before x = false := by
  change (Position.compareKey x y == .lt) = true at xy
  simp only [beq_iff_eq] at xy
  have h : Position.compareKey y x = .gt := by
    rw [← Position.compareKey_swap x y, xy]; rfl
  change (Position.compareKey y x == .lt) = false
  simp [h]

/-- Transitivity of `Position.before` derived from `Std.OrientedOrd`, `Std.TransOrd`, and `Std.LawfulEqOrd`. -/
public theorem Position.before_trans {x y z : Position}
    (xy : x.before y = true) (yz : y.before z = true) : x.before z = true := by
  rw [Position.before_iff_lex] at xy yz ⊢
  rcases xy with h1 | ⟨e1, h2 | ⟨e2, h3⟩⟩
  · rcases yz with g1 | ⟨f1, _⟩
    · exact .inl (cmp_trans_lt h1 g1)
    · exact .inl (by rwa [← cmp_eq_of_eq f1])
  · rcases yz with g1 | ⟨f1, g2 | ⟨f2, _⟩⟩
    · exact .inl (by rwa [cmp_eq_of_eq e1])
    · exact .inr ⟨by rwa [cmp_eq_of_eq e1], .inl (cmp_trans_lt h2 g2)⟩
    · exact .inr ⟨by rwa [cmp_eq_of_eq e1], .inl (by rwa [← cmp_eq_of_eq f2])⟩
  · rcases yz with g1 | ⟨f1, g2 | ⟨f2, g3⟩⟩
    · exact .inl (by rwa [cmp_eq_of_eq e1])
    · exact .inr ⟨by rwa [cmp_eq_of_eq e1], .inl (by rwa [cmp_eq_of_eq e2])⟩
    · exact .inr ⟨by rwa [cmp_eq_of_eq e1], .inr ⟨by rwa [cmp_eq_of_eq e2], cmp_trans_lt h3 g3⟩⟩

/-- Pagination on a single ordered inventory neither skips nor duplicates a
grant. The provider must show its statement returns the indicated prefix.
A later statement may see a different inventory after release or admission. -/
private theorem continuation {w : Window} {held : Row → Bool} {grants : List Row}
    (ordered : Ordered grants) (n m : Nat) {r : Row}
    (last : ((inventory w held grants).take n).getLast? = some r) :
    let items := inventory w held grants
    items.take n ++ ((items.filter fun b => r.position.before b.position).take m) =
      items.take (n + m) :=
  Hydra.Semantics.KeysetScan.take_add_filter_lt (fun a b => a.position.before b.position)
    (inventory w held grants) n m (fun x => Position.before_irrefl x.position)
    ((List.Pairwise.filter _ ordered).imp fun h => ⟨h.1, Bool.eq_false_iff.mpr h.2⟩) last

/-- The SQL correspondence obligation for this call. The snapshot supplies
the original successful comparisons and the physical holds in this history.
The SQL projection must preserve their association and ordered prefix. -/
public def Reflects (tx : Hydra.Sql.Postgres.Transaction) (w : Window) (after : Option Cursor) (n : Nat)
    (s t : World) (held : Row → Bool) (grants : List Row) : Prop :=
  ∀ observed, query tx w after n s = .ok observed t →
    observed.rows = ((inventory w held grants).filter fun r =>
      after.all (fun c => c.position.before r.position)).take n

/-- Two successful reads over the same ordered inventory return its
combined prefix. Changing holds can invalidate a common snapshot.
Independent statement snapshots alone do not imply both prefix equations. -/
public theorem pages {tx : Hydra.Sql.Postgres.Transaction} {pin : LedgerLineage} {pool : String}
    {limits : Array ResourceReservation.Limit} {lo hi : UInt64} {mode : Mode} {n m : Nat} {s t u v : World}
    {rows rest : List Row} {cursor : Cursor} {next : Option Cursor} {held : Row → Bool} {grants : List Row}
    (ordered : Ordered grants) (first : read tx pin pool limits lo hi none n mode s = .ok (rows, some cursor) t)
    (second : read tx pin pool limits lo hi (some cursor) m mode u = .ok (rest, next) v)
    (prefix₁ : Reflects tx (window pin pool limits lo hi mode) none n s t held grants)
    (prefix₂ : Reflects tx (window pin pool limits lo hi mode) (some cursor) m u v held grants) :
    rows ++ rest = (inventory (window pin pool limits lo hi mode) held grants).take (n + m) := by
  obtain ⟨observed, _, _, saved⟩ := read_ok first
  have left := prefix₁ _ observed; have right := prefix₂ _ (read_ok second).1
  simp only [Option.all_none, List.filter_true] at left; simp only [Option.all_some] at right
  obtain ⟨last, lastEq, rfl⟩ := Option.map_eq_some_iff.mp saved.symm
  rw [left] at lastEq ⊢; rw [right]; exact continuation ordered n m lastEq

end Hydra.Completion.ResourceReservedPostgres.HeldPage
