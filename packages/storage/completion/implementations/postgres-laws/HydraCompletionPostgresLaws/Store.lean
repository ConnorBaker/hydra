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
import all HydraCompletionPostgres.ResourceReserved
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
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
  apply Triple.of_ok opened; unfold openStoreWith; vcgen <;> subst_vars
  · exact (Sql.mkBasicStore_queries _ _ _).1 _
  · exact (Sql.mkBasicStore_queries _ _ _).2 _ _

end

end Hydra.Completion.Postgres

namespace Hydra.Completion.ResourceReservedPostgres.Decision

open Lean (Json fromJson?)
open Hydra.Completion.ResourceReservation (Limit)
open Hydra.WP Std.WP

section
set_option experimental.vcgen true

/-- For an aligned comparison, decoding the shared header then its row
has exactly the point decoder's outcome, including an invalid receipt.
This assumes a single SQL snapshot supplied those JSON fields. -/
public theorem parse_shared {w key status current decode s t} {call : Call}
    (header : parseHeader w key status current s = .ok decode t) (same : call.key = key)
    {answer : String} {comparison original : Json} (nonempty : answer.isEmpty = false)
    (wire : Json.parse answer = .ok (.arr #[status, current, comparison, original])) :
    parse w call answer s = decode call comparison original t := by
  unfold parse
  subst key
  rw [ite_eq_right (by simp only [nonempty, Bool.false_eq_true, not_false_eq_true]), wire]
  have parsed : IO.ofExcept (Except.ok (.arr #[status, current, comparison, original]) : Except String Json) s =
      .ok (.arr #[status, current, comparison, original]) s := by apply Triple.ok_of; vcgen <;> grind
  refine (EIO.bind_of_ok _ parsed).trans ?_
  exact EIO.bind_of_ok (fun read => read call comparison original) header

private theorem grant_bit {w k json g} (parsed : parseGrant w k json = .ok (some g)) :
    ∃ row held, json.getArr? = .ok #[row, held] ∧ (fromJson? held : Except String Bool) = .ok g.held := by
  delta parseGrant at parsed
  split at parsed
  · cases parsed
  obtain ⟨⟨xs⟩, arr, rest⟩ := Except.bind_ok parsed
  match xs with
  | [row, held] =>
    refine ⟨row, held, arr, ?_⟩
    obtain ⟨_, _, rest⟩ := Except.bind_ok rest
    obtain ⟨_, bit, rest⟩ := Except.bind_ok rest
    dsimp only at rest
    split at rest <;> cases rest
    exact bit
  | [] | [_] | _::_::_::_ => contradiction

/-- A granted comparison's charge is the hold in the original grant field,
not necessarily the winner's. The statement must supply those fields faithfully. -/
public theorem original_hold {w key status current decode s t} {call : Call}
    {comparison original : Json} {u v : World} {view : View} {a : Nat}
    (header : parseHeader w key status current s = .ok decode t)
    (ok : decode call comparison original u = .ok view v)
    (granted : view.receipt = some (.recorded (.granted a))) :
    ∃ row held, original.getArr? = .ok #[row, held] ∧
      view.charged = (fromJson? held : Except String Bool).toOption ∧ view.charged.isSome := by
  suffices ∃ grant, parseGrant w key original = .ok (some grant) ∧ grant.row.call = call ∧
      grant.row.assignment = a ∧ view.charged = some grant.held by
    obtain ⟨grant, parsed, _, _, same⟩ := this
    obtain ⟨row, held, arr, bit⟩ := grant_bit parsed
    exact ⟨row, held, arr, by rw [same, bit]; rfl, by simp [same]⟩
  unfold parseHeader at header
  obtain ⟨_, _, _, next⟩ := EIO.bind_ok header
  obtain ⟨_, _, _, win⟩ := EIO.bind_ok next
  obtain ⟨_, _, _, finish⟩ := EIO.bind_ok win
  obtain ⟨rfl, _⟩ := EIO.pure_ok finish
  apply Triple.of_ok ok
  vcgen
  all_goals grind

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
