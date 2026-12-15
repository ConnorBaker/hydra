module

public import HydraAuthority.AuthorityHandoff
public import HydraAuthority.CompletionJournal
public import HydraCompletionPostgres.Launch
public import HydraCompletionSql.Codec
public import HydraCompletionApi.GrantRecovery.Assignment
import all HydraAuthority.AuthorityHandoff
import all HydraAuthority.CompletionJournal
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionPostgres.Launch
import all HydraCompletionPostgres.Reserved
import all HydraCompletionPostgres.Store
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

namespace Hydra.Agent.RecoveryPostgres

open Hydra.Completion

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Locator" => IO (Option (Promotion.Route × IO.Process.SpawnArgs))
local notation "Dispatch" => GrantRecovery.Dispatch UInt64 UInt64 String

variable {scope pool : String} {locate : Locator} {slots : UInt64}
  {store : ReservedStore} {journal : Recovery.Journal UInt64 UInt64 String}
  {start opened : Token}

/-- The transaction selected for one current dispatch read, including
admission of its exact route, the winning operation and that operation's hold. -/
public def dispatchTransaction (scope : String) (route : Promotion.Route)
    (client : IO.Process.SpawnArgs) (key : Key) : IO String :=
  let table := "hydra_reserved_launch_completion"
  let winner := s!"
    JOIN {table}.recoverable_grants AS g
      ON (r.request_id, r.generation, r.winning_operation) = (g.request_id, g.generation, g.operation)"
  let held := s!"
    JOIN {table}.slot_grants AS s
      ON (g.request_id, g.generation, g.operation) = (s.request_id, s.generation, s.operation)
      AND s.held"
  let command := s!"SELECT COALESCE((
    SELECT concat(g.operation, ':', g.claimant, ':', g.assignment, ':', encode(g.descriptor, 'hex'))
    FROM {table}.recoverable_requests AS r {winner} {held}
    WHERE (r.request_id, r.generation) = ({key.request}, {key.generation}) AND r.state = 'pending'
  ), 'none')"
  Hydra.Sql.Postgres.transactionOn client
    s!"SET LOCAL statement_timeout = '20s'; SET LOCAL lock_timeout = '10s';
    {Postgres.Gate.admissionStatement scope route}
    {command}" false

private theorem pure_ok {α : Type} (x : α) (s : Token) :
    (pure x : IO α) s = .ok x s := rfl

private theorem throw_error {α : Type} (e : IO.Error) (s : Token) :
    (throw e : IO α) s = .error e s := rfl

private theorem dispatch_eq
    (init : openWith (.routed scope locate) pool slots start = .ok (store, journal) opened)
    (k : Key) :
    store.dispatch k =
      ((do
        let some (route, client) ← locate
          | throw (IO.userError "PostgreSQL authority has no active route")
        dispatchTransaction scope route client k) >>= Sql.parseDispatch) := by
  unfold openWith at init
  obtain ⟨_, _, _, h⟩ := Hydra.EST.bind_ok.mp init
  obtain ⟨s, _, hs, out⟩ := Hydra.EST.bind_ok.mp h
  rw [pure_ok] at out
  cases out
  unfold ReservedPostgres.openAt at hs
  obtain ⟨_, _, _, h⟩ := Hydra.EST.bind_ok.mp hs
  obtain ⟨_, _, _, h⟩ := Hydra.EST.bind_ok.mp h
  split at h
  · simp only [pure_ok] at h
    cases h
    simp only [LaunchAuthority.transaction, LaunchAuthority.routed, Equiv.symm_apply_apply]
    rfl
  · obtain ⟨_, _, failed, _⟩ := Hydra.EST.bind_ok.mp h
    rw [throw_error] at failed
    contradiction

/-- Every successful read, including absence, uses a fresh route selection
and the scoped read-write transaction on that selected client. In particular
neither a pending locator nor a rejected transaction supplies even absence. -/
public theorem dispatch_returned_iff
    (init : openWith (.routed scope locate) pool slots start = .ok (store, journal) opened)
    (k : Key) (s t : Token) (answer : Option Dispatch) :
    store.dispatch k s = .ok answer t ↔
      ∃ route client u text v, locate s = .ok (some (route, client)) u ∧
        dispatchTransaction scope route client k u = .ok text v ∧
        Sql.parseDispatch text v = .ok answer t := by
  rw [dispatch_eq init]
  erw [Hydra.EST.bind_ok]
  constructor
  · rintro ⟨text, v, h, parsed⟩
    obtain ⟨selected, u, choice, call⟩ := Hydra.EST.bind_ok.mp h
    rcases selected with _ | ⟨route, client⟩
    · simp [throw_error] at call
    · exact ⟨route, client, u, text, v, choice, call, parsed⟩
  · rintro ⟨route, client, u, text, v, choice, call, parsed⟩
    exact ⟨text, v, Hydra.EST.bind_ok.mpr ⟨some (route, client), u, choice, call⟩, parsed⟩

local notation "Log" => Journal UInt64 UInt64 String
local notation "Writer" => Hydra.AuthorityHandoff.State (Journal.Command UInt64 UInt64 String)

/-- Interpret the dispatch transaction after a writer closes. Admission and
the decoded operation join must refer to one served snapshot of this scope.
The old protected comparison survives even if its answer was lost. The
winning assignment is recovered from the journal, independently of that
prior receipt. Its operation's slot determines dispatch availability. -/
public theorem dispatch_after_close
    (init : openWith (.routed scope locate) pool slots start = .ok (store, journal) opened)
    {k : Key} {s t : Token} {answer : Option Dispatch}
    (read : store.dispatch k s = .ok answer t)
    {before after : Writer} {snapshot : Log}
    (closed : before.admission = .fenced)
    (history : Relation.ReflTransGen Hydra.AuthorityHandoff.State.Step before after)
    {prior : UInt64} {request : GrantRecovery.Request UInt64 String}
    {receipt : GrantRecovery.Receipt}
    (saved : (Journal.recover before.authority.protectedLog).records (k, prior) =
      some ⟨request, receipt⟩)
    {assignment : Authorized.Assignment}
    (pending : snapshot.recover.authority k = .pending (some assignment))
    (held : Key → UInt64 → Prop)
    (reflects : ∀ route client u text v, locate s = .ok (some (route, client)) u →
      dispatchTransaction scope route client k u = .ok text v →
      after.CanAuthorize route.epoch snapshot ∧
      ∀ d, Sql.parseDispatch text v = .ok (some d) t ↔
        snapshot.recover.latest k = some d.operation ∧ held k d.operation ∧
        ∃ expected, snapshot.recover.records (k, d.operation) =
          some ⟨⟨d.claimant, expected, d.descriptor⟩, .granted d.assignment⟩) :
    (∃ route client u, locate s = .ok (some (route, client)) u ∧
      route.epoch ≠ before.authority.writer.epoch ∧ after.CanAuthorize route.epoch snapshot) ∧
    before.authority.protectedLog <+: snapshot ∧
    snapshot.recover.lookupGrantReceipt k prior request = some (.recorded receipt) ∧
    snapshot.recover.grant k prior request = (.recorded receipt, snapshot.recover) ∧
    ∃ op req, snapshot.recover.latest k = some op ∧
      snapshot.recover.records (k, op) = some ⟨req, .granted assignment⟩ ∧
      snapshot.recover.pendingDispatch k = some ⟨op, req.claimant, assignment, req.descriptor⟩ ∧
      (answer = some ⟨op, req.claimant, assignment, req.descriptor⟩ ↔ held k op) ∧
      (answer = none ↔ ¬ held k op) := by
  obtain ⟨route, client, u, text, v, choice, call, parsed⟩ :=
    (dispatch_returned_iff init _ _ _ _).mp read
  obtain ⟨admitted, rows⟩ := reflects route client u text v choice call
  have fresh : route.epoch ≠ before.authority.writer.epoch := fun old =>
    Hydra.AuthorityHandoff.State.cached_route_fenced closed history (old ▸ admitted.1)
  have preserved := Hydra.AuthorityPromotion.State.served_prefix_of_steps
    (Hydra.AuthorityHandoff.State.refines history) admitted.2
  have found : snapshot.recover.records (k, prior) = some ⟨request, receipt⟩ := by
    obtain ⟨suffix, rfl⟩ := preserved
    exact GrantRecovery.State.records_survive_steps (Journal.steps_of_append _ suffix) saved
  refine ⟨⟨route, client, u, choice, fresh, admitted⟩, preserved,
    snapshot.recover.lookupGrantReceipt_recorded _ _ _ _ found,
    snapshot.recover.replay _ _ _ _ found, ?_⟩
  have steps : Relation.ReflTransGen GrantRecovery.State.Step .empty snapshot.recover :=
    Journal.steps_of_append [] snapshot
  obtain ⟨op, req, latest, record⟩ := (GrantRecovery.State.assigned_iff steps k assignment).mp
    (by rw [pending]; rfl)
  have exactReply : answer = some ⟨op, req.claimant, assignment, req.descriptor⟩ ↔ held k op := by
    constructor
    · intro h
      rw [h] at parsed
      exact ((rows _).mp parsed).2.1
    · intro h
      have granted := (rows ⟨op, req.claimant, assignment, req.descriptor⟩).mpr
        ⟨latest, h, req.expected, record⟩
      rw [parsed] at granted
      exact (EST.Out.ok.inj granted).1
  refine ⟨op, req, latest, record, ?_, exactReply, ?_⟩
  · simp [GrantRecovery.State.pendingDispatch, GrantRecovery.State.currentRecord, pending, latest, record]
  constructor
  · intro no yes
    rw [no] at exactReply
    cases exactReply.mpr yes
  · intro absent
    cases answer with
    | none => rfl
    | some value =>
      obtain ⟨win, charged, _⟩ := (rows value).mp parsed
      exact (absent ((Option.some.inj (win.symm.trans latest)) ▸ charged)).elim

end Hydra.Agent.RecoveryPostgres
