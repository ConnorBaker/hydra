module

public import HydraAuthorityLaws.AuthorityHandoff
public import HydraAuthority.CompletionJournal
public import HydraCompletionPostgres.Launch
public import HydraCompletionPostgresLaws.RecoverableResolution
public import HydraCompletionSql.Codec
public import HydraCompletionApi.GrantRecovery.Assignment
import all HydraAuthorityLaws.AuthorityHandoff
import all HydraAuthority.CompletionJournal
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionLaws.RecoverableRows
import all HydraCompletionSql.Codec
import all HydraCompletionPostgres.Launch
import all HydraCompletionPostgres.Reserved
import all HydraCompletionPostgres.Store
import HydraFoundationProof.WP
public import HydraCompletionPostgresLaws.Store
public import HydraCompletionSqlLaws.Codec

namespace Hydra.Agent.RecoveryPostgres

open Hydra.Completion
open Hydra.WP Std.WP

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

/-- A resolution in the reserved launch namespace checks the selected
route in the same read-write transaction as the comparison. -/
public def resolutionTransaction (scope : String) (route : Promotion.Route)
    (client : IO.Process.SpawnArgs) (key : Key) (who : UInt64)
    (stamp : Authorized.Assignment) (decision : Outcome) : IO String :=
  let command := s!"SELECT hydra_reserved_launch_completion.resolve_recoverable_request(
    {key.request}, {key.generation}, {who}, '{stamp}', '{Sql.outcomeName decision}')"
  Hydra.Sql.Postgres.transactionOn client
    s!"SET LOCAL statement_timeout = '20s'; SET LOCAL lock_timeout = '10s';
    {Postgres.Gate.admissionStatement scope route}
    {command}" false

section
set_option experimental.vcgen true

private theorem pure_ok {α : Type} (x : α) (s : Token) :
    (pure x : IO α) s = .ok x s := by
  apply Triple.ok_of; vcgen

private theorem operations_eq
    (init : openWith (.routed scope locate) pool slots start = .ok (store, journal) opened)
    (k : Key) :
    store.lookupGrantReceipt = ReservedPostgres.lookupGrantReceipt
      "hydra_reserved_launch_completion" (Postgres.routedTransaction scope locate) ∧
    store.grant = ReservedPostgres.grant
      "hydra_reserved_launch_completion" (Postgres.routedTransaction scope locate) ∧
    store.dispatch k =
      ((do
        let some (route, client) ← locate
          | throw (IO.userError "PostgreSQL authority has no active route")
        dispatchTransaction scope route client k) >>= Sql.parseDispatch) ∧
    ∀ who stamp decision, store.resolve k who stamp decision =
      ((do
        let some (route, client) ← locate
          | throw (IO.userError "PostgreSQL authority has no active route")
        resolutionTransaction scope route client k who stamp decision) >>=
          Sql.parseAuthorizedResolveResult) := by
  apply Triple.of_ok init
  unfold openWith ReservedPostgres.openAt
  vcgen
  · rw [← (Prod.mk.inj ‹(_, _) = (store, journal)›).1]
    dsimp +zetaDelta [LaunchAuthority.transaction, LaunchAuthority.routed, RecoveryPostgres.scope,
      Postgres.RecoverableNamespace.sqlName]
    simp only [Equiv.symm_apply_apply]
  · rw [← (Prod.mk.inj ‹(_, _) = (store, journal)›).1]
    dsimp +zetaDelta [LaunchAuthority.transaction, LaunchAuthority.routed, RecoveryPostgres.scope,
      Postgres.RecoverableNamespace.sqlName]
    simp only [Equiv.symm_apply_apply]
  · rw [← (Prod.mk.inj ‹(_, _) = (store, journal)›).1]
    dsimp +zetaDelta [LaunchAuthority.transaction, LaunchAuthority.routed, RecoveryPostgres.scope]
    simp only [Equiv.symm_apply_apply]
    unfold ReservedPostgres.dispatch Postgres.routedTransaction
    rfl
  · rw [← (Prod.mk.inj ‹(_, _) = (store, journal)›).1]
    dsimp +zetaDelta [LaunchAuthority.transaction, LaunchAuthority.routed, RecoveryPostgres.scope]
    simp only [Equiv.symm_apply_apply]
    unfold Postgres.resolveRecoverable Postgres.routedTransaction
    rfl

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
  rw [(operations_eq init k).2.2.1]
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen
    · subst_vars; exact ⟨_, _, _, _, _, ‹_›, ‹_›, ‹_›⟩
  · rintro ⟨route, client, u, text, v, choice, call, parsed⟩
    rw [EIO.bind_of_ok _ (by rw [EIO.bind_of_ok _ choice]; exact call)]
    exact parsed

end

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

local notation "Proposal" => GrantRecovery.Request UInt64 String

/-- The two historical comparisons sent to a selected writer. Lookup only
reads the record. Retrying calls the capacity-aware reservation function. -/
@[expose] public def receiptTransaction (retry : Bool) (scope : String) (route : Promotion.Route)
    (client : IO.Process.SpawnArgs) (key : Key) (operation : UInt64) (request : Proposal) : IO String :=
  let table := "hydra_reserved_launch_completion"
  let expected := Sql.assignmentLiteral request.expected
  let descriptor := Hydra.Sql.encodeBlob request.descriptor.toUTF8
  let g := "g"
  let encoded := s!"decode('{descriptor}', 'hex')"
  let classify := s!"CASE
  WHEN {g}.claimant IS DISTINCT FROM {toString request.claimant} THEN 'claimant-mismatch'
  WHEN {g}.expected IS DISTINCT FROM {expected}
    OR {g}.descriptor IS DISTINCT FROM {encoded} THEN 'conflict'
  ELSE COALESCE({g}.assignment::text, 'rejected')
END"
  let command := if retry then s!"SELECT {table}.reserve_slot_grant(
    {key.request}, {key.generation}, {operation}, {request.claimant},
    {expected}, decode('{descriptor}', 'hex'))"
    else s!"SELECT COALESCE((
    SELECT {classify} FROM {table}.recoverable_grants AS g
    WHERE (g.request_id, g.generation, g.operation) = ({key.request}, {key.generation}, {operation})
  ), 'unrecorded')"
  Hydra.Sql.Postgres.transactionOn client
    s!"SET LOCAL statement_timeout = '20s'; SET LOCAL lock_timeout = '10s';
    {Postgres.Gate.admissionStatement scope route}
    {command}" false

/-- Field interpretation for an exact retained proposal, before either
client decoder. A recorded refusal differs from a quota refusal. -/
@[expose] public def receiptField : GrantRecovery.Receipt → String → Prop
  | .rejected, text => text = "rejected"
  | .granted n, text => text.toNat? = some n ∧
      text ∉ ["unrecorded", "reservation-refused", "rejected", "claimant-mismatch", "conflict"]

private theorem decoded {receipt : GrantRecovery.Receipt} {text : String}
    (field : receiptField receipt text) (v : Token) :
    Sql.parseGrantReceiptLookup text v = .ok (some (.recorded receipt)) v ∧
    ((do
      if text == "reservation-refused" then return .reservationRefused
      return .grant (← Sql.parseGrantResult text)) : IO Hydra.ReservedGrant.Result) v =
        .ok (.grant (.recorded receipt)) v := by
  cases receipt with
  | rejected =>
    change text = "rejected" at field
    subst text
    open Hydra.WP Std.WP in
    set_option experimental.vcgen true in
    exact ⟨Triple.ok_of (by unfold Sql.parseGrantReceiptLookup Sql.parseGrantResult; vcgen <;> simp_all),
      Triple.ok_of (by unfold Sql.parseGrantResult; vcgen <;> (subst_vars; simp_all))⟩
  | granted n =>
    simp only [receiptField, List.mem_cons, List.not_mem_nil, or_false, not_or] at field
    obtain ⟨digits, unrecorded, quota, rejected, mismatch, conflict⟩ := field
    have parsed : Sql.parseGrantResult text = pure (.recorded (.granted n)) := by
      unfold Sql.parseGrantResult
      split <;> first | contradiction | rw [digits]
    simp only [Sql.parseGrantReceiptLookup, beq_iff_eq, unrecorded, quota, ↓reduceIte,
      parsed, pure_bind]
    open Hydra.WP Std.WP in
    set_option experimental.vcgen true in
    refine ⟨Triple.ok_of (by vcgen), Triple.ok_of (by vcgen)⟩

/-- A protected grant comparison is read and retried on a routed pool
after closure. Each transaction supplies its own admitted writer snapshot and
the SQL field for any matching stored proposal at that snapshot. Other
commands or another handoff may intervene between lookup and retry. -/
public theorem replay_after_close
    (init : openWith (.routed scope locate) pool slots start = .ok (store, journal) opened)
    {k : Key} {operation : UInt64} {request : Proposal} {receipt : GrantRecovery.Receipt}
    (bounded : request.descriptor.toUTF8.size ≤ 16384)
    {before reader writer : Writer} {seen current : Log}
    (closed : before.admission = .fenced)
    (saved : (Journal.recover before.authority.protectedLog).records (k, operation) =
      some ⟨request, receipt⟩)
    (history : Relation.ReflTransGen Hydra.AuthorityHandoff.State.Step before reader)
    {s a b c t : Token} {r w : Promotion.Route} {first second : IO.Process.SpawnArgs}
    {observed repeated : String}
    (selected : locate s = .ok (some (r, first)) a)
    (lookup : receiptTransaction false scope r first k operation request a = .ok observed b)
    (admit : reader.CanAuthorize r.epoch seen)
    (row : ∀ answer, seen.recover.records (k, operation) = some ⟨request, answer⟩ →
      receiptField answer observed)
    (later : Relation.ReflTransGen Hydra.AuthorityHandoff.State.Step
      (reader.authorize r.epoch seen admit) writer)
    (reselected : locate b = .ok (some (w, second)) c)
    (retry : receiptTransaction true scope w second k operation request c = .ok repeated t)
    (serve : writer.CanAuthorize w.epoch current)
    (retained : ∀ answer, current.recover.records (k, operation) = some ⟨request, answer⟩ →
      receiptField answer repeated) :
    before.authority.writer.epoch < r.epoch ∧ r.epoch ≤ w.epoch ∧
    before.authority.protectedLog <+: seen ∧ seen <+: current ∧
    store.lookupGrantReceipt k operation request s = .ok (some (.recorded receipt)) b ∧
    store.grant k operation request b = .ok (.grant (.recorded receipt)) t ∧
    current.recover.grant k operation request = (.recorded receipt, current.recover) := by
  have steps := Hydra.AuthorityHandoff.State.refines history
  have earlier := Hydra.AuthorityPromotion.State.served_prefix_of_steps steps admit.2
  have covered := Hydra.AuthorityHandoff.State.authorized_reply_survives admit later serve
  have record : seen.recover.records (k, operation) = some ⟨request, receipt⟩ := by
    obtain ⟨suffix, rfl⟩ := earlier
    exact GrantRecovery.State.records_survive_steps (Journal.steps_of_append _ suffix) saved
  have kept : current.recover.records (k, operation) = some ⟨request, receipt⟩ := by
    obtain ⟨suffix, rfl⟩ := covered
    exact GrantRecovery.State.records_survive_steps (Journal.steps_of_append _ suffix) record
  have encode : Sql.encodeDispatchDescriptor request.descriptor =
      pure (Hydra.Sql.encodeBlob request.descriptor.toUTF8) := by
    simp only [Sql.encodeDispatchDescriptor, gt_iff_lt, Nat.not_lt.mpr bounded, ↓reduceIte]
  obtain ⟨readEq, grantEq, _⟩ := operations_eq init k
  refine ⟨?_, ?_, earlier, covered, ?_, ?_, current.recover.replay _ _ _ _ kept⟩
  · refine lt_of_le_of_ne ?_ fun same =>
      Hydra.AuthorityHandoff.State.cached_route_fenced closed history (same.symm ▸ admit.1)
    rw [admit.1.2]
    exact (Hydra.AuthorityPromotion.State.preserves_of_steps steps).1
  · rw [admit.1.2, serve.1.2]
    exact (Hydra.AuthorityPromotion.State.preserves_of_steps
      (Hydra.AuthorityHandoff.State.refines later)).1
  · rw [readEq]
    unfold ReservedPostgres.lookupGrantReceipt Postgres.routedTransaction
    rw [encode, EIO.bind_of_ok _ (pure_ok _ _), EIO.bind_of_ok _ (by rw [EIO.bind_of_ok _ selected]; exact lookup)]
    exact (decoded (row _ record) b).1
  · rw [grantEq]
    unfold ReservedPostgres.grant Postgres.routedTransaction
    rw [encode, EIO.bind_of_ok _ (pure_ok _ _), EIO.bind_of_ok _ (by rw [EIO.bind_of_ok _ reselected]; exact retry)]
    exact (decoded (retained _ kept) t).2


/-- Equal journal offsets and even identical current dispatches cannot
replace a protected prefix. Reversing two contenders swaps the historical
receipt while a subsequent replacement erases the visible difference. -/
public theorem same_offset_different_receipt :
    let k : Key := ⟨30, 1⟩
    let request : Proposal := ⟨9, none, "work"⟩
    let first : Journal.Command UInt64 UInt64 String := .grant k 3 request
    let other : Journal.Command UInt64 UInt64 String := .grant k 5 request
    let next : Journal.Command UInt64 UInt64 String := .grant k 4 { request with expected := some 0 }
    let left : Log := [.reserve k, first, other, next]
    let right : Log := [.reserve k, other, first, next]
    left.length = right.length ∧
    left.recover.pendingDispatch k = some ⟨4, 9, 1, "work"⟩ ∧
    right.recover.pendingDispatch k = some ⟨4, 9, 1, "work"⟩ ∧
    left.recover.lookupGrantReceipt k 5 request = some (.recorded .rejected) ∧
    right.recover.lookupGrantReceipt k 5 request = some (.recorded (.granted 0)) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

open GrantRecovery

private theorem after_resolution {prior later : Log} {k : Key} {who : UInt64}
    {stamp : Authorized.Assignment} {d : Outcome}
    (covered : prior ++ [.resolve k who stamp d] <+: later) :
    Relation.ReflTransGen State.Step (prior.recover.resolve k who stamp d).2 later.recover := by
  obtain ⟨tail, rfl⟩ := covered
  have bridge : Journal.recover (prior ++ [.resolve k who stamp d]) =
      (prior.recover.resolve k who stamp d).2 :=
    congrArg Prod.snd (Journal.commit_refines prior (.resolve k who stamp d))
  rw [← bridge]
  exact Journal.steps_of_append _ _

/-- Two independent clients may cross in flight. Order their admitted
transactions, leaving response delivery unordered. The protected prefix
includes the guarded effect even if its resolver never received a reply.
The provider must interpret each SQL field at its own admitted cut. -/
public theorem dispatch_retry_after_close
    (init : openWith (.routed scope locate) pool slots start = .ok (store, journal) opened)
    {locateRetry : Locator} {retry : ReservedStore} {book : Recovery.Journal UInt64 UInt64 String}
    {beginRetry openedRetry : Token}
    (other : openWith (.routed scope locateRetry) pool slots beginRetry = .ok (retry, book) openedRetry)
    {prior seen current : Log} {before reader writer : Writer}
    {k : Key} {who : UInt64} {stamp : Authorized.Assignment} {d : Outcome}
    {after : Projection UInt64 UInt64 String}
    (write : (project prior.recover).GuardedWrite after k who stamp d)
    (protectedWrite : prior ++ [.resolve k who stamp d] <+: before.authority.protectedLog)
    (closed : before.admission = .fenced)
    {r w : Promotion.Route}
    (readCut : reader.CanAuthorize r.epoch seen)
    (retryCut : writer.CanAuthorize w.epoch current)
    (order :
      (Relation.ReflTransGen AuthorityHandoff.State.Step before reader ∧
       Relation.ReflTransGen AuthorityHandoff.State.Step (reader.authorize r.epoch seen readCut) writer) ∨
      (Relation.ReflTransGen AuthorityHandoff.State.Step before writer ∧
       Relation.ReflTransGen AuthorityHandoff.State.Step (writer.authorize w.epoch current retryCut) reader))
    {s a b x y z : Token} {first second : IO.Process.SpawnArgs} {text : String}
    (selected : locate s = .ok (some (r, first)) a)
    (query : dispatchTransaction scope r first k a = .ok text b)
    (filter : (project seen.recover).status k ≠ .pending → text = "none")
    (caller : UInt64) (assignment : Authorized.Assignment) (decision : Outcome)
    (selectedRetry : locateRetry x = .ok (some (w, second)) y)
    (compare : resolutionTransaction scope w second k caller assignment decision y =
      .ok (Postgres.lockedReply ((project current.recover).status k)
        ((project current.recover).winner k) caller assignment decision) z) :
    let answer := retryResult who stamp d caller assignment decision
    (seen <+: current ∨ current <+: seen) ∧
    r.epoch ≠ before.authority.writer.epoch ∧ w.epoch ≠ before.authority.writer.epoch ∧
    store.dispatch k s = .ok none b ∧ retry.resolve k caller assignment decision x = .ok answer z ∧
    (project current.recover).postgresResolve k caller assignment decision =
      (answer, project current.recover) ∧
    ∃ op, ∃ req : Proposal, req.claimant = who ∧
      prior.recover.pendingDispatch k = some ⟨op, who, stamp, req.descriptor⟩ ∧
      current.recover.grant k op req = (.recorded (.granted stamp), current.recover) ∧
      current.recover.pendingDispatch k = none := by
  have cuts : Relation.ReflTransGen AuthorityHandoff.State.Step before reader ∧
      Relation.ReflTransGen AuthorityHandoff.State.Step before writer ∧
      (seen <+: current ∨ current <+: seen) := by
    rcases order with ⟨early, late⟩ | ⟨early, late⟩
    · exact ⟨early, early.trans (.head (.authorize _ _ _ readCut) late),
        .inl (AuthorityHandoff.State.authorized_reply_survives readCut late retryCut)⟩
    · exact ⟨early.trans (.head (.authorize _ _ _ retryCut) late), early,
        .inr (AuthorityHandoff.State.authorized_reply_survives retryCut late readCut)⟩
  obtain ⟨reads, retries, comparable⟩ := cuts
  have reached : Relation.ReflTransGen State.Step .empty prior.recover :=
    Journal.steps_of_append ([] : Log) prior
  have left := after_resolution (protectedWrite.trans
    (AuthorityPromotion.State.served_prefix_of_steps (AuthorityHandoff.State.refines reads) readCut.2))
  have right := after_resolution (protectedWrite.trans
    (AuthorityPromotion.State.served_prefix_of_steps (AuthorityHandoff.State.refines retries) retryCut.2))
  have terminal := (retry_after_write reached write left caller assignment decision).2.1
  have firstCommit := ((guarded_write_iff ..).mp write).1
  rw [postgres_resolve_refines reached] at firstCommit
  have accepted : ((project prior.recover).resolve k who stamp d).1 = .committed := by
    rw [resolve_project reached, firstCommit]
  obtain ⟨op, req, bound, dispatch, _, _, _, replay, done', _⟩ := committed_grant reached accepted right
  refine ⟨comparable, fun eq => AuthorityHandoff.State.cached_route_fenced closed reads (eq ▸ readCut.1),
    fun eq => AuthorityHandoff.State.cached_route_fenced closed retries (eq ▸ retryCut.1), ?_, ?_,
    (retry_after_write reached write right caller assignment decision).2.2.2.1,
    op, req, bound, dispatch, replay, done'⟩
  · rw [filter (by rw [terminal]; simp)] at query
    exact (dispatch_returned_iff init _ _ _ _).mpr ⟨r, first, a, "none", b, selected, query,
      by
        set_option experimental.vcgen true in
        exact Triple.ok_of (by simp only [Sql.parseDispatch, beq_self_eq_true, ↓reduceIte]; vcgen)⟩
  · rw [(operations_eq other k).2.2.2]
    refine Postgres.decode_after_write reached write right caller assignment decision x z _ ?_
    rw [EIO.bind_of_ok _ selectedRetry]
    exact compare

/-- Keep the committed winner and retry fixed, but let dispatch use the
previous pending cut. The old winner is still visible there, but the
dispatch could not have come from any post-commit cut. -/
public theorem crossed_dispatch_retry (t : Token) :
    let k : Key := ⟨30, 1⟩
    let pending : Log := [.reserve k, .grant k 3 ⟨9, none, "x"⟩]
    let decided : Log := pending ++ [.resolve k 9 0 .succeeded]
    let rows := project decided.recover
    (project pending.recover).GuardedWrite rows k 9 0 .succeeded ∧
    pending.recover.pendingDispatch k = some ⟨3, 9, 0, "x"⟩ ∧
    Sql.parseAuthorizedResolveResult
      (Postgres.lockedReply (rows.status k) (rows.winner k) 9 0 .succeeded) t =
        .ok .alreadyCommitted t ∧
    ∀ later : Log, decided <+: later → later.recover.pendingDispatch k = none := by
  intro k pending decided rows
  have first : ((project pending.recover).resolve k 9 0 .succeeded).1 = .committed := rfl
  have reached : Relation.ReflTransGen State.Step .empty pending.recover :=
    Journal.steps_of_append ([] : Log) pending
  refine ⟨?_, rfl, ?_, ?_⟩
  · rw [guarded_write_iff, ← resolve_orders_agree, and_self, sqlite_resolve_refines reached]
    rw [resolve_project reached] at first
    exact Prod.ext first rfl
  · have hparse : Sql.parseAuthorizedResolveResult "already-committed" t = .ok .alreadyCommitted t := by
      set_option experimental.vcgen true in
      apply Triple.ok_of; unfold Sql.parseAuthorizedResolveResult; vcgen; simp_all
    exact hparse
  · intro later covered
    obtain ⟨_, _, _, _, _, _, _, _, noDispatch, _⟩ :=
      committed_grant reached first (after_resolution covered)
    exact noDispatch

end Hydra.Agent.RecoveryPostgres
