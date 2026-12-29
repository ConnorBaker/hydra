module

public import HydraQueuePostgresLaws.GroupEvaluationBudget
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Delivery.Observations
import all HydraQueuePostgresLaws.NamedEvaluationMaterialization.Delivery.Observations
public import HydraSessions.Transcript
public import HydraSessions.AuthorityCall
import all HydraSessions.AuthorityCall
import all HydraQueuePostgresLaws.GroupEvaluationBudget
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Settlement
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor
import all HydraQueuePostgres.GroupEvaluationBudget
import all HydraQueueLaws.GroupEvaluationBudget.Coverage

namespace Hydra.Controller.GroupEvaluationBudget.Postgres.Handoff
open Hydra.WP Hydra.Sessions Hydra.Protocol
open Hydra.Controller.NamedEvaluationMaterialization.Postgres
open Successor.Settlement
open Hydra.Evaluator RemoteEvaluationWork
open Cslib Cslib.StatefulProcesses

open Hydra.Completion Std.WP

/-- The exact operation, not just the successor number. -/
public structure Stage where
  hold : HoldEntry
  predecessor : UInt64
  token : String

public def Stage.fromId (q : Stage) : GrantId := {q.hold.id with operation := q.predecessor}

/-- One concrete call site. The SQL is a function of this same intent,
receipt and guard, not an arbitrary statement with an affirmative reply.
`start` is entry to the quota/lease sequence after evidence selection;
`submitted` is the world after the lease and immediately before the lane call. -/
public structure Invocation where
  link : ManagedWarm.GroupLink
  svc : Hydra.Sql.Postgres.Service
  policy : Policy
  q : Stage
  intent : Successor.Intent
  receipt : Successor.Receipt
  target : JournalAuthority.Id
  mode : String
  evidence : ByteArray
  guard : String
  limits : Array ResourceReservation.Limit
  demand : String
  start : World
  submitted : World

public def Invocation.sql (i : Invocation) : String :=
  takeoverStatement i.link i.intent i.receipt i.mode i.evidence i.guard i.limits i.demand (some i.q.token)

/-- The caller attests the prefix at this invocation, including the chosen
retirement evidence. This check links the original and successor grant, exact
statement, descriptor, lease and IO cuts. It does not authenticate the fence. -/
public def Invocation.Prepared (i : Invocation) : Prop :=
  let c := i.link.evaluator.config
  let next := i.receipt.successor
  let old := i.receipt.original
  (∃ work, Successor.candidate i.intent old i.target = .ok (work, next)) ∧
    NamedEvaluationMaterialization.Postgres.exact i.link.policy old = .ok i.guard ∧
    ResourceReservedPostgres.charges i.limits next.request.descriptor = .ok i.demand ∧
    grantDemand next = .ok i.q.hold.demand ∧
    i.q.hold = ⟨grantId c.pin.identity next, 1, next.request.claimant, i.q.hold.demand,
      true, some old.call.operation, #[i.q.token]⟩ ∧ i.q.predecessor = old.call.operation ∧
    ∃ s a b count,
      ResourceReservedPostgres.ordered c.pool c.limits i.start = .ok i.limits s ∧
      Hydra.Hex.randomHex 32 s = .ok i.q.token a ∧
      reconcileLane i.svc.session (fun sql _ => i.link.evaluator.writer sql true)
        c.pin.identity false a = .ok count b ∧
      beginTakeoverSwap i.svc.session i.policy i.q.fromId i.q.hold.id 1 next.request.claimant
        i.q.hold.demand i.q.token b = .ok true i.submitted

/-- Positive call chain including the final managed acknowledgment. -/
public def Issued (i : Invocation) (result : TakeoverResult) (reply : String) (u t : World) : Prop :=
  let e := i.q.hold
  i.Prepared ∧ i.q.predecessor = result.predecessor ∧
    e.id = ⟨i.link.evaluator.config.pin.identity, result.key.request, result.key.generation, result.successor⟩ ∧
    i.intent.frontier = result.frontier ∧ i.mode = result.mode ∧
    i.link.tx i.sql false i.submitted = .ok reply u ∧ ∃ status v,
      completeTakeoverSwapWith i.svc.session i.policy i.q.fromId e.id 1 e.claimant e.demand u = .ok status v ∧
      parsePgBool "invalid takeover cursor seed confirmation" reply v = .ok result.seededCursor t

/-- The original trigger and the evidence resolver from *this* pooled visit.
`Resolved` says which evidence ran, not that an external witness is truthful.
The prefix ends at the very entry to the quota and lease sequence. -/
public def Attribution (l : ManagedWarm.GroupLink) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) {original target : JournalAuthority.Id}
    (source : Option (Protected ε original)) (route : Protected ε target)
    (decode : ExecutionDecoder) (quiet : Seal → IO Bool) (ev : PredecessorEvidence)
    (s : World) (i : Invocation) : Prop :=
  let g := i.receipt.original
  i.intent.original = original ∧ i.target = target ∧
  ∃ a b c d e f h k j m v empty sql present sql' abandoned old work rows next,
    verifiedGroup l s = .ok i.link a ∧
    Reconcile.groupTrigger i.link scope token placement a = .ok i.intent.trigger b ∧
    Reconcile.originalGrant i.link i.intent.trigger original placement.claimant b = .ok g c ∧
    installRetirement i.link c = .ok () d ∧
    i.link.tx sql true d = .ok present e ∧ present = "absent" ∧
    i.link.tx sql' true e = .ok abandoned f ∧
    (if abandoned == "t" then ∃ query value, i.link.tx query true f = .ok value h ∧ value ≠ "t" else h = f) ∧
    readCursorForTakeover i.link g h = .ok (empty, i.intent.frontier) k ∧
    readTakeoverPage i.link g i.intent.frontier k = .ok i.receipt.retained j ∧ g.work = .ok work ∧
    ManagedWarm.inventory i.link work.attempt j = .ok rows m ∧ rows.isEmpty ∧
    deriveTakeoverSuccessor i.link scope token g.call target i.intent.frontier m =
      .ok (i.intent.operation, i.intent.token) v ∧
    Successor.candidate i.intent g target = .ok (next, i.receipt.successor) ∧
    route.reader.reader.readPage next.attempt 0 1 v = .ok .unknown old ∧
    Resolved source g decode quiet ev (i.mode, i.evidence) old i.start

public theorem Attribution.evidence {l scope token placement original target}
    {source : Option (Protected ε original)} {route : Protected ε target} {decode quiet ev s i}
    (h : Attribution l scope token placement source route decode quiet ev s i) :
    (∃ external, ev = .termination external ∧ (i.mode, i.evidence) =
        ("external-termination", external.render.toUTF8)) ∨
    (ev = .journalQuiescent ∧ ∃ r, source = some r ∧ ∃ u,
        JournalProof r i.receipt.original decode quiet u i.start) := by
  unfold Attribution at h
  dsimp only at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, seen⟩ := h
  rcases evidenceRequired seen.2 with ⟨x, eq, tag, _⟩ | ⟨eq, r, used, journal⟩
  · exact .inl ⟨x, eq, tag⟩
  · exact .inr ⟨eq, r, used, _, journal⟩

set_option experimental.vcgen true
public theorem issued {l scope placement} {original target : JournalAuthority.Id} {source : Option (Protected ε original)}
    {route : Protected ε target} {decode quiet token ev renderer policy svc s r t}
    (ok : fenceAndRouteSuccessor l scope placement source route decode quiet token ev renderer
      (some policy) (some svc) s = .ok r t) (fresh : r.reserved) :
    ∃ i : Invocation, ∃ reply u, Attribution l scope token placement source route decode quiet ev s i ∧
      i.policy = policy ∧ i.svc = svc ∧ i.target = target ∧ Issued i r reply u t := by
  apply Triple.of_ok ok
  unfold fenceAndRouteSuccessor
  vcgen
  all_goals subst_vars
  all_goals try contradiction
  all_goals
    have endpoints : ∀ {s t g}, requireService (some svc) s = .ok g t → svc = g ∧ s = t := by
      intro x y g h
      exact EIO.pure_ok (show (pure svc : IO _) x = .ok g y from h)
    obtain ⟨rfl, rfl⟩ := endpoints ‹_›
    obtain ⟨_, _, keyOk, _, opOk, _⟩ := sameDemand ‹_›
    have same : predGid = ({succGid with operation := pred} : GrantId) := by
      simp only [predGid, succGid, grantId, keyOk, pred]
    expose_names
    refine ⟨⟨link, svc, policy, ⟨⟨succGid, 1, nextCall.request.claimant, gd, true, some pred, #[tok]⟩, pred, tok⟩,
      intent, receipt, target, retireMode, retireEvBytes, guard, limits, demand, _, _⟩,
      seededReply, _, ?_, rfl, rfl, rfl,
      ⟨⟨_, ‹_›⟩, ‹_›, ‹_›, ‹_›, rfl, rfl, _, _, _, _, ‹_›, ‹_›, ‹_›, ?_⟩,
      rfl, ?_, rfl, rfl, ‹_›, ‹Finalization›, _, ?_, ‹_›⟩
    · unfold Attribution Resolved
      dsimp only
      have absent : existingSucc = "absent" := by simpa only [bne_iff_ne, not_not] using h_6
      first
      | exact ⟨rfl, rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, nextWork,
          h, h_2, h_3, h_4, h_5, absent, h_7, (by rw [ite_eq_left h_8]; exact ⟨_, _, h_9, mt beq_iff_eq.mpr h_10⟩),
          h_11, h_12, h_13, h_14, h_15, h_16, h_17, ‹_›, _, h_18⟩
      | exact ⟨rfl, rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, nextWork,
          h, h_2, h_3, h_4, h_5, absent, h_7, (by rw [ite_eq_right h_8]),
          h_9, h_10, h_11, h_12, h_13, h_14, h_15, ‹_›, _, h_16⟩
    · dsimp only [Stage.fromId]; rwa [← same]
    · simp only [succGid, grantId, keyOk, opOk, intent, key, c]
    · dsimp only [Stage.fromId]; rwa [← same]

/-- The hub is one takeover invocation. `q` indexes the *logical* interaction;
the stage request and lane veto check share the caller token. It is not a claim that
all three participants observe one SQL transaction, or even know the token. -/
public inductive Role where | coordinator | managed | lane
  deriving DecidableEq

public inductive Call where
  | stage (q : Stage)
  | staged
  | replace (sql : String)
  | answered (reply : String)
  | finish (pred id : GrantId) (claimant : UInt64) (demand : Array ResourceReservation.Charge)
  | finished

public def roles : Call → Role × Role
  | .stage _ | .finish .. => (.coordinator, .managed)
  | .staged | .finished => (.managed, .coordinator)
  | .replace _ => (.coordinator, .lane)
  | .answered _ => (.lane, .coordinator)

@[expose] public def dialogue : Transcript.Spec Role Call where
  roles := roles
  distinct m := by cases m <;> simp [roles]
  hub := .coordinator
  viaHub m := by cases m <;> simp [roles]

@[expose] public def accepted (q : Stage) (sql reply : String) : List Call :=
  [.stage q, .staged, .replace sql, .answered reply,
    .finish q.fromId q.hold.id q.hold.claimant q.hold.demand, .finished]

/-- A positive handshake at these API boundaries has a shared projected
explanation. The partial-run clause prevents observing a `finish` before
the lane reply in this conversation; the existence clause rules out a vacuous
empty endpoint language. Replays without `reserved` do not owe this sequence. -/
public def Projects (q : Stage) (sql reply : String) : Prop :=
  let spec := dialogue
  let ms := accepted q sql reply
  let endpoint := spec.endpoint ms
  (∀ who, StraightLine.project who (spec.exchange ms) = some (endpoint who)) ∧
  (∀ store, ∃ final, Cfg.lts.MTr ⟨endpoint, store⟩ (ms.map spec.label) final ∧
    ∀ who, final.net who = .nil) ∧
  ∀ store events final, Cfg.lts.MTr ⟨endpoint, store⟩ events final →
    ∃ prior rest, ms = prior ++ rest ∧ events = prior.map spec.label ∧ final.net = spec.endpoint rest

/-- Transport cut on the *actual* lane command, not a SQL rollback. Hide
whether the local write returned before disconnect, retaining its world in
the second case. An IO world alone is not a database image. -/
public def applyLane (l : ManagedWarm.GroupLink) (w : World) (sql : String) : Except IO.Error String × World :=
  let answer := (l.tx sql false).toBaseIO w
  (answer.1, answer.2)

open AuthorityCall (Phase)
local notation "Answer" => Except IO.Error String

/-- A *single* attempt in the lane session. The relation on IO worlds
represents independently permitted advances after a disconnect. Actual
writes after a disconnect still owe `Pending` and `WriterCuts`. -/
public def Observed (i : Invocation) (advance : World → World → Prop)
    (phase : Phase Answer) (w : World) : Prop :=
  i.Prepared ∧ ∃ events conn,
    (AuthorityCall.network (applyLane i.link) i.sql advance).MTr (i.submitted, .ready) events (w, conn) ∧
    conn.phase = phase ∧ events.filterMap id =
      match phase with
      | .answered r => [.call i.sql, .response i.sql r]
      | .uncertain => [.call i.sql, .cut i.sql]
      | _ => []

/-- Same caller-visible events, even when the authority forgets the channel. -/
public theorem Observed.caller {i advance phase w} (seen : Observed i advance phase w) :
    (AuthorityCall.caller i.sql (AuthorityCall.Supports (applyLane i.link))).MTr .ready
      (match phase with
       | .answered r => [.call i.sql, .response i.sql r]
       | .uncertain => [.call i.sql, .cut i.sql]
       | _ => []) phase := by
  obtain ⟨_, _, conn, run, eq, visible⟩ := seen
  have projected := AuthorityCall.trace_projection run
  rw [visible] at projected
  dsimp only at projected
  rw [eq] at projected
  cases phase <;> exact projected

/-- Successful ingress, and the alternative observations had the channel
cut before or after the same application. The IO worlds need not differ. -/
public theorem Issued.alternatives {i result reply u t} (h : Issued i result reply u t)
    (advance : World → World → Prop) :
    Observed i advance (.answered (.ok reply)) u ∧
    Observed i advance .uncertain i.submitted ∧ Observed i advance .uncertain u := by
  obtain ⟨ready, _, _, _, _, applied, _⟩ := h
  have ran : applyLane i.link i.submitted i.sql = (.ok reply, u) := by
    unfold applyLane; rw [EIO.toBaseIO_eq, applied]
  obtain ⟨⟨_, old, before⟩, ⟨_, lost, after⟩⟩ := AuthorityCall.cut_hides_application (advance := advance) _ _ _ ran
  refine ⟨⟨ready, [some (.call i.sql), none, some (.response i.sql (.ok reply))], .answered (.ok reply),
    ?_, rfl, rfl⟩, ⟨ready, _, .uncertain, before, rfl, old⟩, ready, _, .uncertain, after, rfl, lost⟩
  exact .stepL (.send _) (.stepL (.apply ran) (.stepL (.deliver ..) .refl))

/-- The fresh branch selects the very request, SQL, lease, response and
managed service used for projection. The literal script alone could establish
none of these facts. The reply is not a proof of durable commit. -/
public theorem fresh_projects {l scope placement} {original target : JournalAuthority.Id}
    {source : Option (Protected ε original)} {route : Protected ε target}
    {decode quiet token ev renderer policy svc s r t}
    (ok : fenceAndRouteSuccessor l scope placement source route decode quiet token ev renderer
      (some policy) (some svc) s = .ok r t) (fresh : r.reserved) :
    ∃ i : Invocation, ∃ reply u, Attribution l scope token placement source route decode quiet ev s i ∧ i.policy = policy ∧
      i.svc = svc ∧ i.target = target ∧ Issued i r reply u t ∧ Projects i.q i.sql reply := by
  obtain ⟨i, reply, u, first, rfl, rfl, targetEq, calls⟩ := issued ok fresh
  refine ⟨i, reply, u, first, rfl, rfl, targetEq, calls, dialogue.endpoint_projection _,
    fun store => ?_, fun _ _ _ run => dialogue.residual run⟩
  obtain ⟨final, run, _, done⟩ := dialogue.trace (accepted i.q i.sql reply) store
  exact ⟨final, run, done⟩

/-- Both replies refer to the same lane, pair and token. No inference from
an uncommitted INSERT or client-side failure to an absent local grant. -/
public def CheckedVeto (ledger : Hydra.Sql.WriteTx) (pred succ : GrantId) (tok : String)
    (s t : World) : Prop :=
  ∃ a b c, checkSwapPair pred succ s = .ok () a ∧ checkStageToken tok a = .ok () b ∧
    ledger.exec (revokeSql pred succ tok) b = .ok "fenced" c ∧
    ledger.query (observeVetoSql pred succ tok) c = .ok "absent" t

private theorem vetoed {ledger pred succ tok s t ok}
    (h : fenceAbsent ledger pred succ tok s = .ok (some ok) t) :
    CheckedVeto ledger pred succ tok s t := by
  apply Triple.of_ok h
  unfold fenceAbsent
  vcgen
  all_goals subst_vars
  all_goals try contradiction
  simp only [beq_iff_eq] at *
  subst_vars
  exact ⟨_, _, _, ‹_›, ‹_›, ‹_›, ‹_›⟩

/-- Characterize the **actual** success or failure of cancellation. The
managed call, even if it loses its own reply, follows a confirmed veto and
fresh negative observation. Otherwise no managed call is issued. -/
public def VetoOrder (session : Hydra.Sql.Session) (ledger : Hydra.Sql.WriteTx)
    (pred succ : GrantId) (tok : String) (s : World) : Prop :=
    let result := cancelTakeoverSwap session ledger pred succ tok s
    (∃ err t, fenceAbsent ledger pred succ tok s = .error err t ∧ result = .error err t) ∨
    (∃ t, fenceAbsent ledger pred succ tok s = .ok none t ∧ result = .ok () t) ∨
    ∃ t, CheckedVeto ledger pred succ tok s t ∧
      result = relinquish session (ledger := ledger) (predId := pred) (succId := succ) (stageToken := tok) .absent t

public theorem cancel_order (session : Hydra.Sql.Session) (ledger : Hydra.Sql.WriteTx)
    (pred succ : GrantId) (tok : String) (s : World) :
    VetoOrder session ledger pred succ tok s := by
  unfold VetoOrder
  simp only [cancelTakeoverSwap, EIO.bind_eq]
  cases h : fenceAbsent ledger pred succ tok s with
  | error err t => exact .inl ⟨_, _, rfl, rfl⟩
  | ok answer t =>
    cases answer with
    | none => exact .inr (.inl ⟨_, rfl, EIO.pure_eq () _⟩)
    | some ok => cases ok; exact .inr (.inr ⟨_, vetoed h, rfl⟩)

/-- A snapshot at the managed effect, not an earlier absence check. The
named lease is still active under this exact predecessor. Missing or
already-finalized rows can only yield a separate read or idempotent no-op. -/
public structure Lease (i : Invocation) (c : Cut) (e : HoldEntry) : Prop where
  unique : (c.group.grants.toList.map (·.id)).Nodup
  member : e ∈ c.group.grants
  live : e.held
  same : Billed i.q.hold e
  staged : e.swappingFrom = some i.q.predecessor
  owner : i.q.token ∈ e.stageTokens
  nonempty : i.q.token ≠ ""

/-- `index` records the actual writer comparison at or after the caller
observation. Use the same cut for the pair, the token and the right to drop.
External correspondence must sample all permissions, including late writers. -/
public structure At (i : Invocation) (cut : Nat → Cut) (advance : World → World → Prop)
    (index : World → Nat) (w : World) (phase : Phase Answer) (n : Nat) (e : HoldEntry) : Prop where
  heard : Observed i advance phase w
  issued : index i.submitted ≤ index w
  ordered : index w ≤ n
  lease : Lease i (cut n) e
  policy : (cut n).group.policy.equiv i.policy

variable {i : Invocation} {cut : Nat → Cut} {advance : World → World → Prop}
  {index : World → Nat} {w : World} {phase : Phase Answer} {n : Nat} {e : HoldEntry}

/-- Destructive continuations are partial. The SQL catch branch is not
assumed safe. It owes a projection for *this* attempt and managed cut. -/
public inductive Next (site : At i cut advance index w phase n e) where
  | finalize (confirmed : ∃ reply, phase = .answered (.ok reply))
      (localGrant : e.binding ∈ held (cut n).ledger)
      (safe : ∀ id, ((cut n).group.findGrant? e.id).bind HoldEntry.predId? = some id → (cut n).idle id)
  | cancel (failure : phase = .uncertain ∨ ∃ err, phase = .answered (.error err))
      (safe : (cut n).canCancel e.id i.q.token)

variable {site : At i cut advance index w phase n e}

public def Next.result : Next site → Cut
  | .finalize .. => {cut n with group := (cut n).group.completeSwap e.id}
  | .cancel .. => {cut n with group := (cut n).group.cancelSwap e.id i.q.token}

public theorem Next.preserves (k : Next site) (covered : (cut n).covered) : k.result.covered := by
  cases k with
  | finalize _ _ safe => exact (Cut.Step.finish safe).preserves covered
  | cancel _ safe => exact (Cut.Step.cancel safe).preserves covered

/-- After an uncertain outcome, no destructive continuation exists while
this is the sole lease and a local write could still commit. The `Pending`
obligation covers the interval outside the original caller, not just return. -/
public theorem waitForResolution (site : At i cut advance index w phase n e)
    (failed : phase = .uncertain ∨ ∃ err, phase = .answered (.error err))
    {mayCommit} (allPending : Pending cut mayCommit) (live : mayCommit n i.q.token i.q.hold)
    (last : e.stageTokens = #[i.q.token]) : IsEmpty (Next site) := by
  constructor
  intro k
  cases k with
  | finalize ok => obtain ⟨_, rfl⟩ := ok; simp at failed
  | cancel _ safe =>
    rcases safe with idle | ⟨_, other⟩
    · obtain ⟨row, billed, pending⟩ := allPending _ _ _ live
      exact idle _ (.inr ⟨_, pending, rfl⟩) (billed.2.1.trans site.lease.same.2.1.symm)
    obtain ⟨tok, h, ne⟩ := other e site.lease.member rfl site.lease.live (by simp [site.lease.staged])
    exact ne (by simpa [last] using h)

/-- If a second token remains, the same failed caller can cancel without
waiting for all writers. The other token, active hold and pairing survive. -/
public theorem survivor (site : At i cut advance index w phase n e)
    (failed : phase = .uncertain ∨ ∃ err, phase = .answered (.error err))
    (covered : (cut n).covered) {other : String} (two : e.stageTokens = #[i.q.token, other])
    (different : other ≠ i.q.token) :
    ∃ k : Next site, k.result.covered ∧ k.result.group = (cut n).group.cancelSwap e.id i.q.token ∧
      ∃ row ∈ k.result.group.grants.toList, row.id = e.id ∧ row.held ∧
        row.swappingFrom = some i.q.predecessor ∧ other ∈ row.stageTokens.toList := by
  have safe : (cut n).canCancel e.id i.q.token := by
    refine .inr ⟨site.lease.nonempty, fun a mem same _ _ => ?_⟩
    have eq := List.inj_on_of_nodup_map site.lease.unique (Array.mem_toList_iff.mpr mem)
      (Array.mem_toList_iff.mpr site.lease.member) same
    exact ⟨other, by simp [eq, two], different⟩
  let k : Next site := .cancel failed safe
  refine ⟨k, k.preserves covered, rfl, ?_⟩
  simpa only [site.lease.live, k, Next.result] using cancelSwap_preserves_other_caller
    (s := (cut n).group) (Array.mem_toList_iff.mpr site.lease.member) rfl site.lease.staged
    site.lease.nonempty different (by simp [two])

public theorem cleanup (site : At i cut advance index w phase n e)
    (failed : phase = .uncertain ∨ ∃ err, phase = .answered (.error err))
    (noneDue : (cut n).idle e.id) (h : (cut n).covered) :
    ∃ k : Next site, k.result.covered ∧ k.result.group = (cut n).group.cancelSwap e.id i.q.token :=
  let k : Next site := .cancel failed (.inl noneDue)
  ⟨k, k.preserves h, rfl⟩

/-- An independent writer audit at the lease mutation. Either this row
still names a second caller, or all local holders and uncommitted writers
for this operation have been excluded. Do not infer either fact from a
transport failure. The comparison is at the managed commit, not an earlier
lane read. Match every active row including pairing and *all* tokens;
PostgreSQL may delete an inactive row rather than retain its tombstone. -/
public def Removal (i : Invocation) (cut : Nat → Cut) (n : Nat) (e : HoldEntry) : Prop :=
  ((∃ token ∈ e.stageTokens, token ≠ i.q.token) ∨
    ((∀ localRow ∈ (cut n).ledger, localRow.held → localRow.id ≠ e.id) ∧
      (∀ p ∈ (cut n).pending, p.2.1 ≠ e.id))) ∧
  (cut (n+1)).ledger = (cut n).ledger ∧ (cut (n+1)).pending = (cut n).pending ∧
  ((cut (n+1)).group.grants.toList.filter (·.held)).Perm
    ((((cut n).group.cancelSwap e.id i.q.token).grants.toList).filter (·.held))

/-- Derive a safe, token-specific cancellation rather than assuming a
continuation, a count inequality, or precertified coverage at the next cut. -/
public theorem Removal.continuation (site : At i cut advance index w phase n e)
    (failure : phase = .uncertain ∨ ∃ err, phase = .answered (.error err))
    (observed : Removal i cut n e) :
    ∃ k : Next site, k.result.group = (cut n).group.cancelSwap e.id i.q.token ∧
      ((cut n).covered → (cut (n+1)).covered) := by
  obtain ⟨proof, ledger, permissions, rows⟩ := observed
  have safe : (cut n).canCancel e.id i.q.token := by
    rcases proof with other | ⟨localFree, pendingFree⟩
    · refine .inr ⟨site.lease.nonempty, fun row mem eq _ _ => ?_⟩
      have same := List.inj_on_of_nodup_map site.lease.unique (Array.mem_toList_iff.mpr mem)
        (Array.mem_toList_iff.mpr site.lease.member) eq
      exact same.symm ▸ other
    · refine .inl ?_
      rintro _ (⟨row, mem, live, rfl⟩ | ⟨p, mem, rfl⟩)
      · exact localFree _ mem live
      · exact pendingFree p mem
  let k : Next site := .cancel failure safe
  refine ⟨k, rfl, ?_⟩
  intro h b due
  have still : b ∈ k.result.due := by
    change b ∈ (cut n).due
    simpa only [Cut.due, ledger, permissions] using due
  obtain ⟨row, mem, active, same⟩ := k.preserves h still
  have member := rows.mem_iff.mpr (List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr mem, active⟩)
  exact ⟨row, Array.mem_toList_iff.mp (List.mem_filter.mp member).1, active, same⟩

/-- **Open** projection of an actual loss. `possible` is the lane writer's
independent inventory of operations still able to commit; `commits` its
actual transitions (including after disconnect). Supply the real cut number,
authority and slot history. A late effect owes its permission at every cut
back to submission. `removes` identifies actual caller-lease removal, not a
no-op or a completion on readback. A stale absence cannot justify it. -/
public def AfterLoss (i : Invocation) (cut : Nat → Cut) (advance : World → World → Prop)
    (index : World → Nat) (w : World) (phase : Phase Answer)
    (possible commits removes : Invocation → Nat → Prop)
    (mayCommit : Nat → String → HoldEntry → Prop) : Prop :=
  Observed i advance phase w ∧ (phase = .uncertain ∨ ∃ err, phase = .answered (.error err)) ∧
  index i.submitted ≤ index w ∧ Pending cut mayCommit ∧
  (∀ n, index i.submitted ≤ n → possible i n → mayCommit n i.q.token i.q.hold) ∧
  (∀ n, commits i n → index i.submitted ≤ n ∧
    (∀ m, index i.submitted ≤ m → m ≤ n → possible i m) ∧
    ∃ row, Billed i.q.hold row ∧ row.binding ∈ held (cut (n+1)).ledger ∧
      ∀ p ∈ held (cut (n+1)).ledger, p.1 ≠ i.q.fromId) ∧
  ∀ n, removes i n → ∃ row, At i cut advance index w phase n row ∧ Removal i cut n row

/-- Every late commit excludes cancellation of the last lease at all the
preceding unresolved cuts, even after a new owner has taken over. -/
public theorem AfterLoss.noLast {possible commits removes mayCommit}
    (loss : AfterLoss i cut advance index w phase possible commits removes mayCommit)
    (site : At i cut advance index w phase n e) (last : e.stageTokens = #[i.q.token])
    {m : Nat} (late : commits i m) (later : n ≤ m) : ¬removes i n := by
  rintro dropped
  obtain ⟨_, failed, _, pending, project, order, remove⟩ := loss
  have after := site.issued.trans site.ordered
  obtain ⟨other, point, observed⟩ := remove n dropped
  obtain ⟨k, _⟩ := observed.continuation point failed
  have eq := List.inj_on_of_nodup_map site.lease.unique (Array.mem_toList_iff.mpr point.lease.member)
    (Array.mem_toList_iff.mpr site.lease.member) (point.lease.same.2.1.trans site.lease.same.2.1.symm)
  have still := project n after ((order m late).2.1 n after later)
  exact (waitForResolution point failed pending still (by rw [eq, last])).false k

/-- Reverting caller-scoped removal loses the surviving lease. -/
public theorem twoTokens :
    let id : GrantId := ⟨"B", 1001, 0, 1⟩
    let row : HoldEntry := ⟨id, 1, 19, #[], true, some 0, #["left", "right"]⟩
    let s : State := ⟨⟨"both", #[], none⟩, #[], #[row]⟩
    (s.cancelSwap id "left").grants = #[{row with stageTokens := #["right"]}] ∧
      (s.cancelSwap id "").grants[0]?.map (·.held) = some false := by
  simp [State.cancelSwap, HoldEntry.settle, Array.filter]

end Hydra.Controller.GroupEvaluationBudget.Postgres.Handoff
