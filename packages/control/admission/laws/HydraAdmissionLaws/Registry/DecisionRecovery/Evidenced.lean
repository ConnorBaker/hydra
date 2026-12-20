module

public import HydraAdmissionLaws.Registry.DecisionRecovery.Guarded
public import HydraCompletionLaws.Execution.Persistence
import all HydraAdmissionLaws.Registry.DecisionRecovery.Guarded
import all HydraAdmissionLaws.Registry.DecisionRecovery
import all HydraCompletionLaws.Execution.Persistence
import all HydraAuthorityLaws.Execution.ConcurrentGrants
import all HydraAuthorityLaws.Execution.InvocationHistory
import all HydraAuthority.CompletionJournal
import HydraAuthorityLaws.CompletionJournal
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.GrantRecovery
public import HydraAuthorityLaws.Execution.GrantRecovery
import all HydraCompletionApi.EvidencedCompletion
import all HydraCompletionApi.Completion
import all HydraAdmission.Recoverable
import all HydraAuthorityLaws.Execution.RequestResolution
import all HydraAuthorityLaws.Execution.RequestResolution.Refinement
public import HydraFoundationProof.WP

/-! Reconcile a guarded controller report with decoded SQLite or PostgreSQL
transactions at one generation. The suffix may settle any assignment of
that generation but cannot grant new work. Decoding, serialization and the
right to settle must be justified by the provider. -/

namespace Hydra.Controller.DecisionRecovery.Guarded

open Hydra.Completion Hydra.RequestResolution Hydra.Persistence
open GrantRecovery (Dispatch project)
open ConcurrentGrants
open Hydra.WP

namespace EvidencedHistory

open Authorized (Assignment)

/-- Operations tracked on the generation of the first commit. -/
public inductive Call (Reference : Type) where
  /-- Retrieve the decision and its evidence. -/
  | read
  /-- Commit or compare an evidenced decision under a claimed assignment. -/
  | resolve (who : UInt64) (stamp : Assignment) (decision : Evidenced.Decision Reference)
  /-- Remove one independently quiescent assignment from the inventory. -/
  | settle (stamp : Assignment)

/-- The observed answer, if the transaction's response arrived. -/
public inductive Reply (Reference : Type) where
  /-- The decision, absent before commitment. -/
  | read (decision : Option (Evidenced.Decision Reference))
  /-- The result of the guarded comparison. -/
  | resolved (result : Authorized.ResolveResult)
  /-- Whether the physical hold was removed by this call. -/
  | settled (removed : Bool)

/-- Decoded grant rows and two additional projections for the selected
generation. Hold membership is independent of the terminal decision. -/
public structure Rows (Reference : Type) where
  /-- The existing status-only projection. -/
  authority : Sql.Rows
  /-- Full terminal decision including its success reference. -/
  recorded : Option (Evidenced.Decision Reference)
  /-- All held assignments at this generation. -/
  held : Finset Assignment

variable {R : Type} [DecidableEq R]

/-- Interpret a decoded transaction. Preserve the adapter's comparison
order and require exact evidence before confirming a status replay. -/
public def execute (engine : Sql.Engine) (key : Key) (rows : Rows R) :
    Call R → Reply R × Rows R
  | .read => (.read rows.recorded, rows)
  | .settle n => (.settled (decide (n ∈ rows.held)), {rows with held := rows.held.erase n})
  | .resolve who stamp decision =>
    let compare := match engine with
      | .sqlite => rows.authority.sqliteResolve
      | .postgres => rows.authority.postgresResolve
    let (receipt, updated) := compare key who stamp decision.status
    let result := if receipt = .alreadyCommitted ∧ rows.recorded ≠ some decision then
        .conflict else receipt
    let recorded := if receipt = .committed then some decision else rows.recorded
    (.resolved result, ⟨updated, recorded, rows.held⟩)

/-- The caller's expected answers after the winning proposal. Only an
exact settlement can remove the corresponding hold. -/
public def answer (owner : UInt64) (stamp : Assignment) (accepted : Evidenced.Decision R)
    (held : Finset Assignment) : Call R → Reply R × Finset Assignment
  | .read => (.read (some accepted), held)
  | .settle n => (.settled (decide (n ∈ held)), held.erase n)
  | .resolve who n proposed =>
    (.resolved (if who = owner ∧ n = stamp then
      if proposed = accepted then .alreadyCommitted else .conflict
    else .stale), held)

variable {engine : Sql.Engine} {key : Key} {owner : UInt64} {stamp : Assignment}
  {accepted : Evidenced.Decision R} {before : Sql.Ledger} {after : Sql.Rows}

private theorem terminal (reachable : Relation.ReflTransGen GrantRecovery.State.Step .empty before)
    (write : (project before).GuardedWrite after key owner stamp accepted.status)
    (engine : Sql.Engine) (held : Finset Assignment) (call : Call R) :
    execute engine key ⟨after, some accepted, held⟩ call =
      (answer owner stamp accepted held call).map id (fun h => ⟨after, some accepted, h⟩) := by
  cases call with
  | read | settle => rfl
  | resolve who n proposed =>
    obtain ⟨eq, _, _, pg, lite⟩ := GrantRecovery.retry_after_write reachable write
      .refl who n proposed.status
    subst after
    cases engine <;> simp only [execute, pg, lite, answer, Prod.map, id_eq,
      GrantRecovery.retryResult, ne_eq, Option.some.injEq]
    all_goals
      by_cases same : proposed = accepted
      · subst proposed; split_ifs <;> simp_all
      · split_ifs <;> grind

private theorem ordered {order : List (Invocation (Call R) (Reply R))}
    {held : Finset Assignment} {final : Rows R}
    (reachable : Relation.ReflTransGen GrantRecovery.State.Step .empty before)
    (write : (project before).GuardedWrite after key owner stamp accepted.status)
    (batches : Sql.Batches (execute engine key) ⟨after, some accepted, held⟩ order final) :
    Agrees (answer owner stamp accepted) held order ∧
    final = ⟨after, some accepted,
      order.foldl (fun h i => (answer owner stamp accepted h i.call).2) held⟩ := by
  induction order generalizing held with
  | nil => cases batches; exact ⟨trivial, rfl⟩
  | cons i rest ih =>
    cases batches with
    | next applied returned tail =>
      rw [terminal reachable write] at applied
      simp only [Prod.map, id_eq, Prod.mk.injEq] at applied
      obtain ⟨rfl, rfl⟩ := applied
      obtain ⟨agrees, finalEq⟩ := ih tail
      exact ⟨⟨returned, agrees⟩, finalEq⟩

/-- Inventory at the end of any transaction prefix. The order includes
effective settlements even when their callers received no reply. -/
public theorem still_held (order : List (Invocation (Call R) (Reply R)))
    (held : Finset Assignment) (n : Assignment) :
    n ∈ order.foldl (fun h i => (answer owner stamp accepted h i.call).2) held ↔
      n ∈ held ∧ ∀ i ∈ order, i.call ≠ .settle n := by
  induction order generalizing held with
  | nil => simp
  | cons i tail ih =>
    rw [List.foldl_cons, ih]
    cases i with
    | mk time action observed =>
      cases action <;> simp [answer, Finset.mem_erase]; grind

private theorem position {order : List (Invocation (Call R) (Reply R))}
    {held : Finset Assignment} {i : Invocation (Call R) (Reply R)}
    {time : Nat} {value : Reply R}
    (agrees : Agrees (answer owner stamp accepted) held order) (included : i ∈ order)
    (observed : i.reply = some (time, value)) :
    ∃ prior later, order = prior ++ i :: later ∧
      let current := prior.foldl (fun h j => (answer owner stamp accepted h j.call).2) held
      (answer owner stamp accepted current i.call).1 = value := by
  induction order generalizing held with
  | nil => contradiction
  | cons head tail ih =>
    rw [List.mem_cons] at included
    rcases included with rfl | member
    · exact ⟨[], _, rfl, agrees.1 _ observed⟩
    · obtain ⟨prior, later, presentation, classified⟩ := ih agrees.2 member
      exact ⟨head :: prior, later, by simp [presentation], classified⟩

/-- A delivered answer in the caller history has an actual position in
the selected order. Its hold inventory depends only on the preceding
settlements. Repeated comparisons and reads use the same winning decision. -/
public theorem observed {calls order : List (Invocation (Call R) (Reply R))}
    {first i : Invocation (Call R) (Reply R)} {held : Finset Assignment}
    {time : Nat} {value : Reply R}
    (schedule : Schedule calls (first :: order))
    (agrees : Agrees (answer owner stamp accepted) held order)
    (member : i ∈ calls) (other : i ≠ first)
    (received : i.reply = some (time, value)) :
    ∃ prior later current, order = prior ++ i :: later ∧
      (∀ n, n ∈ current ↔ n ∈ held ∧ ∀ j ∈ prior, j.call ≠ .settle n) ∧
      (answer owner stamp accepted current i.call).1 = value := by
  have included := schedule.occurrences.2.2 i member (by simp [received])
  obtain ⟨prior, later, atCall, result⟩ :=
    position agrees ((List.mem_cons.mp included).resolve_left other) received
  exact ⟨prior, later, _, atCall, still_held prior held, result⟩

end EvidencedHistory


open EvidencedHistory (Rows Call Reply)

local notation "Dispatch64" => Dispatch UInt64 UInt64 String

variable {R E Owner Intent Time Provenance Failure : Type}
  [DecidableEq R] [Preorder Time]
  {original provider : Hydra.RequestResolution.Request Owner Intent Time}
  {policy rules : Policy Owner Intent UInt64 Provenance Time R Failure}
  {authentic : Hydra.RequestResolution.Request Owner Intent Time → Dispatch64 → E → Prop}
  {decode : E → Report UInt64 Provenance Time R Failure}

/-- At the first comparison the polled dispatch is still current. Supply a
single protected order starting with the runner's own resolution and the
decoded transactions at this key, including every applied unanswered call.
The adapter attributes the actual guard call by its distinct start.
Both engine orders recover the classified proposal. Later observations and
retries agree on that full decision while settlements alone affect holds. -/
public theorem evidenced_history
    {store : EvidenceStore UInt64 UInt64 String R}
    {work : Key → Dispatch64 → IO (Option E)}
    {classify : Key → Dispatch64 → E → IO (Option (Evidenced.Decision R))}
    {w : Dispatch64} {e : E} {result : Except IO.Error Authorized.ResolveResult}
    {s t : World} {decision : Evidenced.Decision R}
    {log : Journal UInt64 UInt64 String} {before : Evidenced.State UInt64 UInt64 String R}
    {engine : Sql.Engine} {slots : Finset Authorized.Assignment}
    {calls order : List (Invocation (Call R) (Reply R))} {final : Rows R}
    {first : Invocation (Call R) (Reply R)}
    (restriction : provider.Restricts rules original policy)
    (run : Recoverable.runEvidenced store original.key work classify s =
      ⟨⟨.resolutionAttempted w e result, decision⟩, t⟩)
    (cut : before.authority = log.recover)
    (poll : ∀ a, store.execution.dispatch original.key s = .ok (some w) a →
      ∃ pre, pre <+: log ∧ (Journal.recover pre).pendingDispatch original.key = some w)
    (auth : ∀ a b, work original.key w a = .ok (some e) b →
      authentic original w e ∧ (decode e).attempt.claimant = w.claimant ∧
      (decode e).attempt.assignment = w.assignment)
    (check : ∀ b c, classify original.key w e b = .ok (some decision) c →
      provider.propose rules (decode e).attempt (decode e).observed = some decision)
    (cuts : Sql.Cuts calls (first :: order))
    (invoked : Nat → World → World → Prop)
    (pair : ∀ c, (store.resolve original.key w.claimant w.assignment decision).toBaseIO c =
      ⟨result, t⟩ →
      invoked first.start c t ∧
      first.call = .resolve w.claimant w.assignment decision ∧
      first.reply.map Prod.snd = result.toOption.map EvidencedHistory.Reply.resolved ∧
      before.authority.pendingDispatch original.key = some w ∧
      Sql.Batches (EvidencedHistory.execute engine original.key)
        ⟨project before.authority, none, slots⟩ (first :: order) final) :
    let after := (before.resolve original.key w.claimant w.assignment decision).2
    let answer := EvidencedHistory.answer w.claimant w.assignment decision
    authentic original w e ∧
    original.admits policy (decode e).attempt (decode e).observed ∧
    original.resolve policy (decode e).attempt (decode e).observed before = (some .committed, after) ∧
    after.read original.key = .terminal decision ∧
    (∃ req, Winner after.authority original.key w.operation req w.assignment decision.status ∧
      w = ⟨w.operation, req.claimant, w.assignment, req.descriptor⟩) ∧
    (∀ r, result = .ok r → r = .committed) ∧
    (∃ c, invoked first.start c t ∧
      (store.resolve original.key w.claimant w.assignment decision).toBaseIO c = ⟨result, t⟩) ∧
    first ∈ calls ∧ first.call = .resolve w.claimant w.assignment decision ∧
    first.reply.map Prod.snd = result.toOption.map EvidencedHistory.Reply.resolved ∧
    Schedule calls (first :: order) ∧ Agrees answer slots order ∧
    final = ⟨project after.authority, some decision,
      order.foldl (fun h i => (answer h i.call).2) slots⟩ := by
  intro after answer
  obtain ⟨_, _, c, _, _, _, guard⟩ :=
    runner (execution := store.execution) (work := work) (classify := classify) (k := original.key) run
  obtain ⟨attributed, sent, reply, pending, rows⟩ := pair c guard
  have reachable : Relation.ReflTransGen GrantRecovery.State.Step .empty before.authority := by
    rw [cut]
    exact Journal.steps_of_replay .empty log
  have committed := (resolve_pending pending decision.status).1
  have won := (before.resolve_committed original.key w.claimant w.assignment decision committed).1
  have write : (project before.authority).GuardedWrite (project after.authority)
      original.key w.claimant w.assignment decision.status := by
    have erase : after.authority = _ := before.resolve_forget original.key w.claimant w.assignment decision
    rw [erase, GrantRecovery.guarded_write_iff, GrantRecovery.sqlite_resolve_refines reachable,
      GrantRecovery.postgres_resolve_refines reachable]
    simp only [Prod.map, id_eq, committed, and_self]
  have step : EvidencedHistory.execute engine original.key ⟨project before.authority, none, slots⟩ first.call =
      (.resolved .committed, ⟨project after.authority, some decision, slots⟩) := by
    obtain ⟨pg, lite⟩ := (GrantRecovery.guarded_write_iff ..).mp write
    rw [sent]
    cases engine <;> simp [EvidencedHistory.execute, pg, lite]
  cases rows with
  | next applied returned tail =>
    rw [step] at applied
    cases applied
    have observed : ∀ r, result = .ok r → r = .committed := by
      intro r eq
      rw [eq] at reply
      cases saw : first.reply with
      | none => rw [saw] at reply; contradiction
      | some pair =>
        have got := returned pair saw
        rw [saw, Option.map_some, ← got] at reply
        cases reply
        rfl
    obtain ⟨trusted, admitted, resolved, read, winner, _⟩ :=
      evidenced restriction run cut poll auth check (after := after)
        (fun _ _ => ⟨Prod.ext won rfl, observed⟩)
    exact ⟨trusted, admitted, resolved, read, winner, observed, ⟨c, attributed, guard⟩,
      cuts.schedule.occurrences.1 (List.mem_cons_self ..), sent, reply, cuts.schedule,
      EvidencedHistory.ordered reachable write tail⟩

end Hydra.Controller.DecisionRecovery.Guarded
