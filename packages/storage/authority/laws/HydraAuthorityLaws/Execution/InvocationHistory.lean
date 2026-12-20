module

public import HydraAuthorityLaws.Execution.ConcurrentGrants
public import HydraAuthority.AuthorityPromotion
public import HydraAuthority.CompletionJournal
import all HydraAuthorityLaws.Execution.ConcurrentGrants
import all HydraAuthority.CompletionJournal
import HydraAuthorityLaws.CompletionJournal
public import HydraAuthorityLaws.Execution.GrantRecovery
import all HydraCompletionApi.GrantRecovery
import all HydraAuthority.AuthorityPromotion

/-! A protected journal is an observation of calls at one authority.
An adapter supplies the invocations available at each cut. Each committed
occurrence has one logical entry, even if storage coalesces records. -/

namespace Hydra.InvocationHistory

open ConcurrentGrants

variable {Call Model : Type*} {Reply : Type}
  {step : Model → Call → Reply × Model} {initial : Model}
  {history later : List (Invocation Call Reply)} {log suffix : List Call}

/-- One common order respects response precedence, produces the observed
replies and accounts for the exact committed sequence. Unanswered calls
may have committed. A retry is a separate occurrence of the same command. -/
public def Explains (step : Model → Call → Reply × Model) (initial : Model)
    (history : List (Invocation Call Reply)) (log : List Call) : Prop :=
  ∃ order, Schedule history order ∧ Agrees step initial order ∧ order.map Invocation.call = log

/-- Count occurrences even when the same command is submitted repeatedly.
Every answered call contributes, and the log never exceeds what was submitted. -/
public theorem Explains.bounds (h : Explains step initial history log) :
    ((history.filter (·.reply.isSome)).map Invocation.call).Subperm log ∧
      log.Subperm (history.map Invocation.call) := by
  obtain ⟨order, ⟨_, _, ⟨keep, perm⟩, _⟩, _, rfl⟩ := h
  have sub : (history.filter (·.reply.isSome)).Sublist
      (history.filter (fun i => i.reply.isSome || keep i.start)) := by
    refine List.sublist_filter_iff.mpr ⟨history.filter (·.reply.isSome), List.filter_sublist, ?_⟩
    rw [List.filter_filter]
    exact List.filter_congr fun i _ => by cases i.reply <;> simp
  exact ⟨(sub.map _).subperm.trans (perm.symm.map _).subperm,
    (perm.map _).subperm.trans (List.filter_sublist.map _).subperm⟩

/-- Forgetting the command log recovers the ordinary final-state contract. -/
public theorem Explains.admits (h : Explains step initial history log) :
    Admits step initial history (· = log.foldl (fun s c => (step s c).2) initial) := by
  obtain ⟨order, sch, ok, rfl⟩ := h
  exact ⟨order, sch, ok, by rw [List.foldl_map]⟩

/-- A surplus of entries in any selected class forces a call without
a reply in every explaining order, even if an identical retry succeeded. -/
public theorem unanswered_of_surplus {order : List (Invocation Call Reply)}
    (schedule : Schedule history order) (p : Call → Bool)
    (more : ((history.filter (·.reply.isSome)).filter (p ∘ Invocation.call)).length <
      ((order.map Invocation.call).filter p).length) :
    ∃ i ∈ order, p i.call ∧ i.reply = none := by
  by_contra absent
  rw [List.filter_map, List.length_map] at more
  have answered : ((order.filter (·.reply.isSome)).filter (p ∘ Invocation.call)) =
      order.filter (p ∘ Invocation.call) := by
    rw [List.filter_filter]
    refine List.filter_congr fun i hi => ?_
    cases h : i.reply with
    | some r => simp
    | none =>
      have skip : ¬ p i.call := fun on => absent ⟨i, hi, on, h⟩
      simp [skip]
  obtain ⟨_, _, ⟨_, perm⟩, _⟩ := schedule
  have incl : order.Subperm history := perm.subperm.trans List.filter_sublist.subperm
  have kept := (incl.filter (·.reply.isSome)).filter (p ∘ Invocation.call)
  rw [answered] at kept
  exact (Nat.not_lt_of_le kept.length_le) more

/-- Concatenate fixed orders without reassigning the entries of the first
order to later retries. -/
public theorem schedule_append {left right : List (Invocation Call Reply)}
    (first : Schedule history left) (second : Schedule later right)
    (distinct : (history.map Invocation.start).Disjoint (later.map Invocation.start))
    (compatible : ∀ i ∈ history, ∀ j ∈ later, ∀ r ∈ j.reply, i.start ≤ r.1) :
    Schedule (history ++ later) (left ++ right) := by
  have lsub := first.occurrences.1
  have rsub := second.occurrences.1
  obtain ⟨fresh, time, ⟨keep, p⟩, precedence⟩ := first
  obtain ⟨fresh', time', ⟨keep', q⟩, precedence'⟩ := second
  refine ⟨?_, ?_, ?_, List.pairwise_append.mpr ⟨precedence, precedence',
      fun i hi j hj => compatible i (lsub hi) j (rsub hj)⟩⟩
  · rw [List.map_append, List.nodup_append]
    exact ⟨fresh, fresh', List.disjoint_iff_ne.mp distinct⟩
  · intro i hi
    exact (List.mem_append.mp hi).elim (time i) (time' i)
  · let both := fun n => if n ∈ history.map Invocation.start then keep n else keep' n
    refine ⟨both, ?_⟩
    rw [List.filter_append]
    apply List.Perm.append
    · refine p.trans (List.Perm.of_eq (List.filter_congr fun i hi => ?_))
      simp only [both, ite_eq_left (List.mem_map_of_mem hi)]
    · refine q.trans (List.Perm.of_eq (List.filter_congr fun i hi => ?_))
      have absent := List.disjoint_left.mp distinct.symm (List.mem_map_of_mem hi)
      simp only [both, ite_eq_right absent]

/-- Preserve each observed reply in the two given orders. -/
public theorem agrees_append {left right : List (Invocation Call Reply)}
    (first : Agrees step initial left)
    (second : Agrees step (left.foldl (fun s i => (step s i.call).2) initial) right) :
    Agrees step initial (left ++ right) := by
  induction left generalizing initial with
  | nil => exact second
  | cons i is ih =>
    simp only [Agrees, List.cons_append] at first ⊢
    exact ⟨first.1, ih first.2 second⟩

/-- Continue the same serialization from its interpreted state. The two
cohorts have distinct invocation identities. Overlap is permitted so long
as no response in the second cohort precedes a start in the first. -/
public theorem Explains.append (first : Explains step initial history log)
    (second : Explains step (log.foldl (fun s c => (step s c).2) initial) later suffix)
    (distinct : (history.map Invocation.start).Disjoint (later.map Invocation.start))
    (compatible : ∀ i ∈ history, ∀ j ∈ later, ∀ r ∈ j.reply, i.start ≤ r.1) :
    Explains step initial (history ++ later) (log ++ suffix) := by
  obtain ⟨left, p, a, rfl⟩ := first
  obtain ⟨right, q, b, rfl⟩ := second
  refine ⟨left ++ right, schedule_append p q distinct compatible, ?_, List.map_append⟩
  rw [List.foldl_map] at b
  exact agrees_append a b

/-- After promotion, only the continuation beyond a protected prefix needs
a new explanation. Its starting state must be the result of that prefix. -/
public theorem Explains.served {before after : AuthorityPromotion.State Call}
    {epoch : Nat} {snapshot : List Call}
    (first : Explains step initial history before.protectedLog)
    (steps : Relation.ReflTransGen AuthorityPromotion.State.Step before after)
    (read : after.CanServe epoch snapshot)
    (second : Explains step (before.protectedLog.foldl (fun s c => (step s c).2) initial)
      later (snapshot.drop before.protectedLog.length))
    (distinct : (history.map Invocation.start).Disjoint (later.map Invocation.start))
    (compatible : ∀ i ∈ history, ∀ j ∈ later, ∀ r ∈ j.reply, i.start ≤ r.1) :
    Explains step initial (history ++ later) snapshot := by
  obtain ⟨rest, rfl⟩ := AuthorityPromotion.State.served_prefix_of_steps steps read
  rw [List.drop_left] at second
  exact first.append second distinct compatible

section Completion

open Hydra.Completion
open GrantRecovery (Request Receipt State)

variable {Op Worker Work : Type*} [DecidableEq Op] [DecidableEq Worker] [DecidableEq Work]
  {key : Key} {op : Op} {req : Request Worker Work} {receipt : Receipt}

/-- Completion commands use the same sequential interpretation as recovery. -/
public abbrev completion (state : State Op Worker Work) (cmd : Journal.Command Op Worker Work) :=
  cmd.run state

private theorem recorded_in_log (journal : Journal Op Worker Work)
    (recorded : journal.recover.records (key, op) = some ⟨req, receipt⟩) :
    Journal.Command.grant key op req ∈ journal := by
  induction journal using List.reverseRecOn with
  | nil => contradiction
  | append_singleton prior cmd ih =>
    have next : (cmd.run (Journal.recover prior)).2.records (key, op) = some ⟨req, receipt⟩ := by
      rw [← Journal.commit_refines]
      exact recorded
    rw [List.mem_append]
    cases cmd with
    | reserve => exact .inl (ih next)
    | resolve =>
      left
      apply ih
      simp only [Journal.Command.run, State.resolve] at next
      split at next
      · exact next
      · split at next <;> exact next
    | grant k o r =>
      simp only [Journal.Command.run, State.grant] at next
      split at next
      · simp only [Prod.map, id_eq, GrantRecovery.State.remember, Semantics.WithReceipts.updateKey] at next
        split at next
        · rename_i same
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
          cases next
          exact .inr (List.mem_singleton_self _)
        · exact .inl (ih next)
      · exact .inl (ih next)

/-- An exact receipt observed in an explained journal identifies an actual
grant invocation with that generation, operation, claimant and descriptor.
Conflicts and claimant mismatches are insufficient. -/
public theorem receipt_invoked
    {calls : List (Invocation (Journal.Command Op Worker Work) Journal.Reply)}
    {journal : Journal Op Worker Work}
    (h : Explains completion .empty calls journal)
    (seen : journal.recover.lookupGrantReceipt key op req = some (.recorded receipt)) :
    ∃ i ∈ calls, i.call = .grant key op req := by
  apply List.mem_map.mp
  apply h.bounds.2.subset
  apply recorded_in_log (receipt := receipt)
  simp only [State.lookupGrantReceipt, Option.map_eq_some_iff] at seen
  obtain ⟨⟨request, result⟩, stored, classification⟩ := seen
  unfold GrantRecovery.Record.classify at classification
  split at classification
  · contradiction
  split at classification
  · rename_i same
    cases classification
    subst req
    exact stored
  · contradiction

/-- A protected receipt, including a refusal or a grant whose own reply was
lost, comes from the original calls. Its exact retry at any later serving
snapshot returns the recorded result without changing current authority. -/
public theorem protected_receipt
    {calls : List (Invocation (Journal.Command Op Worker Work) Journal.Reply)}
    {before after : AuthorityPromotion.State (Journal.Command Op Worker Work)}
    (h : Explains completion .empty calls before.protectedLog)
    (seen : (Journal.recover before.protectedLog).lookupGrantReceipt key op req =
      some (.recorded receipt))
    (steps : Relation.ReflTransGen AuthorityPromotion.State.Step before after)
    {epoch : Nat} {snapshot : Journal Op Worker Work}
    (read : after.CanServe epoch snapshot) :
    (∃ i ∈ calls, i.call = .grant key op req) ∧
      snapshot.recover.grant key op req = (.recorded receipt, snapshot.recover) := by
  refine ⟨receipt_invoked h seen, ?_⟩
  obtain ⟨rest, rfl⟩ := AuthorityPromotion.State.served_prefix_of_steps steps read
  exact State.lookupGrantReceipt_agrees_with_replay _ _ _ _
    (State.lookupGrantReceipt_survives_steps (Journal.steps_of_append _ rest) _ _ _ seen)

/-- Promotion permits this suffix. The observed grant with a lost reply
has an explanation if it was invoked. The same protected prefix and served
receipt have no explanation from the reservation alone, or with an
unanswered grant naming another expected assignment. -/
public theorem promotion_requires_invocation :
    let key : Key := ⟨1, 0⟩
    let req : Request Unit Unit := ⟨(), none, ()⟩
    let reserve : Invocation (Journal.Command Unit Unit Unit) Journal.Reply :=
      ⟨0, .reserve key, some (1, .reserved)⟩
    let lost : Invocation (Journal.Command Unit Unit Unit) Journal.Reply :=
      ⟨2, .grant key () req, none⟩
    let prefixLog := [reserve.call]
    let snapshot : Journal Unit Unit Unit := prefixLog ++ [lost.call]
    let before : AuthorityPromotion.State _ := ⟨⟨1, prefixLog⟩, prefixLog, List.prefix_rfl⟩
    let after : AuthorityPromotion.State _ := ⟨⟨2, snapshot⟩, prefixLog, List.prefix_append _ _⟩
    Explains completion .empty [reserve] prefixLog ∧
      AuthorityPromotion.State.Step before after ∧ after.CanServe 2 snapshot ∧
      snapshot.recover.lookupGrantReceipt key () req = some (.recorded (.granted 0)) ∧
      Explains completion .empty [reserve, lost] snapshot ∧
      ¬ Explains completion .empty [reserve] snapshot ∧
      ¬ Explains completion .empty [reserve, { lost with call := .grant key () ⟨(), some 0, ()⟩ }]
        snapshot := by
  intro key req reserve lost prefixLog snapshot before after
  have first : Explains completion .empty [reserve] prefixLog := by
    refine ⟨[reserve], ⟨by simp, ?_, ⟨fun _ => true, by simp⟩, by simp⟩, ?_, rfl⟩
    · simp [reserve]
    · simp [Agrees, reserve, completion, Journal.Command.run]
  have step : AuthorityPromotion.State.Step before after :=
    .promote before ⟨2, snapshot⟩ ⟨Nat.lt_succ_self 1, List.prefix_append _ _⟩
  have serve : after.CanServe 2 snapshot := ⟨rfl, after.covers, List.prefix_rfl⟩
  refine ⟨first, step, serve, rfl, ?_, ?_, ?_⟩
  · refine first.served (later := [lost]) (.single step) serve ?_ ?_ ?_
    · refine ⟨[lost], ⟨by simp, ?_, ⟨fun _ => true, by simp⟩, by simp⟩, ?_, rfl⟩
      · simp [lost]
      · simp [Agrees, lost]
    · simp [reserve, lost]
    · simp [lost]
  · intro invented
    have bad := invented.bounds.2.length_le
    simp [snapshot, prefixLog] at bad
  · intro substituted
    have bad := receipt_invoked (key := key) (op := ()) (req := req)
      (receipt := .granted 0) substituted rfl
    simp [reserve, req] at bad

end Completion
end Hydra.InvocationHistory
