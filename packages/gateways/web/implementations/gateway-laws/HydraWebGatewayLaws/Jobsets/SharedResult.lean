module

public import HydraWeb.Jobsets.SharedResult
public import HydraAdmission.SharedRealization
public import HydraEvaluationLaws.Execution.SharedAdmission
public import Init.System.IO
import all HydraAdmission.SharedRealization
import all HydraAuthority.WorkerExecution
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.LaunchRecovery
import all HydraCompletionApi.Reserved
import all HydraCompletionApi.EvidencedCompletion
import all HydraCompletionApi.GrantRecovery
import all HydraWeb.Jobsets.SharedResult
import all Init.Control.Except
import HydraFoundationProof.WP
import HydraFoundationProof.Distinct
import Std.Data.HashSet.Lemmas

/-! Calls made by the shared gateway when recording a checked realization.
A successful reply from release can report an unchanged slot. The provider
accounts for durable capacity and the caller supplies evidence of quiescence. -/

namespace Hydra.Controller.SharedRealization

open Hydra.Completion

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u v : Token}
    (hx : (x >>= f) u = .ok b v) : ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
  open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩

private theorem pure_ok_iff {α : Type} (a b : α) (u v : Token) :
    (pure a : IO α) u = .ok b v ↔ a = b ∧ u = v := by
  constructor
  · intro h
    open Hydra.WP Std.WP in set_option experimental.vcgen true in
    apply Triple.of_ok h; vcgen <;> (subst_vars; rfl)
  · rintro ⟨rfl, rfl⟩
    open Hydra.WP Std.WP in set_option experimental.vcgen true in
    exact Triple.ok_of (by vcgen)

private theorem pure_error_false {α : Type} (a : α) (err : IO.Error) (u v : Token) :
    (pure a : IO α) u = .error err v → False := by
  intro h
  open Hydra.WP Std.WP in set_option experimental.vcgen true in
  apply Triple.of_error h; vcgen

private theorem release_return {call : IO Bool} {s t : Token} :
    ((do discard call; pure true) : IO Bool) s = .ok true t ↔
      ∃ changed, call s = .ok changed t := by
  constructor
  · intro h
    unfold discard at h
    obtain ⟨_, u, h1, h2⟩ := step h
    obtain ⟨changed, w, hcall, hp⟩ := step h1
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hp
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h2
    exact ⟨changed, hcall⟩
  · rintro ⟨changed, hcall⟩
    unfold discard
    have hd : (Functor.mapConst PUnit.unit call : IO Unit) s = .ok () t :=
      (Hydra.WP.EIO.bind_of_ok _ hcall).trans ((pure_ok_iff () () t t).mpr ⟨rfl, rfl⟩)
    exact (Hydra.WP.EIO.bind_of_ok _ hd).trans ((pure_ok_iff true true t t).mpr ⟨rfl, rfl⟩)

private theorem release_error {call : IO Bool} {s t : Token} {err : IO.Error} :
    ((do discard call; pure true) : IO Bool) s = .error err t ↔
      call s = .error err t := by
  have step_err {α β : Type} {x : IO α} {f : α → IO β} {err' : IO.Error} {u v : Token}
      (hx : (x >>= f) u = .error err' v) :
      x u = .error err' v ∨ ∃ a w, x u = .ok a w ∧ f a w = .error err' v := by
    open Hydra.WP Std.WP in set_option experimental.vcgen true in
    apply Triple.of_error hx; vcgen
    · right; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
    · left; subst_vars; exact ‹x u = _›
  constructor
  · intro h
    unfold discard at h
    rcases step_err h with h1 | ⟨_, _, _, h2⟩
    · rcases step_err h1 with hcall | ⟨_, _, _, hp⟩
      · exact hcall
      · exact (pure_error_false _ _ _ _ hp).elim
    · exact (pure_error_false _ _ _ _ h2).elim
  · intro hcall
    unfold discard
    exact Hydra.WP.EIO.bind_of_error _ (Hydra.WP.EIO.bind_of_error _ hcall)

private theorem replyAccepts (reply : Authorized.ResolveResult) :
    ((reply == .committed || reply == .alreadyCommitted) = true) ↔
      reply = .committed ∨ reply = .alreadyCommitted := by cases reply <;> decide

private theorem completed {Decision Read : Type} (lease : Lease Decision Read)
    (decision : Decision) (s t : Token) :
    lease.complete decision s = .ok true t ↔
      ∃ observation u changed,
        lease.pool.store.resolve lease.key lease.dispatch.claimant lease.dispatch.assignment decision s =
          .ok observation u ∧
        (observation = .committed ∨ observation = .alreadyCommitted) ∧
        lease.pool.store.release lease.key lease.dispatch.assignment u = .ok changed t := by
  unfold Lease.complete Pool.complete
  constructor
  · intro good
    obtain ⟨reply, u, resolved, done⟩ := step good
    by_cases admitted : (reply == .committed || reply == .alreadyCommitted) = true
    · rw [ite_eq_left admitted] at done
      obtain ⟨changed, call⟩ := release_return.mp done
      exact ⟨reply, u, changed, resolved, (replyAccepts reply).mp admitted, call⟩
    · rw [ite_eq_right admitted] at done
      cases ((pure_ok_iff ..).mp done).1
  · rintro ⟨reply, u, changed, resolved, admitted, release⟩
    rw [Hydra.WP.EIO.bind_of_ok _ resolved, ite_eq_left ((replyAccepts reply).mpr admitted)]
    exact release_return.mpr ⟨changed, release⟩

private theorem completion_error {Decision Read : Type} (lease : Lease Decision Read)
    (decision : Decision) (s t : Token) (err : IO.Error) :
    lease.complete decision s = .error err t ↔
      lease.pool.store.resolve lease.key lease.dispatch.claimant lease.dispatch.assignment decision s =
        .error err t ∨
      ∃ observation u,
        lease.pool.store.resolve lease.key lease.dispatch.claimant lease.dispatch.assignment decision s =
          .ok observation u ∧
        (observation = .committed ∨ observation = .alreadyCommitted) ∧
        lease.pool.store.release lease.key lease.dispatch.assignment u = .error err t := by
  unfold Lease.complete Pool.complete
  have step_err {α β : Type} {x : IO α} {f : α → IO β} {err' : IO.Error} {u v : Token}
      (hx : (x >>= f) u = .error err' v) :
      x u = .error err' v ∨ ∃ a w, x u = .ok a w ∧ f a w = .error err' v := by
    open Hydra.WP Std.WP in set_option experimental.vcgen true in
    apply Triple.of_error hx; vcgen
    · right; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
    · left; subst_vars; exact ‹x u = _›
  constructor
  · intro failed
    rcases step_err failed with denied | ⟨reply, u, resolved, failure⟩
    · exact .inl denied
    · by_cases admitted : (reply == .committed || reply == .alreadyCommitted) = true
      · rw [ite_eq_left admitted] at failure
        exact .inr ⟨reply, u, resolved, (replyAccepts reply).mp admitted, release_error.mp failure⟩
      · rw [ite_eq_right admitted] at failure
        exact (pure_error_false _ _ _ _ failure).elim
  · rintro (denied | ⟨reply, u, resolved, admitted, release⟩)
    · exact Hydra.WP.EIO.bind_of_error _ denied
    · rw [Hydra.WP.EIO.bind_of_ok _ resolved, ite_eq_left ((replyAccepts reply).mpr admitted)]
      exact release_error.mpr release

section Interrupt

open Hydra.SharedAdmission Hydra.WorkerExecution Hydra.StandingObligation

variable {Principal Occurrence Decision Read : Type} {pool : Pool Decision Read}
    {lease : Lease Decision Read} {key : Key} {descriptor : String} {s t : Token}
    (acquired : pool.acquire key descriptor s = .ok (.acquired lease) t)
    (group : Ledger Principal Occurrence UInt64 UInt64 String)

include acquired in
/-- The pool fixes the operation and claimant but uses the returned
assignment. Only assignment zero can match a closed group's first grant.
The comparison does not establish the identity of the issuing authority. -/
public theorem Lease.binding_iff :
    (lease.key, lease.dispatch) = group.binding ↔
      group.execution = ⟨key, 0, ⟨0, none, descriptor⟩⟩ ∧ lease.dispatch.assignment = 0 := by
  unfold Pool.acquire at acquired
  obtain ⟨_, _, _, next⟩ := step acquired
  obtain ⟨_, _, _, grant⟩ := step next
  split at grant
  · exfalso; exact ((pure_ok_iff ..).mp grant).1 |> fun h => by cases h
  · exfalso; exact ((pure_ok_iff ..).mp grant).1 |> fun h => by cases h
  · exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok grant; vcgen
  · exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok grant; vcgen
  · obtain ⟨_, _, _, launch⟩ := step grant
    split at launch
    · obtain ⟨h, _⟩ := (pure_ok_iff ..).mp launch
      cases h
      obtain ⟨⟨k, op, ⟨claimant, expected, work⟩⟩, _, _, _, _, initial⟩ := group
      change expected = none at initial
      subst expected
      simp [Ledger.binding, firstDispatch, eq_comm, and_comm, and_assoc, and_left_comm]
    · obtain ⟨h, _⟩ := (pure_ok_iff ..).mp launch
      cases h
    · obtain ⟨h, _⟩ := (pure_ok_iff ..).mp launch
      cases h

include acquired in
/-- Interpret subscriber withdrawals at the interruption effect using
the acquired lease. Assume the authority protects this cut, supplies the
original requests and matches every live reason for this work. A tuple
mismatch leaves the phase alone. The logical hold predicate is preserved. -/
public theorem Lease.withdrawals [DecidableEq Principal] [DecidableEq Occurrence]
    {Intent Time : Type*} {Work : Type}
    (requests : Key → Hydra.RequestResolution.Request Principal Intent Time)
    (owners : ∀ r ∈ group.members, (requests r.key).authorizesWithdrawal r.key r.owner)
    (receipts : List (Key × Occurrence)) (policy : Policy Occurrence Work)
    (journal : Hydra.Delivery.Journal (Key × Occurrence)) (now : Nat) (active : Set Key)
    (work : Work)
    (cut : ∀ r, r ∈ group.reasons receipts ↔ r ∈ liveReasons policy journal now active work)
    (commands : List (Key × Principal)) (allowed : Bool) :
    let current := commands.foldl (fun l c => l.withdraw c.1 c.2) group
    let remaining := commands.foldl (fun a c => (requests c.1).withdraw c.1 c.2 a) active
    let test := current.interrupt receipts (lease.key, lease.dispatch) allowed
    (∀ r, r ∈ current.reasons receipts ↔ r ∈ liveReasons policy journal now remaining work) ∧
    (∀ phase, test phase =
      if group.execution = ⟨key, 0, ⟨0, none, descriptor⟩⟩ ∧ lease.dispatch.assignment = 0
      then reconcile (allowed = true) (owing policy journal now) remaining work phase else phase) ∧
    (∀ phase, (test phase).holds ↔ phase.holds) := by
  intro current remaining test
  obtain ⟨bound, live, exactPhase⟩ :=
    group.withdrawal_trace receipts requests owners policy journal now active work cut commands allowed
  refine ⟨live, ?_, ?_⟩
  · intro phase
    have binding := Lease.binding_iff acquired group
    split
    · rename_i matched
      unfold test
      rw [binding.mpr matched]
      exact exactPhase phase
    · rename_i mismatch
      exact current.interrupt_mismatch receipts (fun h => mismatch (binding.mp (h.trans bound))) allowed phase
  · intro phase
    unfold test Ledger.interrupt
    split
    · cases phase <;> simp [Phase.holds, Phase.advance]
    · rfl

end Interrupt

end Hydra.Controller.SharedRealization

namespace Hydra.Web.Jobsets.SharedResult

open Hydra.Controller.SharedRealization

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem policy_read {config : Config} {bytes : ByteArray}
    (ok : binding config = .ok bytes) :
    Policy.read bytes = some ⟨2, config.tools.store, config.tools.storeDir.toString,
      config.workers.map support⟩ := by
  unfold binding at ok
  dsimp only at ok
  split at ok
  · cases ok; assumption
  · cases ok

/-- The policy bytes pin exactly what the requirement check consults.
No JSON round-trip premise is needed because each opener checks its encoding. -/
public theorem same_support {old current : Config} {bytes : ByteArray}
    {first next : Array Hydra.Controller.JobsetDispatch.Worker}
    (original : binding old = .ok bytes) (reopened : binding current = .ok bytes)
    (before : old.workers = some first) (after : current.workers = some next) :
    old.tools.store = current.tools.store ∧ old.tools.storeDir.toString = current.tools.storeDir.toString ∧
      ∀ system, first.any (·.systems.contains system) = next.any (·.systems.contains system) := by
  have eq := Option.some.inj ((policy_read original).symm.trans (policy_read reopened))
  simp only [Policy.mk.injEq, before, after, Option.map_some, Option.some.injEq, true_and] at eq
  refine ⟨eq.1, eq.2.1, fun system => ?_⟩
  have supported (ws : Array Hydra.Controller.JobsetDispatch.Worker) :
      system ∈ support ws ↔ ws.any (·.systems.contains system) = true := by
    simp [support, List.mem_distinct, Array.any_eq_true, Array.mem_iff_getElem]
  apply Bool.eq_iff_iff.mpr
  rw [← supported, ← supported, eq.2.2]

private def resolveReceipt (lease : Lease) {admission : Admission}
    (observed : ObservedRealization admission) : IO Hydra.Completion.Authorized.ResolveResult :=
  let receipt : Receipt := ⟨Binding.forDispatch lease.key lease.dispatch,
    observed.bundle.client.store, observed.result.path, observed.result.worker⟩
  lease.pool.store.resolve lease.key lease.dispatch.claimant lease.dispatch.assignment
    (.succeeded (Lean.toJson receipt).compress.toUTF8)

/-- The authority reported a commit or replay for the checked receipt.
Release of that exact assignment then returned either Boolean. -/
public def CompletionCalls (lease : Lease) {admission : Admission}
    (observed : ObservedRealization admission) (s t : Token) : Prop :=
  ∃ observation u changed,
    resolveReceipt lease observed s = .ok observation u ∧
    (observation = .committed ∨ observation = .alreadyCommitted) ∧
    lease.pool.store.release lease.key lease.dispatch.assignment u = .ok changed t

/-- A positive reply requires the matching descriptor and both calls in order. -/
public theorem complete_iff {lease : Lease} {origin : String} {ordinal : Nat}
    {admission : Admission} (observed : ObservedRealization admission) {s t : Token} :
    complete lease origin ordinal admission observed s = .ok true t ↔
      (Publication.describe origin ordinal admission).encode = lease.dispatch.descriptor ∧
        CompletionCalls lease observed s t := by
  unfold complete
  split
  · rename_i admitted
    rw [and_iff_right (beq_iff_eq.mp admitted)]
    exact completed _ _ _ _
  · rename_i denied
    simp only [beq_iff_eq] at denied
    constructor
    · intro h
      exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok h; vcgen
    · exact fun h => (denied h.1).elim

/-- Resolve raised an error, or reported a commit and the exact release raised it. -/
public def CompletionCallError (lease : Lease) {admission : Admission}
    (observed : ObservedRealization admission) (s t : Token) (err : IO.Error) : Prop :=
  resolveReceipt lease observed s = .error err t ∨
    ∃ observation u, resolveReceipt lease observed s = .ok observation u ∧
      (observation = .committed ∨ observation = .alreadyCommitted) ∧
      lease.pool.store.release lease.key lease.dispatch.assignment u = .error err t

/-- After the descriptor check the gateway propagates the exact call error. -/
public theorem complete_error_iff {lease : Lease} {origin : String} {ordinal : Nat}
    {admission : Admission} (observed : ObservedRealization admission) {s t : Token} {err : IO.Error}
    (matched : (Publication.describe origin ordinal admission).encode = lease.dispatch.descriptor) :
    complete lease origin ordinal admission observed s = .error err t ↔
      CompletionCallError lease observed s t err := by
  unfold complete
  split
  · exact completion_error _ _ _ _ _
  · rename_i denied
    exact (denied (beq_iff_eq.mpr matched)).elim

/-- A different work description fails at the guard with the input IO state. -/
public theorem complete_mismatch {lease : Lease} {origin : String} {ordinal : Nat}
    {admission : Admission} (observed : ObservedRealization admission) (s : Token)
    (mismatch : (Publication.describe origin ordinal admission).encode ≠ lease.dispatch.descriptor) :
    ∃ err, complete lease origin ordinal admission observed s = .error err s := by
  unfold complete
  split
  · rename_i matched
    exact (mismatch (beq_iff_eq.mp matched)).elim
  · exact ⟨_, by
      open Hydra.WP Std.WP in set_option experimental.vcgen true in
      exact Triple.error_of (by vcgen)⟩

open Hydra.Completion Hydra.Controller

local notation "Dispatch" => GrantRecovery.Dispatch UInt64 UInt64 String

variable {pool : Pool} {key : Key} {expected : PublicationDispatch.Description}
  {s t : Token} {dispatch : Dispatch} {bytes : ByteArray} {result : Realized}

/-- Historical evidence accepted for this dispatch. The stored worker store
is descriptive. It does not authenticate a gateway or a reservation history. -/
public def Matches (key : Key) (dispatch : Dispatch) (bytes : ByteArray) (result : Realized) : Prop :=
  ∃ raw receipt, String.fromUTF8? bytes = some raw ∧
    (Lean.Json.parse raw >>= Lean.fromJson?).toOption = some (receipt : Receipt) ∧
    receipt.binding = Binding.forDispatch key dispatch ∧
    result = ⟨receipt.outputPath, receipt.worker⟩

private theorem receipt_iff : Receipt.read key dispatch bytes = some result ↔
    Matches key dispatch bytes result := by
  unfold Receipt.read Matches
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
  simp only [guard, beq_iff_eq]
  constructor
  · rintro ⟨raw, text, receipt, decoded, _, checked, shown⟩
    split at checked
    · cases shown; exact ⟨raw, receipt, text, decoded, by assumption, rfl⟩
    · cases checked
  · rintro ⟨raw, receipt, text, decoded, bound, rfl⟩
    exact ⟨raw, text, receipt, decoded, (), by rw [ite_eq_left bound]; rfl, rfl⟩

/-- A terminal read and a grant receipt for operation zero of the same
generation report the same assignment, even after a successful release. -/
public def Winning (pool : Pool) (key : Key) (expected : PublicationDispatch.Description)
    (dispatch : Dispatch) (s t : Token) : Prop :=
  ∃ assignment outcome u, dispatch = ⟨0, 0, assignment, expected.encode⟩ ∧
    pool.store.authority key s = .ok (.terminal assignment outcome) u ∧
    pool.store.lookupGrantReceipt key 0 ⟨0, none, expected.encode⟩ u =
      .ok (some (.recorded (.granted assignment))) t

private theorem winning_iff : pool.terminalDispatch key expected.encode s = .ok (some dispatch) t ↔
    Winning pool key expected dispatch s t := by
  unfold SharedRealization.Pool.terminalDispatch Winning
  constructor
  · intro ok
    obtain ⟨entry, u, authority, more⟩ := step ok
    cases entry with
    | unknown => cases ((pure_ok_iff ..).mp more).1
    | pending _ => cases ((pure_ok_iff ..).mp more).1
    | terminal _ _ =>
      obtain ⟨grant, _, lookup, done⟩ := step more
      rcases grant with _ | ⟨⟨(_|_)⟩|_|_⟩
      · cases ((pure_ok_iff ..).mp done).1
      · dsimp only at done
        split at done
        case isFalse => cases ((pure_ok_iff ..).mp done).1
        rename_i eq
        cases eq_of_beq eq
        obtain ⟨h, rfl⟩ := (pure_ok_iff ..).mp done
        cases h
        exact ⟨_, _, u, rfl, authority, lookup⟩
      · cases ((pure_ok_iff ..).mp done).1
      · cases ((pure_ok_iff ..).mp done).1
      · cases ((pure_ok_iff ..).mp done).1
  · rintro ⟨assignment, outcome, u, rfl, authority, lookup⟩
    rw [Hydra.WP.EIO.bind_of_ok _ authority]
    dsimp only
    erw [Hydra.WP.EIO.bind_of_ok _ lookup]
    dsimp only
    rw [ite_eq_left (by simp)]
    exact (pure_ok_iff ..).mpr ⟨rfl, rfl⟩

/-- A displayed result needs the original evidence and the later matching
winning assignment. No other status can carry the displayed worker and path. -/
public theorem observe_iff {status : Observation} :
    observe pool key expected s = .ok (status, some result) t ↔
      status = .terminal .succeeded ∧ ∃ bytes u dispatch,
        pool.read key s = .ok (.terminal (.succeeded bytes)) u ∧
        Winning pool key expected dispatch u t ∧ Matches key dispatch bytes result := by
  unfold observe
  constructor
  · intro ok
    obtain ⟨history, u, read, rest⟩ := step ok
    rcases history with _ | _ | ⟨(_|_|_)⟩
    · cases ((pure_ok_iff ..).mp rest).1
    · cases ((pure_ok_iff ..).mp rest).1
    · obtain ⟨winner, _, won, done⟩ := step rest
      cases winner with
      | none => cases ((pure_ok_iff ..).mp done).1
      | some dispatch =>
        obtain ⟨eq, rfl⟩ := (pure_ok_iff ..).mp done
        obtain ⟨rfl, decoded⟩ := Prod.mk.inj eq
        exact ⟨rfl, _, u, dispatch, read, winning_iff.mp won, receipt_iff.mp decoded⟩
    · cases ((pure_ok_iff ..).mp rest).1
    · cases ((pure_ok_iff ..).mp rest).1
  · rintro ⟨rfl, bytes, u, dispatch, read, won, valid⟩
    rw [Hydra.WP.EIO.bind_of_ok _ read]
    dsimp only
    rw [Hydra.WP.EIO.bind_of_ok _ (winning_iff.mpr won)]
    dsimp only
    rw [receipt_iff.mpr valid]
    exact (pure_ok_iff ..).mpr ⟨rfl, rfl⟩

/-- The dispatch had a durable claim. Retiring it after a launch does
not erase that fact. An unused retirement cannot stand in for it. -/
public def Claimed (pool : Pool) (key : Key) (expected : PublicationDispatch.Description)
    (dispatch : Dispatch) (s t : Token) : Prop :=
  ∃ assignment u permission, dispatch = ⟨0, 0, assignment, expected.encode⟩ ∧
    pool.store.lookupGrantReceipt key 0 ⟨0, none, expected.encode⟩ s =
      .ok (some (.recorded (.granted assignment))) u ∧
    pool.launches.read key dispatch u = .ok permission t ∧
    (permission = .claimed ∨ permission = .retiredClaimed)

/-- A replay can return true after the exact slot was already released.
The final Boolean distinguishes a fresh release from this repeated call. -/
public def Settled (pool : Pool) (key : Key) (dispatch : Dispatch)
    (decision : Evidenced.Decision ByteArray) (changed : Bool) (s t : Token) : Prop :=
  ∃ u answer, pool.store.resolve key dispatch.claimant dispatch.assignment decision s =
      .ok answer u ∧
    (answer = .committed ∨ answer = .alreadyCommitted) ∧
    pool.store.release key dispatch.assignment u = .ok changed t

private theorem settled_iff {decision : Evidenced.Decision ByteArray} :
    pool.complete key dispatch decision s = .ok true t ↔
      ∃ changed, Settled pool key dispatch decision changed s t := by
  have h := SharedRealization.completed
    (⟨pool, key, dispatch⟩ : Lease) decision s t
  unfold Settled
  constructor
  · intro ok
    obtain ⟨answer, u, changed, resolved, positive, released⟩ := h.mp ok
    exact ⟨changed, u, answer, resolved, positive, released⟩
  · rintro ⟨changed, u, answer, resolved, positive, released⟩
    exact h.mpr ⟨answer, u, changed, resolved, positive, released⟩

private theorem recovery_iff {inspect : Dispatch → IO (Option (Evidenced.Decision ByteArray))} :
    pool.recoverCompleted key expected.encode inspect s = .ok true t ↔
      ∃ dispatch u v decision changed, Claimed pool key expected dispatch s u ∧
        inspect dispatch u = .ok (some decision) v ∧
        Settled pool key dispatch decision changed v t := by
  unfold SharedRealization.Pool.recoverCompleted
  constructor
  · intro ok
    obtain ⟨grant, a, lookup, more⟩ := step ok
    rcases grant with _ | ⟨⟨(_|_)⟩|_|_⟩
    · cases ((pure_ok_iff ..).mp more).1
    · obtain ⟨permission, u, seen, more⟩ := step more
      cases permission <;> try cases ((pure_ok_iff ..).mp more).1
      all_goals
        obtain ⟨decision, v, inspected, done⟩ := step more
        cases decision <;> try cases ((pure_ok_iff ..).mp done).1
        obtain ⟨changed, settled⟩ := settled_iff.mp done
        exact ⟨_, u, v, _, changed, ⟨_, a, _, rfl, lookup, seen, by simp⟩, inspected, settled⟩
    · cases ((pure_ok_iff ..).mp more).1
    · exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok more; vcgen
    · exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok more; vcgen
  · rintro ⟨dispatch, u, v, decision, changed, ⟨_, a, _, rfl, lookup, seen, status⟩,
      inspected, settled⟩
    erw [Hydra.WP.EIO.bind_of_ok _ lookup]
    dsimp only
    erw [Hydra.WP.EIO.bind_of_ok _ seen]
    rcases status with rfl | rfl
    all_goals
      dsimp only [firstDispatch]
      rw [Hydra.WP.EIO.bind_of_ok _ inspected]
      dsimp only
      exact settled_iff.mpr ⟨changed, settled⟩

/-- The direct gateway replays only a failure or a bound success.
An uncertain, pending or cancelled result supplies no recovery evidence. -/
public def Replayable (key : Key) (dispatch : Dispatch) : Evidenced.Decision ByteArray → Prop
  | .succeeded bytes => ∃ result, Matches key dispatch bytes result
  | .failed => True
  | .cancelled => False

/-- Exact recovery sequence. A positive reply requires the original claimed
grant, a fresh terminal assignment check, the recorded result for that dispatch,
a positive resolution and a release call. The reply erases whether release
changed the ledger. Ordering these reads in one history and establishing the
physical end of the call are independent obligations. -/
public theorem recover_iff :
    recover pool key expected s = .ok true t ↔
      ∃ dispatch u w v decision changed,
        Claimed pool key expected dispatch s u ∧ Winning pool key expected dispatch u w ∧
        pool.read key w = .ok (.terminal decision) v ∧ Replayable key dispatch decision ∧
        Settled pool key dispatch decision changed v t := by
  unfold recover
  rw [recovery_iff]
  constructor
  · rintro ⟨d, u, v, decision, changed, claim, inspect, settled⟩
    obtain ⟨winner, w, won, more⟩ := step inspect
    cases winner with
    | none => cases ((pure_ok_iff ..).mp more).1
    | some win =>
      dsimp only at more
      split at more
      case isFalse => cases ((pure_ok_iff ..).mp more).1
      rename_i eq
      cases eq_of_beq eq
      obtain ⟨status, _, read, done⟩ := step more
      rcases status with _ | _ | ⟨(_|_|_)⟩
      · cases ((pure_ok_iff ..).mp done).1
      · cases ((pure_ok_iff ..).mp done).1
      · dsimp only at done
        split at done
        case isFalse => cases ((pure_ok_iff ..).mp done).1
        rename_i present
        obtain ⟨h, hv⟩ := (pure_ok_iff ..).mp done
        cases h
        rw [hv] at read
        obtain ⟨result, seen⟩ := Option.isSome_iff_exists.mp present
        exact ⟨_, u, w, v, _, changed, claim, winning_iff.mp won, read,
          ⟨result, receipt_iff.mp seen⟩, settled⟩
      · obtain ⟨h, hv⟩ := (pure_ok_iff ..).mp done
        cases h
        rw [hv] at read
        exact ⟨_, u, w, v, _, changed, claim, winning_iff.mp won, read, True.intro, settled⟩
      · cases ((pure_ok_iff ..).mp done).1
  · rintro ⟨d, u, w, v, decision, changed, claim, won, read, valid, settled⟩
    refine ⟨d, u, v, decision, changed, claim, ?_, settled⟩
    rw [Hydra.WP.EIO.bind_of_ok _ (winning_iff.mpr won)]
    dsimp only
    rw [ite_eq_left (by simp), Hydra.WP.EIO.bind_of_ok _ read]
    cases decision with
    | succeeded bytes =>
      obtain ⟨result, matchesResult⟩ := valid
      dsimp only
      rw [receipt_iff.mpr matchesResult]
      exact (pure_ok_iff ..).mpr ⟨rfl, rfl⟩
    | failed => exact (pure_ok_iff ..).mpr ⟨rfl, rfl⟩
    | cancelled => cases valid

end Hydra.Web.Jobsets.SharedResult
