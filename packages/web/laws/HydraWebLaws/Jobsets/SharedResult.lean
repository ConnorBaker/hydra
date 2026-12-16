module

public import HydraWeb.Jobsets.SharedResult
public import HydraAdmission.SharedRealization
public import HydraExecutionLaws.SharedAdmission
public import Init.System.IO
import all HydraAdmission.SharedRealization
import all HydraAuthority.WorkerExecution
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.LaunchRecovery
import all HydraCompletionApi.Reserved
import all HydraCompletionApi.EvidencedCompletion
import all HydraCompletionApi.GrantRecovery
import all HydraWeb.Jobsets.SharedResult
import all Init.System.IO
import all Init.System.ST
import all Init.Control.Except
import HydraFoundation.EST

/-! Calls made by the shared gateway when recording a checked realization.
A successful reply from release can report an unchanged slot. The provider
accounts for durable capacity and the caller supplies evidence of quiescence. -/

namespace Hydra.Controller.SharedRealization

open Hydra.Completion

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem release_return {call : IO Bool} {s t : Token} :
    ((do discard call; pure true) : IO Bool) s = .ok true t ↔
      ∃ changed, call s = .ok changed t := by
  change EST.bind (EST.bind call (fun _ => EST.pure PUnit.unit)) (fun _ => EST.pure true) s = _ ↔ _
  unfold EST.bind
  cases call s <;> simp [EST.pure]

private theorem release_error {call : IO Bool} {s t : Token} {err : IO.Error} :
    ((do discard call; pure true) : IO Bool) s = .error err t ↔
      call s = .error err t := by
  change EST.bind (EST.bind call (fun _ => EST.pure PUnit.unit)) (fun _ => EST.pure true) s = _ ↔ _
  unfold EST.bind
  cases call s <;> simp [EST.pure]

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
    obtain ⟨reply, u, resolved, done⟩ := EST.bind_ok.mp good
    by_cases admitted : (reply == .committed || reply == .alreadyCommitted) = true
    · rw [ite_eq_left admitted] at done
      obtain ⟨changed, call⟩ := release_return.mp done
      exact ⟨reply, u, changed, resolved, (replyAccepts reply).mp admitted, call⟩
    · rw [ite_eq_right admitted] at done
      cases done
  · rintro ⟨reply, u, changed, resolved, admitted, release⟩
    apply EST.bind_ok.mpr
    refine ⟨reply, u, resolved, ?_⟩
    rw [ite_eq_left ((replyAccepts reply).mpr admitted)]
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
  constructor
  · intro failed
    obtain denied | ⟨reply, u, resolved, failure⟩ := EST.bind_error.mp failed
    · exact .inl denied
    · by_cases admitted : (reply == .committed || reply == .alreadyCommitted) = true
      · rw [ite_eq_left admitted] at failure
        exact .inr ⟨reply, u, resolved, (replyAccepts reply).mp admitted, release_error.mp failure⟩
      · rw [ite_eq_right admitted] at failure
        cases failure
  · rintro (denied | ⟨reply, u, resolved, admitted, release⟩)
    · exact EST.bind_error.mpr (.inl denied)
    · apply EST.bind_error.mpr
      refine .inr ⟨reply, u, resolved, ?_⟩
      rw [ite_eq_left ((replyAccepts reply).mpr admitted)]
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
  obtain ⟨_, _, _, next⟩ := EST.bind_ok.mp acquired
  obtain ⟨_, _, _, grant⟩ := EST.bind_ok.mp next
  split at grant <;> try cases grant
  obtain ⟨_, _, _, launch⟩ := EST.bind_ok.mp grant
  split at launch <;> cases launch
  obtain ⟨⟨k, op, ⟨claimant, expected, work⟩⟩, _, _, _, _, initial⟩ := group
  change expected = none at initial
  subst expected
  simp [Ledger.binding, firstDispatch, eq_comm, and_comm, and_assoc, and_left_comm]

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
    simp [support, Array.any_eq_true, Array.mem_iff_getElem]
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
      cases h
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
  · exact ⟨_, rfl⟩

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
    obtain ⟨entry, u, authority, more⟩ := Hydra.EST.bind_ok.mp ok
    cases entry <;> try cases more
    obtain ⟨grant, _, lookup, done⟩ := Hydra.EST.bind_ok.mp more
    rcases grant with _ | ⟨⟨(_|_)⟩|_|_⟩ <;> try cases done
    dsimp only at done
    split at done
    case isFalse => cases done
    rename_i eq
    cases eq_of_beq eq
    cases done
    exact ⟨_, _, u, rfl, authority, lookup⟩
  · rintro ⟨assignment, outcome, u, rfl, authority, lookup⟩
    apply Hydra.EST.bind_ok.mpr
    refine ⟨_, u, authority, Hydra.EST.bind_ok.mpr ⟨_, t, lookup, ?_⟩⟩
    dsimp only
    rw [ite_eq_left (by simp)]
    rfl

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
    obtain ⟨history, u, read, rest⟩ := Hydra.EST.bind_ok.mp ok
    rcases history with _ | _ | ⟨(_|_|_)⟩ <;> try cases rest
    obtain ⟨winner, _, won, done⟩ := Hydra.EST.bind_ok.mp rest
    cases winner <;> try cases done
    rename_i dispatch
    change EST.Out.ok (_, Receipt.read key dispatch _) _ = _ at done
    obtain ⟨eq, rfl⟩ := EST.Out.ok.inj done
    obtain ⟨rfl, decoded⟩ := Prod.mk.inj eq
    exact ⟨rfl, _, u, dispatch, read, winning_iff.mp won, receipt_iff.mp decoded⟩
  · rintro ⟨rfl, bytes, u, dispatch, read, won, valid⟩
    apply Hydra.EST.bind_ok.mpr
    refine ⟨_, u, read, Hydra.EST.bind_ok.mpr ⟨_, t, winning_iff.mpr won, ?_⟩⟩
    dsimp only
    rw [receipt_iff.mpr valid]
    rfl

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
    obtain ⟨grant, a, lookup, more⟩ := Hydra.EST.bind_ok.mp ok
    rcases grant with _ | ⟨⟨(_|_)⟩|_|_⟩ <;> try cases more
    obtain ⟨permission, u, seen, more⟩ := Hydra.EST.bind_ok.mp more
    cases permission <;> try cases more
    all_goals
      obtain ⟨decision, v, inspected, done⟩ := Hydra.EST.bind_ok.mp more
      cases decision <;> try cases done
      obtain ⟨changed, settled⟩ := settled_iff.mp done
      exact ⟨_, u, v, _, changed, ⟨_, a, _, rfl, lookup, seen, by simp⟩, inspected, settled⟩
  · rintro ⟨dispatch, u, v, decision, changed, ⟨_, a, _, rfl, lookup, seen, status⟩,
      inspected, settled⟩
    apply Hydra.EST.bind_ok.mpr
    refine ⟨_, a, lookup, Hydra.EST.bind_ok.mpr ⟨_, u, seen, ?_⟩⟩
    rcases status with rfl | rfl
    all_goals exact Hydra.EST.bind_ok.mpr ⟨_, v, inspected, settled_iff.mpr ⟨changed, settled⟩⟩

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
    obtain ⟨winner, w, won, more⟩ := Hydra.EST.bind_ok.mp inspect
    cases winner <;> try cases more
    dsimp only at more
    split at more
    case isFalse => cases more
    rename_i eq
    cases eq_of_beq eq
    obtain ⟨status, _, read, done⟩ := Hydra.EST.bind_ok.mp more
    rcases status with _ | _ | ⟨(_|_|_)⟩ <;> try cases done
    · dsimp only at done
      split at done
      case isFalse => cases done
      rename_i present
      cases done
      obtain ⟨result, seen⟩ := Option.isSome_iff_exists.mp present
      exact ⟨_, u, w, v, _, changed, claim, winning_iff.mp won, read,
        ⟨result, receipt_iff.mp seen⟩, settled⟩
    · exact ⟨_, u, w, v, _, changed, claim, winning_iff.mp won, read, trivial, settled⟩
  · rintro ⟨d, u, w, v, decision, changed, claim, won, read, valid, settled⟩
    refine ⟨d, u, v, decision, changed, claim, ?_, settled⟩
    apply Hydra.EST.bind_ok.mpr
    refine ⟨_, w, winning_iff.mpr won, ?_⟩
    dsimp only
    rw [ite_eq_left (by simp)]
    apply Hydra.EST.bind_ok.mpr
    refine ⟨_, v, read, ?_⟩
    cases decision with
    | succeeded bytes =>
      obtain ⟨result, matchesResult⟩ := valid
      dsimp only
      rw [receipt_iff.mpr matchesResult]
      rfl
    | failed => rfl
    | cancelled => cases valid

end Hydra.Web.Jobsets.SharedResult
