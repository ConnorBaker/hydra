module
public import HydraWeb.Jobsets.SharedResult
public import HydraWeb.Jobsets.Verdict
public import HydraWeb.Jobsets.Scoped
public import HydraWebGatewayLaws.Jobsets.Remote
public import HydraEvaluationLaws.Execution.SharedAdmission
public import HydraWebLocalLaws.Jobsets
public import HydraFoundationProof.WP
import HydraWebGatewayLaws.Jobsets.IOBridge
import HydraFoundationProof.Distinct
import all HydraAdmission.SharedRealization
import all HydraAuthority.WorkerExecution
import all HydraCompletionApi.AuthorizedCompletion
import all HydraDirect.JobsetDispatch
import all HydraJobsetApi.Service.Types
import all HydraWeb.Jobsets.Remote.Execution
import all HydraWeb.Jobsets.Scoped
import all HydraWeb.Jobsets.SelectedPublication
import all HydraWeb.Jobsets.SharedResult
import all HydraWeb.Jobsets.Verdict
import all HydraWebGatewayLaws.Jobsets.Remote

/-! Calls made by the shared gateway when recording a checked realization,
plus verdict, unreserved-resolution, decision-status, and scoped-lane laws. -/

namespace Hydra.Controller.SharedRealization
open Hydra.Completion Hydra.WP Hydra.Web.Jobsets

private theorem replyAccepts (reply : Authorized.ResolveResult) :
    ((reply == .committed || reply == .alreadyCommitted) = true) ↔
      reply = .committed ∨ reply = .alreadyCommitted := by cases reply <;> decide

private theorem completed {Decision Read : Type} (lease : Lease Decision Read)
    (decision : Decision) (s t : World) :
    lease.complete decision s = .ok true t ↔
      ∃ observation u changed,
        lease.pool.store.resolve lease.key lease.dispatch.claimant lease.dispatch.assignment decision s =
          .ok observation u ∧
        (observation = .committed ∨ observation = .alreadyCommitted) ∧
        lease.pool.store.release lease.key lease.dispatch.assignment u = .ok changed t := by
  open Hydra.WP Std.WP in
  unfold Lease.complete Pool.complete
  refine ⟨fun ok => ?_, fun ⟨reply, u, changed, resolved, admitted, release⟩ => ?_⟩
  · apply Triple.of_ok ok; set_option experimental.vcgen true in vcgen
    cases ‹Authorized.ResolveResult› <;> simp_all <;> exact absurd ‹_ = true ∨ _ = true› (by decide)
  · rw [EIO.bind_of_ok _ resolved, ite_eq_left ((replyAccepts reply).mpr admitted)]
    exact IOBridge.discard_pure_iff.mpr ⟨changed, release⟩

private theorem completion_error {Decision Read : Type} (lease : Lease Decision Read)
    (decision : Decision) (s t : World) (err : IO.Error) :
    lease.complete decision s = .error err t ↔
      lease.pool.store.resolve lease.key lease.dispatch.claimant lease.dispatch.assignment decision s =
        .error err t ∨
      ∃ observation u,
        lease.pool.store.resolve lease.key lease.dispatch.claimant lease.dispatch.assignment decision s =
          .ok observation u ∧
        (observation = .committed ∨ observation = .alreadyCommitted) ∧
        lease.pool.store.release lease.key lease.dispatch.assignment u = .error err t := by
  open Hydra.WP Std.WP in
  unfold Lease.complete Pool.complete
  refine ⟨fun failed => ?_, fun h => ?_⟩
  · apply Triple.of_error failed; set_option experimental.vcgen true in vcgen <;> simp_all
    cases ‹Authorized.ResolveResult› <;> simp_all <;> exact absurd ‹_ = true ∨ _ = true› (by decide)
  · rcases h with denied | ⟨reply, u, resolved, admitted, release⟩
    · exact EIO.bind_of_error _ denied
    · rw [EIO.bind_of_ok _ resolved, ite_eq_left ((replyAccepts reply).mpr admitted)]
      exact IOBridge.discard_pure_error_iff.mpr release

section Interrupt
open Hydra.SharedAdmission Hydra.WorkerExecution Hydra.StandingObligation
variable {Principal Occurrence Decision Read : Type} {pool : Pool Decision Read}
    {lease : Lease Decision Read} {key : Key} {descriptor : String} {s t : World}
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
  obtain ⟨_, _, _, next⟩ := EIO.bind_ok acquired; obtain ⟨_, _, _, grant⟩ := EIO.bind_ok next
  split at grant <;> first | cases (EIO.pure_ok grant).1 | exact (EIO.throw_ok_absurd grant).elim |
    (obtain ⟨_, _, _, launch⟩ := EIO.bind_ok grant; split at launch
     · obtain ⟨h, _⟩ := EIO.pure_ok launch; cases h
       obtain ⟨⟨k, op, ⟨claimant, expected, work⟩⟩, _, _, _, _, initial⟩ := group
       change expected = none at initial; subst expected
       simp [Ledger.binding, firstDispatch, eq_comm, and_comm, and_assoc, and_left_comm]
     all_goals cases (EIO.pure_ok launch).1)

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
    (journal : Hydra.Semantics.TwoStageLedger.Journal (Key × Occurrence)) (now : Nat) (active : Set Key)
    (work : Work) (cut : ∀ r, r ∈ group.reasons receipts ↔ r ∈ liveReasons policy journal now active work)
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
  refine ⟨live, fun phase => ?_, fun phase => ?_⟩
  · have binding := Lease.binding_iff acquired group
    split
    · rename_i m; exact (by unfold test; rw [binding.mpr m]; exact exactPhase phase)
    · rename_i m; exact current.interrupt_mismatch receipts (fun h => m (binding.mp (h.trans bound))) allowed phase
  · unfold test Ledger.interrupt; split <;> [cases phase <;> simp [Phase.holds, Phase.advance]; rfl]
end Interrupt
end Hydra.Controller.SharedRealization

namespace Hydra.Web.Jobsets.SharedResult
open Hydra.Controller.SharedRealization Hydra.WP

private theorem policy_read {config : Config} {bytes : ByteArray} (ok : binding config = .ok bytes) :
    Policy.read bytes = some ⟨2, config.tools.store, config.tools.storeDir.toString,
      config.workers.map support⟩ := by
  unfold binding at ok; dsimp only at ok; split at ok <;> cases ok; assumption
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
  have supp (ws : Array Hydra.Controller.JobsetDispatch.Worker) (s : String) :
      s ∈ support ws ↔ ws.any (·.systems.contains s) = true := by
    simp [support, List.mem_distinct, Array.any_eq_true, Array.mem_iff_getElem]
  exact ⟨eq.1, eq.2.1, fun s => by rw [Bool.eq_iff_iff, ← supp, ← supp, eq.2.2]⟩
private def resolveReceipt (lease : Lease) {admission : Admission}
    (observed : ObservedRealization admission) : IO Hydra.Completion.Authorized.ResolveResult :=
  let receipt : Receipt := ⟨Binding.forDispatch lease.key lease.dispatch,
    observed.bundle.client.store, observed.result.path, observed.result.worker⟩
  lease.pool.store.resolve lease.key lease.dispatch.claimant lease.dispatch.assignment
    (.succeeded (Lean.toJson receipt).compress.toUTF8)
/-- The authority reported a commit or replay for the checked receipt.
Release of that exact assignment then returned either Boolean. -/
public def CompletionCalls (lease : Lease) {admission : Admission}
    (observed : ObservedRealization admission) (s t : World) : Prop :=
  ∃ observation u changed,
    resolveReceipt lease observed s = .ok observation u ∧
    (observation = .committed ∨ observation = .alreadyCommitted) ∧
    lease.pool.store.release lease.key lease.dispatch.assignment u = .ok changed t
/-- A positive reply requires the matching descriptor and both calls in order. -/
public theorem complete_iff {lease : Lease} {origin : String} {ordinal : Nat}
    {admission : Admission} (observed : ObservedRealization admission) {s t : World} :
    complete lease origin ordinal admission observed s = .ok true t ↔
      (Publication.describe origin ordinal admission).encode = lease.dispatch.descriptor ∧
        CompletionCalls lease observed s t := by
  unfold complete; split <;> rename_i h
  · rw [and_iff_right (beq_iff_eq.mp h)]; exact completed _ _ _ _
  · simp only [beq_iff_eq] at h; exact ⟨fun ok => (EIO.throw_bind_ok_absurd ok).elim, fun c => (h c.1).elim⟩
/-- Resolve raised an error, or reported a commit and the exact release raised it. -/
public def CompletionCallError (lease : Lease) {admission : Admission}
    (observed : ObservedRealization admission) (s t : World) (err : IO.Error) : Prop :=
  resolveReceipt lease observed s = .error err t ∨
    ∃ observation u, resolveReceipt lease observed s = .ok observation u ∧
      (observation = .committed ∨ observation = .alreadyCommitted) ∧
      lease.pool.store.release lease.key lease.dispatch.assignment u = .error err t
/-- After the descriptor check the gateway propagates the exact call error. -/
public theorem complete_error_iff {lease : Lease} {origin : String} {ordinal : Nat}
    {admission : Admission} (observed : ObservedRealization admission) {s t : World} {err : IO.Error}
    (matched : (Publication.describe origin ordinal admission).encode = lease.dispatch.descriptor) :
    complete lease origin ordinal admission observed s = .error err t ↔
      CompletionCallError lease observed s t err := by
  unfold complete; split <;> rename_i h
  · exact completion_error _ _ _ _ _
  · exact (h (beq_iff_eq.mpr matched)).elim
/-- A different work description fails at the guard with the input IO state. -/
public theorem complete_mismatch {lease : Lease} {origin : String} {ordinal : Nat}
    {admission : Admission} (observed : ObservedRealization admission) (s : World)
    (mismatch : (Publication.describe origin ordinal admission).encode ≠ lease.dispatch.descriptor) :
    ∃ err, complete lease origin ordinal admission observed s = .error err s := by
  unfold complete; split <;> [exact (mismatch (beq_iff_eq.mp ‹_›)).elim; exact ⟨_, EIO.bind_throw_eq _ _ s⟩]

open Hydra.Completion Hydra.Controller
local notation "Dispatch" => GrantRecovery.Dispatch UInt64 UInt64 String
variable {pool : Pool} {key : Key} {expected : PublicationDispatch.Description}
  {s t : World} {dispatch : Dispatch} {bytes : ByteArray} {result : Realized}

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
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard, beq_iff_eq]
  refine ⟨fun ⟨raw, text, r, dec, _, chk, eq⟩ => ?_, fun ⟨raw, r, text, dec, b, eq⟩ => ?_⟩
  · split at chk <;> cases chk; cases eq; exact ⟨raw, r, text, dec, ‹_›, rfl⟩
  · subst eq; exact ⟨raw, text, r, dec, (), by simp [b], rfl⟩
/-- A terminal read and a grant receipt for operation zero of the same
generation report the same assignment, even after a successful release. -/
public def Winning (pool : Pool) (key : Key) (expected : PublicationDispatch.Description)
    (dispatch : Dispatch) (s t : World) : Prop :=
  ∃ assignment outcome u, dispatch = ⟨0, 0, assignment, expected.encode⟩ ∧
    pool.store.authority key s = .ok (.terminal assignment outcome) u ∧
    pool.store.lookupGrantReceipt key 0 ⟨0, none, expected.encode⟩ u =
      .ok (some (.recorded (.granted assignment))) t
private theorem winning_iff : pool.terminalDispatch key expected.encode s = .ok (some dispatch) t ↔
    Winning pool key expected dispatch s t := by
  open Hydra.WP Std.WP in
  unfold SharedRealization.Pool.terminalDispatch Winning
  refine ⟨fun ok => ?_, fun ⟨_, _, _, hdisp, authority, lookup⟩ => ?_⟩
  · apply Triple.of_ok ok; set_option experimental.vcgen true in vcgen <;> simp_all [beq_iff_eq, firstDispatch, firstRequest]
  · subst hdisp; rw [EIO.bind_of_ok _ authority]; dsimp only
    erw [EIO.bind_of_ok _ lookup]; dsimp only; rw [ite_eq_left (by simp)]; exact EIO.pure_eq _ _
/-- A displayed result needs the original evidence and the later matching
winning assignment. No other status can carry the displayed worker and path. -/
public theorem observe_iff {status : Observation} :
    observe pool key expected s = .ok (status, some result) t ↔
      status = .terminal .succeeded ∧ ∃ bytes u dispatch,
        pool.read key s = .ok (.terminal (.succeeded bytes)) u ∧
        Winning pool key expected dispatch u t ∧ Matches key dispatch bytes result := by
  open Hydra.WP Std.WP in
  unfold observe
  refine ⟨fun ok => ?_, fun ⟨hst, _, _, _, read, won, valid⟩ => ?_⟩
  · apply Triple.of_ok ok
    set_option experimental.vcgen true in vcgen <;> subst_vars <;>
      simp_all [winning_iff, receipt_iff, Evidenced.Observation.status, Evidenced.Decision.status]
    · rename_i _ h _; exact h.1.symm
    · rename_i _ h hw; exact ⟨_, hw, h.2⟩
  · subst hst; rw [EIO.bind_of_ok _ read]; dsimp only; rw [EIO.bind_of_ok _ (winning_iff.mpr won)]; dsimp only
    rw [receipt_iff.mpr valid]; exact EIO.pure_eq _ _
/-- The dispatch had a durable claim. Retiring it after a launch does
not erase that fact. An unused retirement cannot stand in for it. -/
public def Claimed (pool : Pool) (key : Key) (expected : PublicationDispatch.Description)
    (dispatch : Dispatch) (s t : World) : Prop :=
  ∃ assignment u permission, dispatch = ⟨0, 0, assignment, expected.encode⟩ ∧
    pool.store.lookupGrantReceipt key 0 ⟨0, none, expected.encode⟩ s =
      .ok (some (.recorded (.granted assignment))) u ∧
    pool.launches.read key dispatch u = .ok permission t ∧
    (permission = .claimed ∨ permission = .retiredClaimed)
/-- A replay can return true after the exact slot was already released.
The final Boolean distinguishes a fresh release from this repeated call. -/
public def Settled (pool : Pool) (key : Key) (dispatch : Dispatch)
    (decision : Evidenced.Decision ByteArray) (changed : Bool) (s t : World) : Prop :=
  ∃ u answer, pool.store.resolve key dispatch.claimant dispatch.assignment decision s =
      .ok answer u ∧
    (answer = .committed ∨ answer = .alreadyCommitted) ∧
    pool.store.release key dispatch.assignment u = .ok changed t
private theorem settled_iff {decision : Evidenced.Decision ByteArray} :
    pool.complete key dispatch decision s = .ok true t ↔
      ∃ changed, Settled pool key dispatch decision changed s t := by
  have h := SharedRealization.completed (⟨pool, key, dispatch⟩ : Lease) decision s t
  unfold Settled
  exact ⟨fun ok => let ⟨a, u, c, r, p, rel⟩ := h.mp ok; ⟨c, u, a, r, p, rel⟩,
    fun ⟨c, u, a, r, p, rel⟩ => h.mpr ⟨a, u, c, r, p, rel⟩⟩
private theorem recovery_iff {inspect : Dispatch → IO (Option (Evidenced.Decision ByteArray))} :
    pool.recoverCompleted key expected.encode inspect s = .ok true t ↔
      ∃ dispatch u v decision changed, Claimed pool key expected dispatch s u ∧
        inspect dispatch u = .ok (some decision) v ∧
        Settled pool key dispatch decision changed v t := by
  open Hydra.WP Std.WP in
  unfold SharedRealization.Pool.recoverCompleted
  refine ⟨fun ok => ?_, fun ⟨_, _, _, _, changed, ⟨_, _, _, rfl, lookup, seen, st⟩, insp, set⟩ => ?_⟩
  · apply Triple.of_ok ok
    set_option experimental.vcgen true in vcgen <;> simp_all only [settled_iff, firstDispatch]
    all_goals obtain ⟨c, hs⟩ := ‹∃ c, Settled _ _ _ _ c _ _›
    all_goals exact ⟨_, _, _, _, c, ⟨_, _, _, rfl, ‹_›, ‹_›, by simp⟩, ‹_›, hs⟩
  · erw [EIO.bind_of_ok _ lookup]; dsimp only; erw [EIO.bind_of_ok _ seen]
    rcases st with rfl | rfl <;>
      (dsimp only [firstDispatch]; rw [EIO.bind_of_ok _ insp]; dsimp only; exact settled_iff.mpr ⟨changed, set⟩)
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
  open Hydra.WP Std.WP in
  unfold recover; rw [recovery_iff]
  refine ⟨fun ⟨d, u, v, dec, c, claim, insp, set⟩ => ⟨d, u, ?_⟩, fun ⟨d, u, w, v, dec, c, claim, won, read, val, set⟩ => ?_⟩
  · apply Triple.of_ok insp
    set_option experimental.vcgen true in vcgen <;> subst_vars <;>
      simp_all only [winning_iff, receipt_iff, Option.isSome_iff_exists, beq_iff_eq, true_and]
    all_goals try cases ‹none = some dec›
    · split at ‹(if _ then some _ else none) = some dec› <;> try cases ‹none = some dec›
      cases ‹some _ = some dec›
      obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp ‹(Receipt.read key d _).isSome = true›
      exact ⟨_, _, .succeeded _, _, ‹_›, ‹_›, ⟨res, receipt_iff.mp hres⟩, set⟩
    · cases ‹some Evidenced.Decision.failed = some dec›; exact ⟨_, _, .failed, _, ‹_›, ‹_›, trivial, set⟩
  · refine ⟨d, u, v, dec, c, claim, ?_, set⟩
    rw [EIO.bind_of_ok _ (winning_iff.mpr won)]; dsimp only; rw [ite_eq_left (by simp), EIO.bind_of_ok _ read]
    cases dec with
    | succeeded _ => obtain ⟨_, h⟩ := val; simp [receipt_iff.mpr h, EIO.pure_eq]
    | failed => exact EIO.pure_eq _ _
    | cancelled => cases val
end Hydra.Web.Jobsets.SharedResult

namespace Hydra.Web.Jobsets.DecisionStatus
open Hydra.Completion Hydra.Jobset Hydra.WP
open Hydra.Controller.RealizationHandoff (SelectedIntent)
/-- Classify terminal observations without consulting a cache or inferring
a failure from absent work. -/
public theorem direct (history : Observation) (active : Bool) :
    (directStatus history active = .failed ↔ history = .terminal .failed) ∧
    (directStatus history active = .cancelled ↔ history = .terminal .cancelled) ∧
    (directStatus history active = .succeeded ↔ history = .terminal .succeeded) := by
  rcases history with _ | _ | (_ | _ | _) <;> cases active <;> simp [directStatus]
variable {service : RemoteService} {intent : SelectedIntent} {key : Key}
  {s u t : World} {observed : Option RunObservation}
/-- An ordinary completion read supplies the status even when the process
still remembers a successful worker call for this key. -/
public theorem ordinary {evidence history build}
    (localOnly : (Hydra.Web.Jobsets.Stores.worker (RemoteService.stores service)) = none)
    (unshared : (Hydra.Web.Jobsets.Stores.shared (RemoteService.stores service)) = none)
    (plain : (Hydra.Web.Jobsets.Stores.publication (RemoteService.stores service)) = none)
    (decoded : WorkEvidence.decode intent s = .ok evidence u)
    (read : (Hydra.Web.Jobsets.Stores.completion (RemoteService.stores service)).read key u = .ok history t)
    (shown : RemoteService.readUnreserved service observed intent key s = .ok build t) :
    (build.status = .failed ↔ history = .terminal .failed) ∧
    (build.status = .cancelled ↔ history = .terminal .cancelled) ∧
    (history ≠ .terminal .succeeded → build.outputPath = none ∧ build.worker = none) := by
  rw [Hydra.Web.Jobsets.RemoteService.readUnreserved_ordinary localOnly unshared plain decoded read observed] at shown
  cases shown
  exact ⟨(direct _ _).1, (direct _ _).2.1, fun h => by simp [directBuild, Realized.confirm, mt (direct history _).2.2.mp h]⟩
/-- For a failed or cancelled scheduled build there is no result probe
or publication read. The row keeps the exact selection and status. -/
public theorem scheduled {gateway started context winner outcome message evidence}
    (configured : RemoteService.scheduled service = some gateway)
    (progress : gateway.progress key s = .ok (.terminal winner outcome, message) u)
    (decoded : WorkEvidence.decode intent u = .ok evidence t) (negative : outcome ≠ .succeeded) :
    Hydra.Web.Jobsets.RemoteService.readBuild service observed started intent key context s =
      .ok { finish := fun _ => pure {
        selection := ⟨intent.origin.name, intent.origin.selection⟩
        status := if outcome = .cancelled then .cancelled else .failed
        derivationPath := evidence.derivationPath } } t := by
  simp only [Hydra.Web.Jobsets.RemoteService.readBuild, configured, scheduledBuild]
  rw [Hydra.WP.EIO.bind_of_ok _ progress, Hydra.WP.EIO.bind_of_ok _ decoded]
  cases outcome <;> [contradiction; skip; skip] <;> exact Hydra.WP.EIO.pure_eq _ _
/-- The same keyed authority read supplies the pending diagnostic. Neither
a missing entry nor an assignment probes a result or publication. -/
public theorem scheduledPending {gateway started context entry message evidence}
    (configured : RemoteService.scheduled service = some gateway)
    (progress : gateway.progress key s = .ok (entry, message) u)
    (decoded : WorkEvidence.decode intent u = .ok evidence t)
    (openDecision : entry.observe = .unknown ∨ entry.observe = .pending) :
    let diagnostic := match entry with
      | .unknown => "No scheduler entry was observed for this realization."
      | .pending none => "The scheduler reports a pending realization without an assignment."
      | .pending (some _) => "The scheduler reports an assignment. Execution is unconfirmed."
      | .terminal .. => ""
    Hydra.Web.Jobsets.RemoteService.readBuild service observed started intent key context s =
      .ok { finish := fun _ => pure (Build.scheduled ⟨intent.origin.name, intent.origin.selection⟩
        .pending evidence.derivationPath evidence.outputs (some (message.getD diagnostic))) } t := by
  simp only [Hydra.Web.Jobsets.RemoteService.readBuild, configured, scheduledBuild]
  rw [Hydra.WP.EIO.bind_of_ok _ progress, Hydra.WP.EIO.bind_of_ok _ decoded]
  rcases entry with _ | (_ | _) | _ <;> first | exact Hydra.WP.EIO.pure_eq _ _ | simp [Authorized.Entry.observe] at openDecision
/-- Only a complete accounted inventory with a successful evaluation
can report an aggregate cancellation. The other rows must all have a
successful or cancelled decision. -/
public theorem cancelled_iff (selections : Array Selection) (evaluation : EvaluationStatus)
    (builds : Array Build) (accounting : DurableEvaluator.Accounting) :
    (verdict selections evaluation builds accounting).1 = .cancelled ↔
      accounting = .accounted ∧ evaluation.status = .succeeded ∧
      (builds.toList.map Build.selection).Perm selections.toList ∧
      (∃ b ∈ builds, b.status = .cancelled) ∧
      ∀ b ∈ builds, b.status = .succeeded ∨ b.status = .cancelled := by
  have hasC : builds.any (·.status == .cancelled) = true ↔ ∃ b ∈ builds, b.status = .cancelled := by
    simp [Array.any_eq_true, Array.mem_iff_getElem]
  cases accounting with | pending => simp [verdict] | rejected => simp [verdict]; split <;> simp | accounted =>
    simp only [verdict, true_and]; split <;> rename_i h1
    · simp only [Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, beq_iff_eq] at h1
      exact iff_of_false (by simp) fun ⟨_, _, ⟨b, mem, hb⟩, _⟩ => by rw [h1.1.2 b mem] at hb; contradiction
    · split <;> rename_i h2 <;> simp only [Bool.and_eq_true, hasC, Array.all_eq_true_iff_forall_mem,
        beq_iff_eq, exactSelections_iff, Bool.or_eq_true] at h2
      · exact iff_of_true rfl ⟨h2.1.1.1, h2.2, h2.1.1.2, h2.1.2⟩
      · exact iff_of_false (by split_ifs <;> simp) fun ⟨ok, perm, any, all⟩ => h2 ⟨⟨⟨ok, any⟩, all⟩, perm⟩
end Hydra.Web.Jobsets.DecisionStatus

namespace Hydra.Web.Jobsets.UnreservedResolution
open Hydra.Controller Hydra.Completion Hydra.WP
open Hydra.Controller.RealizationHandoff (SelectedIntent)
/-- Build the admission key passed to the runtime observer for this attempt and selection. -/
@[expose] public def admission (run : DurableReceipt) (intent : SelectedIntent)
    (evidence : WorkEvidence) : Admission :=
  ⟨⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩,
    ⟨intent.origin.name, intent.origin.selection⟩, ⟨evidence.derivationPath, evidence.outputs⟩⟩

variable {service : RemoteService} {run : DurableReceipt} {intent : SelectedIntent}
  {key : Key} {runtime : Runtime} {evidence : WorkEvidence} {origin : String}
  {assignment : Authorized.Assignment} {s u v w x y z : World}
variable (direct : RemoteService.dispatcher service s = .ok (runtime, origin) u)
  (decoded : WorkEvidence.decode intent u = .ok evidence v)
  (plain : Hydra.Web.Jobsets.Stores.publication (RemoteService.stores service) = none)
  (reserved : (Hydra.Web.Jobsets.Stores.completion (RemoteService.stores service)).reserve key v = .ok () w)
include direct decoded plain reserved in
/-- With no first assignment, the replacement returns after the reservation
and assignment calls. It makes no worker or terminal decision call. -/
public theorem no_assignment
    (existing : (Hydra.Web.Jobsets.Stores.completion (RemoteService.stores service)).assign key none w = .ok none x) :
    Hydra.Web.Jobsets.RemoteService.buildUnreserved service run intent key s = .ok () x := by
  unfold Hydra.Web.Jobsets.RemoteService.buildUnreserved
  rw [Hydra.WP.EIO.bind_of_ok _ direct]; dsimp only; rw [Hydra.WP.EIO.bind_of_ok _ decoded]; simp only [plain]
  erw [EIO.bind_of_ok _ reserved, EIO.bind_of_ok _ existing]; exact EIO.pure_eq _ _
include direct decoded plain reserved in
/-- The branch acknowledgment only says that dispatch handling returned.
A retry rejected at first assignment can return true without dispatch. -/
public theorem retry_acknowledged
    (localOnly : Hydra.Web.Jobsets.Stores.worker (RemoteService.stores service) = none)
    (unreserved : Hydra.Web.Jobsets.Stores.reservedPublication (RemoteService.stores service) = none)
    (unshared : Hydra.Web.Jobsets.Stores.shared (RemoteService.stores service) = none)
    (existing : (Hydra.Web.Jobsets.Stores.completion (RemoteService.stores service)).assign key none w = .ok none x) :
    RemoteService.build service run intent key s = .ok true x := by
  unfold RemoteService.build
  simp only [localOnly, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, unreserved, unshared]
  rw [EIO.bind_of_ok _ (no_assignment direct decoded plain reserved existing)]; exact EIO.pure_eq _ _
variable (assigned : (Hydra.Web.Jobsets.Stores.completion (RemoteService.stores service)).assign key none w =
    .ok (some assignment) x)
  (active : Hydra.Web.Jobsets.RemoteService.noteBuild service run key (fun _ => Hydra.Web.Jobsets.BuildObservation.mk true none) x =
    ⟨(), y⟩)
private def note (service : RemoteService) (run : DurableReceipt) (key : Key) (message : String) : IO Unit :=
  liftM (Hydra.Web.Jobsets.RemoteService.noteBuild service run key fun b =>
    Hydra.Web.Jobsets.BuildObservation.mk (Hydra.Web.Jobsets.BuildObservation.active b) (some (.error message)))
private def clear (service : RemoteService) (run : DurableReceipt) (key : Key) : IO Unit :=
  liftM (Hydra.Web.Jobsets.RemoteService.noteBuild service run key fun b =>
    Hydra.Web.Jobsets.BuildObservation.mk false (Hydra.Web.Jobsets.BuildObservation.result b))
/-- Display an inconclusive diagnostic and clear the activity marker. -/
public def noteUnconfirmed (service : RemoteService) (run : DurableReceipt) (key : Key)
    (message : String) : IO Unit :=
  tryFinally (note service run key message) (clear service run key)
/-- Offer an explicit refusal for the acquired assignment. Acknowledgment
and the currentness of the assignment are the authority's responsibility. -/
public def recordRefusal (service : RemoteService) (run : DurableReceipt) (key : Key)
    (assignment : Authorized.Assignment) (message : String) : IO Unit :=
  tryFinally
    (do
      let result ← (Hydra.Web.Jobsets.Stores.completion (RemoteService.stores service)).resolve key assignment .failed
      if result == .committed || result == .alreadyCommitted then note service run key message)
    (clear service run key)
include direct decoded plain reserved assigned active in
private theorem buildUnreserved_observed {failure : JobsetDispatch.Failure}
    (seen : runtime.observeBundleFrom evidence.originStore (admission run intent evidence) none y =
      ⟨.error failure, z⟩) :
    match failure with
    | .unconfirmed message =>
      Hydra.Web.Jobsets.RemoteService.buildUnreserved service run intent key s =
        noteUnconfirmed service run key message z
    | .failed message =>
      Hydra.Web.Jobsets.RemoteService.buildUnreserved service run intent key s =
        recordRefusal service run key assignment message z := by
  unfold Hydra.Web.Jobsets.RemoteService.buildUnreserved
  rw [EIO.bind_of_ok _ direct]; dsimp only; rw [EIO.bind_of_ok _ decoded]; simp only [plain]
  rw [EIO.bind_of_ok _ reserved, EIO.bind_of_ok _ assigned]; dsimp only
  unfold Hydra.Web.Jobsets.RemoteService.observeBuild Hydra.Web.Jobsets.RemoteService.withBuildActivity
  rw [EIO.bind_of_ok _ (a := ()) (t := y) (by rw [EIO.lift_BaseIO_eq, active]), bind_assoc]
  erw [IOBridge.tryFinally_bind_ok _ _ (a := .error failure) (t := z) (by erw [EIO.lift_BaseIO_eq, seen]; rfl)]
  cases failure with
  | unconfirmed _ =>
    unfold noteUnconfirmed note; apply congrArg (tryFinally · (clear service run key) z)
    funext state; simp only [Except.map, Except.mapError]; exact EIO.bind_of_ok _ (EIO.pure_eq _ state)
  | failed _ =>
    unfold recordRefusal note; apply congrArg (tryFinally · (clear service run key) z)
    funext state; simp only [Except.map, Except.mapError, JobsetDispatch.Failure.message]; rw [bind_assoc]
    cases hres : (Hydra.Web.Jobsets.Stores.completion (RemoteService.stores service)).resolve key assignment .failed state with
    | error => rw [EIO.bind_of_error _ hres, EIO.bind_of_error _ hres]
    | ok _ => rw [EIO.bind_of_ok _ hres, EIO.bind_of_ok _ hres]; split <;> simp only [pure_bind]
include direct decoded plain reserved assigned active in
/-- An unconfirmed worker read contributes a diagnostic only, even after
acquiring the first assignment. The remaining branch makes no resolve call. -/
public theorem unconfirmed {message : String}
    (seen : runtime.observeBundleFrom evidence.originStore (admission run intent evidence) none y =
      ⟨.error (.unconfirmed message), z⟩) :
    Hydra.Web.Jobsets.RemoteService.buildUnreserved service run intent key s =
      noteUnconfirmed service run key message z :=
  buildUnreserved_observed direct decoded plain reserved assigned active seen
include direct decoded plain reserved assigned active in
/-- A typed refusal goes to the scalar authority as a failure proposal for
this key and assignment. Its diagnostic is visible only after acknowledgement. -/
public theorem refused {message : String}
    (seen : runtime.observeBundleFrom evidence.originStore (admission run intent evidence) none y =
      ⟨.error (.failed message), z⟩) :
    Hydra.Web.Jobsets.RemoteService.buildUnreserved service run intent key s =
      recordRefusal service run key assignment message z :=
  buildUnreserved_observed direct decoded plain reserved assigned active seen
/-- The scalar provider's retained pending assignment cannot be reopened as
an unassigned generation by reserve followed by first assignment. Combined
with the gateway branch proofs, uncertainty alone cannot resume this work. -/
public theorem retained_first_assignment (state : Authorized.State) (key : Key)
    (winner : Authorized.Assignment) (pending : state key = .pending (some winner)) :
    ((state.reserve key).assign key none) = (none, state) := by
  simp [Authorized.State.reserve, Authorized.State.assign, pending]
end Hydra.Web.Jobsets.UnreservedResolution

namespace Hydra.Web.Jobsets
open Hydra.Jobset
open DurableEvaluator (Accounting)
/-- Only order may differ between the successful displayed builds and the
registered selection. This does not require a currently retained output. -/
public theorem displayRun_succeeded_iff (receipt : DurableReceipt) (evaluation : EvaluationStatus)
    (builds : Array Build) (accounting : Accounting) (message : Option String) :
    (displayRun receipt evaluation builds accounting message).val.status = .succeeded ↔
      accounting = .accounted ∧ evaluation.status = .succeeded ∧
      (∀ b ∈ builds, b.status = .succeeded) ∧
      (builds.toList.map Build.selection).Perm receipt.binding.selections.toList := by
  change (verdict _ _ _ _).1 = .succeeded ↔ _
  cases accounting with | pending => simp [verdict] | rejected => simp [verdict]; split <;> simp | accounted =>
    simp only [verdict, true_and]
    split <;> rename_i h <;> simp only [Bool.and_eq_true, Array.all_eq_true_iff_forall_mem,
      beq_iff_eq, exactSelections_iff, and_assoc] at h
    · exact iff_of_true rfl h
    · rw [iff_false_intro h]; split_ifs <;> simp
end Hydra.Web.Jobsets

namespace Hydra.Web.Jobsets.Scoped
/-- A selected lane belongs to the roster and agrees with both keys. -/
public theorem resolve_matches {lanes : Array Lane} {project jobset : String} {lane : Lane}
    (resolved : resolve lanes project jobset = some lane) :
    lane ∈ lanes ∧ lane.project = project ∧ lane.jobset = jobset := by
  obtain ⟨keys, i, _, eq, _⟩ := Array.find?_eq_some_iff_getElem.mp resolved
  simp only [Lane.matches, Bool.and_eq_true, beq_iff_eq] at keys; exact ⟨eq ▸ Array.getElem_mem _, keys⟩
end Hydra.Web.Jobsets.Scoped
