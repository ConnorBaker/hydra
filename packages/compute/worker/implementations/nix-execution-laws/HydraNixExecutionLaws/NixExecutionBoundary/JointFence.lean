module

public import HydraNixExecution.NixExecutionBoundary.NamedExecution
public import HydraNixExecutionLaws.NixExecutionBoundary.Positive
public import HydraNixExecutionLaws.NixExecutionBoundary.Service
public import HydraWorker.ExecutionAuthority.Completion
public import HydraWorker.ExecutionAuthority.CompletionHistory
public import HydraWorkerLaws.ExecutionAuthority.Observation
public import HydraWorkerLaws.RemoteExecution
public import HydraWorkerServer.Grpc.Joint
public import HydraFoundationProof.WP
import HydraWorkerServerLaws.Grpc
import all HydraNixExecution.NixExecutionBoundary.NamedDemand
import HydraFoundationProof.Distinct
import all HydraNixExecution.NixExecutionBoundary.NamedExecution
import all HydraAuthority.WorkerRecovery
import all HydraAuthorityLaws.ExecutionAdmission

/-! Guarded success for named demand and joint multi-listener fence laws. -/

namespace Hydra.Agent.NixExecutionBoundary.NamedDemand

open Lean Hydra.Completion Hydra.Store Hydra.Agent.ExecutionAuthority
open Hydra.Agent.Control (DispatchHandle)
open Hydra.WP Std.WP
open scoped Hydra.WP

open Hydra.Evaluator in
/-- The linear terminal check is equivalent to a permutation of all names
with one matching declaration for each reported path. Neither side requires
that different outputs have different paths. -/
public theorem matchesOutputs_iff (outputs : Array (String × Option String)) (actual : Array (String × String))
    (reported : Outputs.Table outputs := Outputs.prepare outputs actual.size) :
    matchesOutputs outputs actual reported = true ↔
      (actual.toList.map Prod.fst).Perm (outputs.toList.map Prod.fst) ∧
      ∀ row ∈ actual, Outputs.agrees outputs row.1 row.2 = true := by
  have same (name : String) : reported.named name = ⟨_, rfl⟩ :=
    Subtype.ext (reported.named name).property
  simp only [matchesOutputs, same, Bool.and_eq_true, beq_iff_eq, Array.allDistinctBy_eq_true_iff_nodup,
    Array.all_eq_true_iff_forall_mem]
  apply and_congr_left
  intro agree
  have count (name : String) (h : name ∈ actual.toList.map Prod.fst) :
      (outputs.toList.map Prod.fst).count name = 1 := by
    obtain ⟨row, mem, rfl⟩ := List.mem_map.mp h
    obtain ⟨_, unique, _⟩ := (Outputs.agrees_iff ..).mp (agree row (Array.mem_toList_iff.mp mem))
    simpa only [List.count_eq_length_filter, List.filter_map, Function.comp_def, List.length_map,
      Outputs.named, Array.toList_filter, List.length_singleton] using congrArg List.length unique
  constructor
  · rintro ⟨size, distinct⟩
    exact (distinct.subperm fun name h => List.count_pos_iff.mp (by rw [count name h]; decide)).perm_of_length_le
      (by simp [size])
  · intro perm
    refine ⟨by simpa using perm.length_eq, List.nodup_iff_count_le_one.mpr fun name => ?_⟩
    by_cases h : name ∈ actual.toList.map Prod.fst
    · rw [perm.count_eq, count name h]
    · simp [List.count_eq_zero_of_not_mem h]

section
set_option experimental.vcgen true

variable {session : Session} {h : DispatchHandle} {s t : World} {terminal : Terminal}

/-- A returned call of the local executor's joint build routine. -/
public def Built (target : Local) (owner : Subject) (id : Recovery.ExecutionIdentity)
    (work : Work) (text : String) (s t : World) : Prop :=
  build target owner id work s = .ok text t

/-- A protected read depends on the original managed claim and the full
admission bytes. The numeric occurrence alone would admit aliases. -/
public def Joined (session : Session) (h : DispatchHandle) (terminal : Terminal) : Prop :=
  ∃ claim a b c d, session.journal.read h a = .ok (some claim) b ∧
    claim.identity = session.directory.identity h ∧
    Recorded session.directory h (toJson terminal).compress c d ∧
    terminal.owner = ⟨h, session.origin, session.directory.name⟩ ∧
    readReference ⟨h, session.origin, session.directory.name⟩ terminal.reference = some terminal.rows
private theorem retained_joined (ok : session.retained h s = .ok (some terminal) t) :
    Joined session h terminal := by
  unfold Session.retained recover at ok; simp only [OptionT.mk, OptionT.run] at ok
  apply Triple.of_OptionT_some ok; vcgen; repeat cases ‹Unit›
  simp only [OptionT.guard_some_iff, OptionT.lift_some_iff] at *
  obtain ⟨_, _⟩ := OptionT.pure_some (by assumption : (OptionT.mk (pure ((Json.parse _).bind fromJson?).toOption) : OptionT IO _).run _ = _)
  obtain ⟨_, _⟩ := (by assumption : True ∧ _); obtain ⟨same, _⟩ := (by assumption : _ = session.directory.identity _ ∧ _)
  obtain ⟨⟨_, howner, hread⟩, _⟩ := (by assumption : ((toJson _).compress = _ ∧ Terminal.owner _ = _ ∧ readReference _ _ = _) ∧ _)
  subst_vars; exact ⟨_, _, _, _, _, (by assumption : OptionT.run (session.journal.read _) _ = _), same,
    recorded (by assumption : OptionT.run (session.directory.recoverResult _) _ = _), howner, howner ▸ hread⟩
private theorem committed_ok (ok : session.committed h s = .ok (some terminal) t) :
    ∃ a, session.retained h s = .ok (some terminal) a ∧
      session.ledger.read h.key a = .ok (.terminal (.succeeded terminal.reference)) t := by
  apply Triple.of_ok ok; unfold Session.committed; vcgen <;> simp_all
private theorem classify_ok {expected reply} {decision : Evidenced.Decision ByteArray}
    (ok : session.classify h expected reply s = .ok (some decision) t) :
    ∃ original fresh u, Joined session h original ∧
      expected = original.reference ∧ decision = .succeeded original.reference ∧
      PublicationEvidence.capture session.target.config.nix session.target.client
        (scope (session.directory.identity h) "completion") original.roots none u = .ok fresh t ∧
      Nonempty (Confirmed ⟨h, session.origin, session.directory.name⟩ original session.target.client fresh) := by
  unfold Session.classify at ok; apply Triple.of_OptionT_some ok; vcgen
  obtain ⟨_, rfl⟩ := OptionT.pure_some (by assumption : (OptionT.mk (pure reply.toOption) : OptionT IO _).run _ = _)
  obtain ⟨checks, rfl⟩ := OptionT.guard_some (by assumption : (guard (_ ∧ _) : OptionT IO Unit).run _ = _)
  have fresh := OptionT.lift_some (by assumption : (OptionT.lift (PublicationEvidence.capture _ _ _ _)).run _ = _)
  obtain ⟨_, rfl⟩ := OptionT.pure_some (by assumption : (OptionT.mk (pure (confirm _ _ _ _)) : OptionT IO _).run _ = _)
  subst_vars; exact ⟨_, _, _, retained_joined (by assumption : (OptionT.mk (session.retained _)).run _ = _), checks.2, rfl, fresh, ⟨‹_›⟩⟩
/-- Both the guarded decision and the independent read are explicitly
required. A successful proposal with a conflicting decision is insufficient. -/
public theorem completed {expected} (ok : session.complete h expected s = .ok (some terminal) t) :
    expected = terminal.reference ∧ Joined session h terminal ∧
    ∃ original fresh a b c result d e, Joined session h original ∧
      original.rows = terminal.rows ∧ original.reference = terminal.reference ∧
      PublicationEvidence.capture session.target.config.nix session.target.client
        (scope (session.directory.identity h) "completion") original.roots none a = .ok fresh b ∧
      Nonempty (Confirmed ⟨h, session.origin, session.directory.name⟩ original session.target.client fresh) ∧
      session.worker.Guard h (.succeeded terminal.reference) result b c ∧
      (result = .committed ∨ result = .alreadyCommitted) ∧
      session.ledger.read h.key d = .ok (.terminal (.succeeded terminal.reference)) e := by
  unfold Session.complete at ok; apply Triple.of_OptionT_some ok; vcgen
  all_goals
    repeat cases ‹Unit›
    simp only [OptionT.guard_some_iff, OptionT.lift_some_iff] at *
    obtain ⟨accepted, rfl⟩ := (by assumption : (_ = Authorized.ResolveResult.committed ∨ _ = Authorized.ResolveResult.alreadyCommitted) ∧ _)
    obtain ⟨same, rfl⟩ := (by assumption : (_ == terminal.reference) = true ∧ _); subst_vars
    have proposed : session.worker.complete h (session.classify h expected) s = .ok _ _ := ‹_›
    rw [eq_of_beq same] at proposed
    obtain ⟨_, reply, _, _, _, _, _, policy, guard⟩ := Worker.complete_proposed proposed
    obtain ⟨original, fresh, _, first, agrees, eqDec, captured, ⟨confirmed⟩⟩ := classify_ok policy
    obtain ⟨_, retained, historical⟩ := committed_ok (by assumption : (OptionT.mk (session.committed _)).run _ = _)
    have href := Evidenced.Decision.succeeded.inj eqDec; have last := retained_joined retained
    have ⟨_, _, _, _, _, _, _, _, _, left⟩ := first; have ⟨_, _, _, _, _, _, _, _, _, right⟩ := last
  · exact agrees.trans href.symm
  · exact last
  · exact ⟨original, fresh, _, _, _, _, _, _, first, Option.some.inj ((href ▸ left).symm.trans right),
      href.symm, captured, ⟨confirmed⟩, guard, accepted, historical⟩
end
end Hydra.Agent.NixExecutionBoundary.NamedDemand

namespace Hydra.Agent.Grpc.Joint

open Hydra.Completion Hydra.WorkerRecovery Hydra.WorkerRecovery.RoutedQuiescence
open Hydra.Agent.ExecutionAuthority.CompletionHistory
open GrantRecovery.State (Step retained)
open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.NixExecutionBoundary.NamedDemand (Joined completed)

/-- Effect cuts of the two aliases. The inventory is for one exact dispatch.
A physical interpretation must include old processes and outstanding tasks.
Separate claim insertion from a later task start even if neither operation
delivers its reply. Other requests may proceed on this ledger. -/
public structure Aliases (Run : Type) (h : DispatchHandle) where
  /-- Original evidence ledger at each cut. -/
  ledger : Nat → Ledger
  /-- Between cuts the ledger takes a finite batch of steps or stutters. -/
  steps : ∀ i, Relation.ReflTransGen Step (ledger i) (ledger (i+1))
  /-- The writer inspected inside each alias's claim transaction. -/
  writer : Fin 2 → Nat → Ledger
  /-- A successful fresh insertion, including a commit with a lost reply. -/
  inserted : Fin 2 → Nat → Run → Prop
  /-- The evidenced SQLite claim requires this pending winner at insertion. -/
  pending : ∀ a i x, inserted a i x → (writer a i).pendingDispatch h.key = some h.dispatch
  /-- Live occurrences and still exercisable permissions for this dispatch. -/
  actual : Nat → Inventory Run
  /-- No independent launch right is minted by a task post or an acknowledgement. -/
  issued : ∀ i x, x ∈ (actual (i+1)).permissions → x ∉ (actual i).permissions → ∃ a, inserted a i x
  /-- A first physical start exercises a previously counted permission. -/
  starts : ∀ i x, x ∈ (actual (i+1)).live → x ∉ (actual i).live → x ∈ (actual i).permissions

namespace Aliases

variable {Run : Type} {h : DispatchHandle} (p : Aliases Run h) {cut : Nat} {bytes : ByteArray}

/-- Only the transaction cut matters. A copied writer can present the same
activation identifiers while still offering the original pending dispatch. -/
public def Shared : Prop := ∀ a i x, p.inserted a i x → p.writer a i = p.ledger i
/-- Exact evidence survives reserves, grants, competing resolutions and replay.
A fresh insertion by either listener would require a pending generation. -/
private theorem closed (same : p.Shared)
    (seen : (p.ledger cut).read h.key = .terminal (.succeeded bytes)) (i : Nat) (later : cut ≤ i) :
    (p.ledger i).read h.key = .terminal (.succeeded bytes) ∧ ∀ a x, ¬p.inserted a i x := by
  have path : Relation.ReflTransGen Step (p.ledger cut) (p.ledger i) := by
    induction i, later using Nat.le_induction with
    | base => exact .refl | succ k _ prior => exact prior.trans (p.steps k)
  have fixed := retained path seen
  refine ⟨fixed, fun a x inserted => ?_⟩
  have dispatch := same a i x inserted ▸ p.pending a i x inserted
  have pending := (p.ledger i).pending_dispatch_authority h.key dispatch
  change ((p.ledger i).authority h.key).observe = _ at fixed
  rw [pending] at fixed; cases fixed
/-- A delayed acknowledgement can still precede a start. That action uses
an earlier permission and contributes no new independent occurrence. -/
public theorem fenced (same : p.Shared) (seen : (p.ledger cut).read h.key = .terminal (.succeeded bytes)) :
    NoNewOutstanding p.actual Set.univ cut := by
  rintro i later x ⟨_, live | right⟩
  · by_cases old : x ∈ (p.actual i).live <;> [exact .inl old; exact .inr (p.starts i x live old)]
  · by_cases old : x ∈ (p.actual i).permissions
    · exact .inr old
    obtain ⟨a, fresh⟩ := p.issued i x right old
    exact ((p.closed same seen i later).2 a x fresh).elim
end Aliases
namespace Aliases
private def first : DispatchHandle := ⟨⟨1, 0⟩, 0, 0, 0, "static"⟩
end Aliases
end Hydra.Agent.Grpc.Joint
