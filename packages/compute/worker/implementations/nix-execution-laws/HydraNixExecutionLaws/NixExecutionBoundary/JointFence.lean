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
import all HydraNixExecution.NixExecutionBoundary.NamedExecution
import all HydraAuthority.WorkerRecovery
import all HydraAuthorityLaws.Execution.RoutedQuiescence

/-! Guarded success for named demand and joint multi-listener fence laws. -/

namespace Hydra.Agent.NixExecutionBoundary.NamedDemand

open Lean Hydra.Completion Hydra.Store Hydra.Agent.ExecutionAuthority
open Hydra.Agent.Control (DispatchHandle)
open Hydra.WP Std.WP
open scoped Hydra.WP

section
set_option experimental.vcgen true

variable {session : Session} {h : DispatchHandle} {s t : World} {terminal : Terminal}

/-- A returned call of the local executor's joint build routine. -/
public def Built (target : Local) (owner : Subject) (id : Recovery.ExecutionIdentity)
    (work : Work) (text : String) (s t : World) : Prop :=
  build target owner id work s = .ok text t

/-- One successful child report and one origin capture supply all terminal
rows. Relating the manager reply to the actual child requires the same
deployment link as the scalar command. -/
public theorem built {target owner id work text} (ok : Built target owner id work text s t) :
    ∃ mode link command a b doc chain paths fresh c d,
      ManagerReply target.config (buildUnitName id) work.installable mode (some link) command a b ∧
      command.exitCode = 0 ∧ work.interpret target.client doc command.report = .ok chain ∧
      PublicationEvidence.capturePaths target.config.nix target.client (scope id "joined") paths c = .ok fresh d ∧
      ∃ selected : PublicationRefinement.Selected work.request chain fresh,
        let terminal : Terminal := ⟨owner, doc, command.report, rows work selected.result⟩
        terminal.roots = fresh.roots ∧ text = (toJson terminal).compress := by
  apply Triple.of_ok ok; unfold build; vcgen
  · exact fun _ _ _ _ => True
  · trivial
  · subst_vars; exact ⟨_, _, _, _, _, ‹ObservedDerivation _ _›.json, ‹_›, ‹List String›.toArray, ‹_›, _, _,
      manager_reply ‹_›, eq_of_beq ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, rfl⟩
  · trivial
/-- A protected read depends on the original managed claim and the full
admission bytes. The numeric occurrence alone would admit aliases. -/
public def Joined (session : Session) (h : DispatchHandle) (terminal : Terminal) : Prop :=
  ∃ claim a b c d, session.journal.read h.key h.dispatch a = .ok (some claim) b ∧
    claim.identity = session.directory.identity (binding h) ∧
    Recorded session.directory (binding h) (toJson terminal).compress c d ∧
    terminal.owner = subject session.origin session.directory.name h ∧
    readReference (subject session.origin session.directory.name h) terminal.reference = some terminal.rows
public theorem retained_joined (ok : session.retained h s = .ok (some terminal) t) :
    Joined session h terminal := by
  unfold Session.retained recover at ok; simp only [OptionT.mk, OptionT.run] at ok
  apply Triple.of_OptionT_some ok; vcgen; repeat cases ‹Unit›
  simp only [OptionT.guard_some_iff, OptionT.lift_some_iff] at *
  obtain ⟨_, _⟩ := OptionT.pure_some (by assumption : (OptionT.mk (pure ((Json.parse _).bind fromJson?).toOption) : OptionT IO _).run _ = _)
  obtain ⟨_, _⟩ := (by assumption : True ∧ _); obtain ⟨same, _⟩ := (by assumption : _ = session.directory.identity _ ∧ _)
  obtain ⟨⟨_, howner, hread⟩, _⟩ := (by assumption : ((toJson _).compress = _ ∧ Terminal.owner _ = _ ∧ readReference _ _ = _) ∧ _)
  subst_vars; exact ⟨_, _, _, _, _, (by assumption : OptionT.run (session.journal.read _ _) _ = _), same,
    recorded (by assumption : OptionT.run (session.directory.recoverResult _) _ = _), howner, howner ▸ hread⟩
/-- The guard and terminal reader use the same supplied reservation ledger. -/
public theorem opened {target ledger journal} (ok : openSession target ledger journal s = .ok session t) :
    session.ledger = ledger ∧ session.worker.UsesExecution ledger.execution := by
  apply Triple.of_ok ok; unfold openSession; vcgen <;> subst_vars
  · rfl
  · exact (Worker.managed_uses_execution ‹_›).withLaunchCheck _
private theorem committed_ok (ok : session.committed h s = .ok (some terminal) t) :
    ∃ a, session.retained h s = .ok (some terminal) a ∧
      session.ledger.read h.key a = .ok (.terminal (.succeeded terminal.reference)) t := by
  apply Triple.of_ok ok; unfold Session.committed; vcgen <;> simp_all
private theorem classify_ok {expected reply} {decision : Evidenced.Decision ByteArray}
    (ok : session.classify h expected reply s = .ok (some decision) t) :
    ∃ original fresh u, Joined session h original ∧
      expected = original.reference ∧ decision = .succeeded original.reference ∧
      PublicationEvidence.capture session.target.config.nix session.target.client
        (scope (session.directory.identity (binding h)) "completion") original.roots none u = .ok fresh t ∧
      Nonempty (Confirmed (subject session.origin session.directory.name h) original session.target.client fresh) := by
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
        (scope (session.directory.identity (binding h)) "completion") original.roots none a = .ok fresh b ∧
      Nonempty (Confirmed (subject session.origin session.directory.name h) original session.target.client fresh) ∧
      session.worker.Guard h (.succeeded terminal.reference) result b c ∧
      (result = .committed ∨ result = .alreadyCommitted) ∧
      session.ledger.read h.key d = .ok (.terminal (.succeeded terminal.reference)) e := by
  unfold Session.complete at ok; apply Triple.of_OptionT_some ok; vcgen
  all_goals try exact (OptionT.fail_EIO_some_absurd ‹_›).elim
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
  pending : ∀ a i x, inserted a i x → (writer a i).authority.pendingDispatch h.key = some h.dispatch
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
public theorem closed (same : p.Shared)
    (seen : (p.ledger cut).read h.key = .terminal (.succeeded bytes)) (i : Nat) (later : cut ≤ i) :
    (p.ledger i).read h.key = .terminal (.succeeded bytes) ∧ ∀ a x, ¬p.inserted a i x := by
  have path : Relation.ReflTransGen Step (p.ledger cut) (p.ledger i) := by
    induction i, later using Nat.le_induction with
    | base => exact .refl | succ k _ prior => exact prior.trans (p.steps k)
  have fixed := retained path seen
  refine ⟨fixed, fun a x inserted => ?_⟩
  have dispatch := same a i x inserted ▸ p.pending a i x inserted
  have pending := (p.ledger i).authority.pending_dispatch_authority h.key dispatch
  have status := (p.ledger i).read_status h.key; rw [fixed] at status
  change Completion.Observation.terminal .succeeded = ((p.ledger i).authority.authority h.key).observe at status
  rw [pending] at status; cases status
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
/-- Inspect both scopes independently after the terminal read. They can
overlap and the observation times can differ. Cover every potentially
outstanding occurrence, including delegates and old permission holders. -/
public def Drained (cut effect : Nat) (scope : Fin 2 → Set Run) (atCut : Fin 2 → Nat) : Prop :=
    (∀ x, ∃ a, x ∈ scope a) ∧
    ∀ a, cut ≤ atCut a ∧ atCut a ≤ effect ∧ scope a ∩ (p.actual (atCut a)).outstanding = ∅
/-- The terminal fence makes each scope's empty observation stable. -/
public theorem quiet {effect : Nat} {scope : Fin 2 → Set Run} {times : Fin 2 → Nat}
    (fence : NoNewOutstanding p.actual Set.univ cut) (drained : p.Drained cut effect scope times) :
    (p.actual effect).outstanding = ∅ := by
  obtain ⟨covers, samples⟩ := drained
  exact quiet_of_closed_routes p.actual scope times effect (fun a => (samples a).2.1)
    (fun a i later _ m => fence i ((samples a).1.trans later) ⟨trivial, m.2⟩)
    (fun a => (samples a).2.2) (fun x _ => Set.mem_iUnion.mpr (covers x))
end Aliases
/-- A real accepted commit supplies the exact read to place in the history.
The observations for settlement must independently establish the drain. -/
public theorem Installed.accepted_fence {w : Installed} {route h expected actual s t}
    (ok : w.perform ⟨route, h, .commit expected⟩ s = .ok (.accepted actual) t)
    {Run : Type} (p : Aliases Run h) (same : p.Shared) :
    route = w.route ∧ expected = actual ∧
    ∃ terminal a b, Joined w.session h terminal ∧ terminal.reference = actual ∧
      w.session.ledger.read h.key a = .ok (.terminal (.succeeded actual)) b ∧
      ∀ cut, (∀ reply, w.session.ledger.read h.key a = .ok reply b → (p.ledger cut).read h.key = reply) →
        NoNewOutstanding p.actual Set.univ cut ∧
        ∀ effect scope times, p.Drained cut effect scope times → (p.actual effect).outstanding = ∅ := by
  obtain ⟨routeEq, _, _, _, _, _, _, terminal, _, _, _, _, done, rfl⟩ := Installed.accepted ok
  obtain ⟨agrees, joined, _, _, _, _, _, _, a, b, _, _, _, _, _, _, _, read⟩ := completed done
  exact ⟨routeEq, agrees, terminal, a, b, joined, rfl, read, fun _ atRead =>
    let fence := p.fenced same (atRead _ read); ⟨fence, fun _ _ _ => p.quiet fence⟩⟩
namespace Aliases
private def first : DispatchHandle := ⟨⟨1, 0⟩, 0, 0, 0, "static"⟩
private def other : Key := ⟨2, 0⟩
private def pendingLedger : Ledger :=
  let issue := fun (s : Ledger) k => ((s.reserve k).grant k 0 ⟨0, none, "static"⟩).2
  issue (issue .empty first.key) other
private def successful : Ledger := (pendingLedger.resolve first.key 0 0 (.succeeded .empty)).2
private def earlier : Aliases Bool first where
  ledger i := if i < 2 then pendingLedger else successful
  steps i := by match i with
    | 0 => exact .refl
    | 1 => exact .single (.resolve pendingLedger first.key 0 0 (.succeeded .empty))
    | _ + 2 => simp [show ∀ n : Nat, ¬n + 2 < 2 by omega]; exact .refl
  writer _ i := if i < 2 then pendingLedger else successful
  inserted a i x := a = 0 ∧ i = 0 ∧ x = true
  pending := by rintro _ _ _ ⟨rfl, rfl, rfl⟩; rfl
  actual i := ⟨{x | x = true ∧ i = 3}, {x | x = true ∧ (i = 1 ∨ i = 2)}⟩
  issued := by rintro i x ⟨rfl, _⟩ prior; have : ¬(i = 1 ∨ i = 2) := fun eq => prior ⟨rfl, eq⟩; exact ⟨0, rfl, by omega, rfl⟩
  starts := by rintro i x ⟨h1, h2⟩ _; exact ⟨h1, Or.inr (by omega)⟩
/-- A claim is inserted before a synthetic terminal decision. The reply
may arrive late and the old permission can become live. A different key
still has its own pending dispatch. Only the later drain is empty. -/
public theorem delayed_permission :
    ∃ (h : DispatchHandle) (p : Aliases Bool h) (k : Key), p.Shared ∧ p.inserted 0 0 true ∧
      (p.ledger 2).read h.key = .terminal (.succeeded .empty) ∧ k ≠ h.key ∧
      (p.ledger 2).authority.pendingDispatch k = some h.dispatch ∧
      NoNewOutstanding p.actual Set.univ 2 ∧ true ∈ (p.actual 2).permissions ∧
      true ∈ (p.actual 3).live ∧ (p.actual 4).outstanding = ∅ := by
  have same : earlier.Shared := fun _ _ _ _ => rfl
  refine ⟨first, earlier, other, same, ⟨rfl, rfl, rfl⟩, rfl, by decide, rfl,
    earlier.fenced same (bytes := .empty) rfl, ⟨rfl, Or.inr rfl⟩, ⟨rfl, rfl⟩, by simp [earlier, Inventory.outstanding]⟩
/-- Two addresses can both observe the same quiet portion of the execution
boundary. Without coverage the omitted permission can still become active. -/
public theorem missed_scope :
    ∃ (h : DispatchHandle) (p : Aliases Bool h) (scope : Fin 2 → Set Bool),
      p.Shared ∧ (p.ledger 2).read h.key = .terminal (.succeeded .empty) ∧
      NoNewOutstanding p.actual Set.univ 2 ∧ (∀ a, scope a ∩ (p.actual (2 + a.val)).outstanding = ∅) ∧
      true ∈ (p.actual 3).live := by
  have same : earlier.Shared := fun _ _ _ _ => rfl
  refine ⟨first, earlier, fun _ => {false}, same, rfl, earlier.fenced same (bytes := .empty) rfl, fun a => ?_, rfl, rfl⟩
  ext x; cases x <;> simp [earlier, Inventory.outstanding]
private def copied : Aliases Unit first where
  ledger _ := successful
  steps _ := .refl
  writer a _ := if a = 0 then successful else pendingLedger
  inserted a i _ := a = 1 ∧ i = 0
  pending := by rintro _ _ _ ⟨rfl, rfl⟩; rfl
  actual i := ⟨∅, {_run | 0 < i}⟩
  issued := by intro i x _ prior; change ¬0 < i at prior; exact ⟨1, rfl, by omega⟩
  starts := by intro _ _ h; cases h
/-- A second listener on a writable pre-commit copy can issue the same
dispatch after the original ledger sees success and an empty inventory. -/
public theorem copied_writer :
    ∃ (h : DispatchHandle) (p : Aliases Unit h),
      (p.ledger 0).read h.key = .terminal (.succeeded .empty) ∧ (p.actual 0).outstanding = ∅ ∧
      p.inserted 1 0 () ∧ ¬p.Shared ∧ ¬NoNewOutstanding p.actual Set.univ 0 := by
  have fail : ¬NoNewOutstanding copied.actual Set.univ 0 := fun fence => by
    rcases fence 0 le_rfl (show () ∈ Set.univ ∩ (copied.actual 1).outstanding from ⟨trivial, .inr (Nat.zero_lt_succ 0)⟩) with h | h <;> cases h
  exact ⟨first, copied, rfl, by simp [copied, Inventory.outstanding], ⟨rfl, rfl⟩,
    fun same => fail (copied.fenced same (bytes := .empty) rfl), fail⟩
end Aliases
end Hydra.Agent.Grpc.Joint
