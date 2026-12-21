module

public import HydraNixExecution.NixExecutionBoundary.NamedExecution
public import HydraNixExecutionLaws.NixExecutionBoundary.Positive
public import HydraNixExecutionLaws.NixExecutionBoundary.Service
public import HydraWorker.ExecutionAuthority.Completion
public import HydraFoundationProof.WP
import all HydraNixExecution.NixExecutionBoundary.NamedExecution
public import HydraWorkerLaws.ExecutionAuthority.Observation

/-! The guarded success checks the protected terminal record, performs an
independent live capture, and reads back exactly the proposed bytes. -/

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
      PublicationEvidence.capturePaths target.config.nix target.client (scope id "joined") paths c =
        .ok fresh d ∧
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
public theorem opened {target ledger journal}
    (ok : openSession target ledger journal s = .ok session t) :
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
