module

public import HydraNixExecution.NixExecutionBoundary.NamedExecution
public import HydraNixExecutionLaws.NixExecutionBoundary.Positive
public import HydraNixExecutionLaws.NixExecutionBoundary.Service
public import HydraWorker.ExecutionAuthority.Completion
public import HydraFoundationProof.WP
import all HydraNixExecution.NixExecutionBoundary.NamedExecution
public import HydraWorkerLaws.ExecutionAuthority.Completion

/-! The guarded success checks the protected terminal record, performs an
independent live capture, and reads back exactly the proposed bytes. -/

namespace Hydra.Agent.NixExecutionBoundary.NamedDemand

open Lean Hydra.Completion Hydra.Store Hydra.Agent.ExecutionAuthority
open Hydra.Agent.Control (DispatchHandle)
open Hydra.WP Std.WP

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
  unfold Built at ok
  apply Triple.of_ok ok
  unfold build
  vcgen
  · exact fun _ _ _ _ => True
  · trivial
  · subst_vars
    exact ⟨_, _, _, _, _, ‹ObservedDerivation _ _›.json, ‹_›, ‹List String›.toArray, ‹_›, _, _,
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

private theorem bind_guard {ε α : Type} {p : Prop} [Decidable p]
    {k : Unit → OptionT (EIO ε) α} {v : α} {s t : World}
    (h : (guard p >>= k).run s = .ok (some v) t) :
    p ∧ (k ()).run s = .ok (some v) t := by
  obtain ⟨_, _, g, rest⟩ := OptionT.bind_some h
  obtain ⟨hp, rfl⟩ := OptionT.guard_some g
  exact ⟨hp, rest⟩

private theorem bind_opt {ε α β : Type} {o : Option α} {k : α → OptionT (EIO ε) β}
    {v : β} {s t : World} (h : (OptionT.mk (pure o) >>= k).run s = .ok (some v) t) :
    ∃ a, o = some a ∧ (k a).run s = .ok (some v) t := by
  obtain ⟨a, _, hp, rest⟩ := OptionT.bind_some h
  obtain ⟨rfl, rfl⟩ := OptionT.pure_some hp
  exact ⟨a, rfl, rest⟩

private theorem bind_lift {ε α β : Type} {x : EIO ε α} {k : α → OptionT (EIO ε) β}
    {v : β} {s t : World} (h : (OptionT.lift x >>= k).run s = .ok (some v) t) :
    ∃ a u, x s = .ok a u ∧ (k a).run u = .ok (some v) t := by
  obtain ⟨a, u, hx, rest⟩ := OptionT.bind_some h
  exact ⟨a, u, OptionT.lift_some hx, rest⟩

public theorem retained_joined (ok : session.retained h s = .ok (some terminal) t) :
    Joined session h terminal := by
  unfold Session.retained recover at ok
  obtain ⟨_, _, _, ok⟩ := bind_lift ok
  obtain ⟨text, _, read, ok⟩ := OptionT.bind_some ok
  obtain ⟨_, _, ok⟩ := bind_opt ok
  obtain ⟨checks, ok⟩ := bind_guard ok
  obtain ⟨h1, rfl⟩ := EIO.pure_ok ok
  cases h1
  obtain ⟨_, read⟩ := bind_guard read
  obtain ⟨claim, _, lookup, read⟩ := OptionT.bind_some read
  obtain ⟨same, read⟩ := bind_guard read
  obtain ⟨_, _, _, read⟩ := bind_lift read
  exact ⟨claim, _, _, _, _, lookup, same, by rw [checks.1]; exact recorded read,
    checks.2.1, by rw [← checks.2.1]; exact checks.2.2⟩

/-- The guard and terminal reader use the same supplied reservation ledger. -/
public theorem opened {target ledger journal}
    (ok : openSession target ledger journal s = .ok session t) :
    session.ledger = ledger ∧ session.worker.UsesExecution ledger.execution := by
  apply Triple.of_ok ok
  unfold openSession
  vcgen
  all_goals subst_vars
  · rfl
  · exact (Worker.managed_uses_execution ‹_›).withLaunchCheck _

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
  unfold Session.complete at ok
  obtain ⟨answer, _, proposed, ok⟩ := bind_lift ok
  split at ok
  case h_2 => cases (EIO.pure_ok ok).1
  obtain ⟨accepted, ok⟩ := bind_guard ok
  obtain ⟨winner, _, read, ok⟩ := OptionT.bind_some ok
  obtain ⟨same, ok⟩ := bind_guard ok
  obtain ⟨h1, rfl⟩ := EIO.pure_ok ok
  cases h1
  unfold Session.committed at read
  obtain ⟨_ | finalRecord, _, retained, read⟩ := EIO.bind_ok read
  · cases (EIO.pure_ok read).1
  obtain ⟨observation, _, historical, read⟩ := EIO.bind_ok read
  split at read
  case h_2 => cases (EIO.pure_ok read).1
  split at read
  case isFalse => cases (EIO.pure_ok read).1
  rename_i present
  obtain ⟨h2, rfl⟩ := EIO.pure_ok read
  cases h2
  rw [eq_of_beq present] at historical
  rw [eq_of_beq same] at proposed
  obtain ⟨_, reply, _, _, _, _, _, policy, guard⟩ := Worker.complete_proposed proposed
  unfold Session.classify at policy
  obtain ⟨text, _, policy⟩ := bind_opt policy
  obtain ⟨original, _, kept, policy⟩ := OptionT.bind_some policy
  obtain ⟨matched, policy⟩ := bind_guard policy
  obtain ⟨fresh, _, captured, policy⟩ := bind_lift policy
  obtain ⟨confirmed, _, policy⟩ := bind_opt policy
  obtain ⟨equality, rfl⟩ := EIO.pure_ok policy
  have references := Evidenced.Decision.succeeded.inj (Option.some.inj equality)
  have first := retained_joined kept
  have last := retained_joined retained
  have ⟨_, _, _, _, _, _, _, _, _, left⟩ := first
  have ⟨_, _, _, _, _, _, _, _, _, right⟩ := last
  have rowEquality : original.rows = terminal.rows := by
    rw [references, right] at left
    exact (Option.some.inj left).symm
  exact ⟨matched.2.trans references, last, original, fresh, _, _, _, _, _, _, first, rowEquality,
    references, captured, ⟨confirmed⟩, guard, accepted, historical⟩

end

end Hydra.Agent.NixExecutionBoundary.NamedDemand
