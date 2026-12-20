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
  unfold Built build at ok
  cases names : work.names <;> rw [names] at ok
  case nil => exact False.elim (by apply Triple.of_ok ok; vcgen)
  dsimp only at ok
  obtain ⟨_, _, _, ok⟩ := EIO.bind_ok ok
  obtain ⟨doc, _, _, ok⟩ := EIO.bind_ok ok
  obtain ⟨mode, _, _, ok⟩ := EIO.bind_ok ok
  obtain ⟨link, _, _, ok⟩ := EIO.bind_ok ok
  obtain ⟨command, _, joined, ok⟩ := EIO.bind_ok ok
  split at ok
  case isFalse => exact False.elim (by apply Triple.of_ok ok; vcgen)
  rename_i zero
  obtain ⟨chain, _, accepted, ok⟩ := EIO.bind_ok ok
  obtain ⟨paths, _, _, ok⟩ := EIO.bind_ok ok
  obtain ⟨fresh, _, captured, ok⟩ := EIO.bind_ok ok
  cases selection : PublicationRefinement.select work.request chain fresh <;> rw [selection] at ok
  case none => exact False.elim (by apply Triple.of_ok ok; vcgen)
  rename_i selected
  dsimp only at ok
  split at ok
  case isFalse => exact False.elim (by apply Triple.of_ok ok; vcgen)
  rename_i roots
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok ok
  refine ⟨mode, link, command, _, _, doc.json, chain, paths.toArray, fresh, _, _, manager_reply joined,
    eq_of_beq zero, ?_, captured, selected, roots, rfl⟩
  cases interpreted : work.interpret target.client doc.json command.report <;>
    rw [interpreted] at accepted
  · obtain ⟨bad, _⟩ := IO.ofExcept_ok accepted
    cases bad
  · obtain ⟨ok, _⟩ := IO.ofExcept_ok accepted
    cases ok
    rfl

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
  unfold Session.retained at ok
  obtain ⟨_, _, _, ok⟩ := OptionT.bind_some ok
  obtain ⟨text, _, read, ok⟩ := OptionT.bind_some ok
  obtain ⟨decodedVal, _, hDec, ok⟩ := OptionT.bind_some ok
  obtain ⟨decoded, rfl⟩ := OptionT.pure_some hDec
  obtain ⟨_, _, g1, ok⟩ := OptionT.bind_some ok
  obtain ⟨checks, rfl⟩ := OptionT.guard_some g1
  obtain ⟨h1, rfl⟩ := EIO.pure_ok ok
  cases h1
  unfold recover at read
  obtain ⟨_, _, g2, read⟩ := OptionT.bind_some read
  obtain ⟨_, rfl⟩ := OptionT.guard_some g2
  obtain ⟨claim, _, lookup, read⟩ := OptionT.bind_some read
  obtain ⟨_, _, g3, read⟩ := OptionT.bind_some read
  obtain ⟨same, rfl⟩ := OptionT.guard_some g3
  obtain ⟨_, _, _, read⟩ := OptionT.bind_some read
  exact ⟨claim, _, _, _, _, lookup, same, by rw [checks.1]; exact recorded read,
    checks.2.1, by rw [← checks.2.1]; exact checks.2.2⟩

/-- The guard and terminal reader use the same supplied reservation ledger. -/
public theorem opened {target ledger journal}
    (ok : openSession target ledger journal s = .ok session t) :
    session.ledger = ledger ∧ session.worker.UsesExecution ledger.execution := by
  unfold openSession at ok
  split at ok
  case isFalse => exact False.elim (by apply Triple.of_ok ok; vcgen)
  split at ok
  case h_2 => exact False.elim (by apply Triple.of_ok ok; vcgen)
  split at ok
  case h_2 => exact False.elim (by apply Triple.of_ok ok; vcgen)
  obtain ⟨_, _, _, ok⟩ := EIO.bind_ok ok
  obtain ⟨_, _, opened, ok⟩ := EIO.bind_ok ok
  obtain ⟨h1, rfl⟩ := EIO.pure_ok ok
  cases h1
  exact ⟨rfl, (Worker.managed_uses_execution opened).withLaunchCheck _⟩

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
  obtain ⟨answer, _, hProp, ok⟩ := OptionT.bind_some ok
  have proposed := OptionT.lift_some hProp
  split at ok
  case h_2 => exact False.elim (by cases (EIO.pure_ok ok).1)
  obtain ⟨_, _, g1, ok⟩ := OptionT.bind_some ok
  obtain ⟨accepted, rfl⟩ := OptionT.guard_some g1
  obtain ⟨winner, _, read, ok⟩ := OptionT.bind_some ok
  obtain ⟨_, _, g2, ok⟩ := OptionT.bind_some ok
  obtain ⟨same, rfl⟩ := OptionT.guard_some g2
  obtain ⟨h1, rfl⟩ := EIO.pure_ok ok
  cases h1
  unfold Session.committed at read
  obtain ⟨_ | finalRecord, _, retained, read⟩ := EIO.bind_ok read
  · exact False.elim (by have h := (EIO.pure_ok read).1; cases h)
  dsimp only at read
  obtain ⟨observation, _, historical, read⟩ := EIO.bind_ok read
  split at read
  case h_2 => exact False.elim (by have h := (EIO.pure_ok read).1; cases h)
  split at read
  case isFalse => exact False.elim (by have h := (EIO.pure_ok read).1; cases h)
  rename_i present
  obtain ⟨h2, rfl⟩ := EIO.pure_ok read
  cases h2
  rw [eq_of_beq present] at historical
  rw [eq_of_beq same] at proposed
  obtain ⟨_, reply, _, _, _, _, _, policy, guard⟩ := Worker.complete_proposed proposed
  unfold Session.classify at policy
  obtain ⟨text, _, hReply, policy⟩ := OptionT.bind_some policy
  obtain ⟨_, rfl⟩ := OptionT.pure_some hReply
  obtain ⟨original, _, kept, policy⟩ := OptionT.bind_some policy
  obtain ⟨_, _, g3, policy⟩ := OptionT.bind_some policy
  obtain ⟨matched, rfl⟩ := OptionT.guard_some g3
  obtain ⟨fresh, _, hCap, policy⟩ := OptionT.bind_some policy
  have captured := OptionT.lift_some hCap
  obtain ⟨confirmed, _, hConf, policy⟩ := OptionT.bind_some policy
  obtain ⟨_, rfl⟩ := OptionT.pure_some hConf
  obtain ⟨equality, rfl⟩ := EIO.pure_ok policy
  have references := Evidenced.Decision.succeeded.inj (Option.some.inj equality)
  have first := retained_joined kept
  have last := retained_joined retained
  have rowEquality : original.rows = terminal.rows := by
    obtain ⟨_, _, _, _, _, _, _, _, _, left⟩ := first
    obtain ⟨_, _, _, _, _, _, _, _, _, right⟩ := last
    rw [references, right] at left
    exact (Option.some.inj left).symm
  exact ⟨matched.2.trans references, last, original, fresh, _, _, _, _, _, _, first, rowEquality, references, captured,
    ⟨confirmed⟩, guard, accepted, historical⟩

end

end Hydra.Agent.NixExecutionBoundary.NamedDemand
