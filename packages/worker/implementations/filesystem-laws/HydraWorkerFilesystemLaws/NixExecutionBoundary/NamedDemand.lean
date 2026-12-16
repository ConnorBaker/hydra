module

public import HydraNixExecution.NixExecutionBoundary.NamedExecution
public import HydraWorkerFilesystemLaws.NixExecutionBoundary.Positive
public import HydraWorkerFilesystemLaws.NixExecutionBoundary.Service
public import HydraWorker.ExecutionAuthority.Completion
import HydraFoundation.EST
import all HydraNixExecution.NixExecutionBoundary.NamedExecution
import all Init.System.ST
import all Init.System.IO

/-! The guarded success checks the protected terminal record, performs an
independent live capture, and reads back exactly the proposed bytes. -/

namespace Hydra.Agent.NixExecutionBoundary.NamedDemand

open Lean Hydra.Completion Hydra.Store Hydra.Agent.ExecutionAuthority
open Hydra.Agent.Control (DispatchHandle)

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {session : Session} {h : DispatchHandle} {s t : Token} {terminal : Terminal}

/-- A returned call of the local executor's joint build routine. -/
public def Built (target : Local) (owner : Subject) (id : Recovery.ExecutionIdentity)
    (work : Work) (text : String) (s t : Token) : Prop :=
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
  case nil => cases ok
  dsimp only at ok
  obtain ⟨_, _, _, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨doc, _, _, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨mode, _, _, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨link, _, _, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨command, _, joined, ok⟩ := EST.bind_ok.mp ok
  split at ok
  case isFalse => cases ok
  rename_i zero
  obtain ⟨chain, _, accepted, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨paths, _, _, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨fresh, _, captured, ok⟩ := EST.bind_ok.mp ok
  cases selection : PublicationRefinement.select work.request chain fresh <;> rw [selection] at ok
  case none => cases ok
  rename_i selected
  dsimp only at ok
  split at ok
  case isFalse => cases ok
  rename_i roots
  cases ok
  refine ⟨mode, link, command, _, _, doc.json, chain, paths.toArray, fresh, _, _, manager_reply joined,
    eq_of_beq zero, ?_, captured, selected, roots, rfl⟩
  cases interpreted : work.interpret target.client doc.json command.report <;>
    rw [interpreted] at accepted <;> cases accepted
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
  obtain ⟨_, _, _, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨_ | text, _, read, ok⟩ := EST.bind_ok.mp ok
  · cases ok
  dsimp only at ok
  cases decoded : ((Json.parse text).bind (fromJson? (α := Terminal))).toOption <;> rw [decoded] at ok
  case none => cases ok
  dsimp only at ok
  split at ok
  case isFalse => cases ok
  rename_i checks
  cases ok
  unfold recover at read
  split at read
  case isFalse => cases read
  obtain ⟨_ | claim, _, lookup, read⟩ := EST.bind_ok.mp read
  · cases read
  dsimp only at read
  split at read
  case isFalse => cases read
  rename_i same
  obtain ⟨_, _, _, read⟩ := EST.bind_ok.mp read
  exact ⟨claim, _, _, _, _, lookup, same, by rw [checks.1]; exact recorded read,
    checks.2.1, by rw [← checks.2.1]; exact checks.2.2⟩

/-- The guard and terminal reader use the same supplied reservation ledger. -/
public theorem opened {target ledger journal}
    (ok : openSession target ledger journal s = .ok session t) :
    session.ledger = ledger ∧ session.worker.UsesExecution ledger.execution := by
  unfold openSession at ok
  split at ok
  case isFalse => cases ok
  split at ok
  case h_2 => cases ok
  split at ok
  case h_2 => cases ok
  obtain ⟨_, _, _, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨_, _, opened, ok⟩ := EST.bind_ok.mp ok
  cases ok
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
  obtain ⟨answer, _, proposed, ok⟩ := EST.bind_ok.mp ok
  split at ok
  case h_2 => cases ok
  split at ok
  case isFalse => cases ok
  rename_i accepted
  obtain ⟨_ | winner, _, read, ok⟩ := EST.bind_ok.mp ok
  · cases ok
  dsimp only at ok
  split at ok
  case isFalse => cases ok
  rename_i same
  cases ok
  unfold Session.committed at read
  obtain ⟨_ | finalRecord, _, retained, read⟩ := EST.bind_ok.mp read
  · cases read
  dsimp only at read
  obtain ⟨observation, _, historical, read⟩ := EST.bind_ok.mp read
  split at read
  case h_2 => cases read
  split at read
  case isFalse => cases read
  rename_i present
  cases read
  rw [eq_of_beq present] at historical
  rw [eq_of_beq same] at proposed
  obtain ⟨_, reply, _, _, _, _, _, policy, guard⟩ := Worker.complete_proposed proposed
  unfold Session.classify at policy
  split at policy
  case h_2 => cases policy
  obtain ⟨_ | original, _, kept, policy⟩ := EST.bind_ok.mp policy
  · cases policy
  dsimp only at policy
  split at policy
  case isFalse => cases policy
  rename_i matched
  obtain ⟨fresh, _, captured, policy⟩ := EST.bind_ok.mp policy
  cases checked : confirm (subject session.origin session.directory.name h) original session.target.client fresh
      <;> rw [checked] at policy
  case none => cases policy
  rename_i confirmed
  change EST.Out.ok (some (Evidenced.Decision.succeeded original.reference)) _ = _ at policy
  obtain ⟨equality, rfl⟩ := EST.Out.ok.inj policy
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

end Hydra.Agent.NixExecutionBoundary.NamedDemand
